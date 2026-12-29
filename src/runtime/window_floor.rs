//! Exhaustive search for cheaper arithmetic windows inside a stated bound.
//!
//! Every cheaper sequence of the grammar is refuted by a concrete input or a
//! different stack profile, or it is passed to the proposal checker. A floor
//! says that all of them were refuted.
//! It is a search result, not a Lean proof, and it covers only this grammar.
use revm::primitives::{HashMap, U256, hex};
use serde::Serialize;

use super::{
    Instruction, decode,
    layout::LayoutAnalysis,
    push_value,
    window_proposal::{self, MAX_PEAK, MAX_REQUIRED},
};

/// Printed with every report, so that a floor is never read as a proof.
pub const FLOOR_CLAIM: &str = "floor: no cheaper window in grammar G, bound B, has the same outputs and stack faults; search result, not a proof. G: PUSH, DUP, SWAP, POP, ADD, MUL, SUB, SHL, AND, OR, XOR, NOT; PUSH constants are 0, 1, all ones, the literals of the window, constants it computes, NOT of a literal, and one binary opcode applied to two different PUSHes of the window. B: windows of 2 to 6 instructions with a PUSH and an arithmetic or bitwise opcode, at most 8 input words and 2 extra stack slots; replacements of up to 4 instructions and equal byte length. A skipped window was not searched completely and has no floor. Only the 64 cheapest candidates of a window reach the checker; at most 8 rejected ones are listed, and omitted counts the others.";

const MIN_SOURCE_OPS: usize = 2;
const MAX_SOURCE_OPS: usize = 6;
// A fifth instruction costs about ten times more search time.
const MAX_REPLACEMENT_OPS: usize = 4;
// Work counts visited sequences, evaluated samples and checks, so the limits do
// not depend on the machine. On 32 compiled contracts the largest window needed
// 1.9 million and the largest contract 63 million.
const MAX_WINDOW_WORK: usize = 1 << 22;
const MAX_RUN_WORK: usize = 1 << 28;
// FLOOR_CLAIM states both values. An accepted candidate is always listed.
const MAX_CHECKED: usize = 64;
const MAX_LISTED: usize = 8;
// A check compares the stack faults at all 1,025 heights.
const CHECK_WORK: usize = 1025;
// Rare inputs matter: a masked shift differs only for a small shift amount.
const SAMPLES: usize = 512;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum WindowResult {
    /// The proposal checker accepts a cheaper sequence.
    Cheaper,
    /// Cheaper sequences agree on every sample, but the checker rejects them.
    Unproven,
    /// Every cheaper sequence has a refuting input or another stack profile.
    Floor,
    /// A work limit stopped the search, so nothing is known about the window.
    Skipped,
}

/// A cheaper sequence that agrees on every sample.
#[derive(Clone, Debug, Serialize)]
pub struct WindowCandidate {
    pub after: String,
    pub gas_saved: u64,
    /// Why the proposal checker rejects it.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub rejected: Option<String>,
}

/// One searched window. Windows overlap and are not a selection of sites.
#[derive(Clone, Debug, Serialize)]
pub struct SearchedWindow {
    pub original_pc: usize,
    pub before: String,
    pub gas: u64,
    pub result: WindowResult,
    /// By decreasing saving; an accepted sequence is always the last one.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub candidates: Vec<WindowCandidate>,
    /// Rejected or unchecked candidates that are not listed.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub omitted: Option<usize>,
    /// The limit that stopped the search.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub skipped: Option<String>,
    #[serde(skip)]
    pub(super) required: usize,
}

#[derive(Clone, Copy)]
enum Op {
    Push(usize),
    Code(u8),
}

#[derive(Clone, Copy, Default, Eq, PartialEq)]
struct Profile {
    required: usize,
    height: isize,
    peak: usize,
    gas: u64,
}

/// Need, stack growth and gas of the opcodes that the proposal checker accepts.
fn effect(op: u8) -> Option<(usize, isize, u64)> {
    Some(match op {
        0x5f => (0, 1, 2),
        0x60..=0x7f => (0, 1, 3),
        0x02 => (2, -1, 5),
        0x01 | 0x03 | 0x16..=0x18 | 0x1b => (2, -1, 3),
        0x19 => (1, 0, 3),
        0x50 => (1, -1, 2),
        0x80..=0x8f => (usize::from(op - 0x7f), 1, 3),
        0x90..=0x9f => (usize::from(op - 0x8e), 0, 3),
        _ => return None,
    })
}

impl Profile {
    fn step(mut self, op: u8) -> Option<Self> {
        let (need, delta, gas) = effect(op)?;
        self.required = self
            .required
            .max((need as isize - self.height).max(0) as usize);
        self.height += delta;
        self.peak = self.peak.max(self.height.max(0) as usize);
        self.gas += gas;
        (self.required <= MAX_REQUIRED && self.peak <= MAX_PEAK).then_some(self)
    }
}

fn binary(op: u8, a: U256, b: U256) -> U256 {
    match op {
        0x01 => a.wrapping_add(b),
        0x02 => a.wrapping_mul(b),
        0x03 => a.wrapping_sub(b),
        0x16 => a & b,
        0x17 => a | b,
        0x18 => a ^ b,
        _ if a >= U256::from(256) => U256::ZERO,
        _ => b << a.to::<usize>(),
    }
}

/// Stack words with the top last. Callers check the profile first.
#[derive(Clone)]
struct Words {
    words: [U256; MAX_REQUIRED + MAX_PEAK],
    len: usize,
}

impl Words {
    fn new(input: &[U256]) -> Self {
        let mut words = [U256::ZERO; MAX_REQUIRED + MAX_PEAK];
        words[..input.len()].copy_from_slice(input);
        Self {
            words,
            len: input.len(),
        }
    }

    fn as_slice(&self) -> &[U256] {
        &self.words[..self.len]
    }

    fn iter(&self) -> std::slice::Iter<'_, U256> {
        self.as_slice().iter()
    }

    fn execute(&mut self, op: u8, literal: U256) {
        let top = self.len;
        match op {
            0x5f..=0x7f => {
                self.words[top] = literal;
                self.len += 1;
            }
            0x80..=0x8f => {
                self.words[top] = self.words[top - usize::from(op - 0x7f)];
                self.len += 1;
            }
            0x90..=0x9f => self.words.swap(top - 1, top - usize::from(op - 0x8e)),
            0x50 => self.len -= 1,
            0x19 => self.words[top - 1] = !self.words[top - 1],
            _ => {
                self.words[top - 2] = binary(op, self.words[top - 1], self.words[top - 2]);
                self.len -= 1;
            }
        }
    }
}

/// Fixed inputs: words of random bits, then small and boundary words.
fn samples(required: usize) -> Vec<Words> {
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    let mut next = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    (0..SAMPLES)
        .map(|sample| {
            let input: Vec<_> = (0..required)
                .map(|_| {
                    let random = U256::from_limbs([next(), next(), next(), next()]);
                    if sample < SAMPLES / 2 {
                        return random;
                    }
                    let choice = next();
                    match choice % 8 {
                        0 => U256::ZERO,
                        1 => U256::MAX,
                        2 => U256::ONE << ((choice >> 8) % 256) as usize,
                        3 => (U256::ONE << ((choice >> 8) % 256) as usize) - U256::ONE,
                        4 => random,
                        _ => U256::from((choice >> 8) % 257),
                    }
                })
                .collect();
            Words::new(&input)
        })
        .collect()
}

/// 0, 1, all ones, the literals of the window, the constants that it computes,
/// NOT of a literal, and one binary opcode applied to two different PUSHes.
fn constants(window: &[Instruction], inputs: &[Words]) -> Vec<U256> {
    let literals: Vec<_> = window
        .iter()
        .filter_map(|instruction| push_value(&instruction.bytes))
        .collect();
    let mut found = vec![U256::ZERO, U256::ONE, U256::MAX];
    found.extend(&literals);
    let mut stacks = inputs.to_vec();
    for instruction in window {
        let literal = push_value(&instruction.bytes).unwrap_or_default();
        for stack in &mut stacks {
            stack.execute(instruction.bytes[0], literal);
        }
        found.extend(
            (0..stacks[0].len)
                .filter(|&i| {
                    stacks
                        .iter()
                        .all(|stack| stack.words[i] == stacks[0].words[i])
                })
                .map(|i| stacks[0].words[i]),
        );
    }
    for (i, &a) in literals.iter().enumerate() {
        found.push(!a);
        for (j, &b) in literals.iter().enumerate() {
            if i != j {
                found.extend([0x01, 0x02, 0x03, 0x16, 0x17, 0x18, 0x1b].map(|op| binary(op, a, b)));
            }
        }
    }
    found.sort_unstable();
    found.dedup();
    found
}

struct Search<'a> {
    target: Profile,
    bytes: usize,
    constants: &'a [U256],
    tokens: Vec<(u8, U256, Op)>,
    inputs: &'a [Words],
    outputs: Vec<Words>,
    /// Matching sequences with their gas after padding.
    found: Vec<(u64, Vec<u8>)>,
    work: usize,
    limit: usize,
}

impl Search<'_> {
    fn visit(&mut self, profile: Profile, stack: &Words, ops: &mut Vec<Op>) {
        if self.stopped() {
            return;
        }
        self.work += 1;
        let left = MAX_REPLACEMENT_OPS - ops.len();
        // Counted from the bottom, one opcode changes at most two words.
        let output = self.outputs[0].as_slice();
        let differ = stack.iter().zip(output).filter(|(a, b)| a != b).count();
        if differ > 2 * left {
            return;
        }
        if differ == 0
            && (profile.required, profile.height, profile.peak)
                == (self.target.required, self.target.height, self.target.peak)
            && let Some((gas, after)) = self.assemble(ops)
            && gas < self.target.gas
            && self.agrees(&after)
        {
            self.found.push((gas, after));
        }
        if left == 0 {
            return;
        }
        for index in 0..self.tokens.len() {
            let (code, literal, token) = self.tokens[index];
            let Some(next) = profile.step(code) else {
                continue;
            };
            if next.gas >= self.target.gas
                || next.required > self.target.required
                || next.peak > self.target.peak
                || (next.height - self.target.height).unsigned_abs() > left - 1
            {
                continue;
            }
            let mut stack = stack.clone();
            stack.execute(code, literal);
            ops.push(token);
            self.visit(next, &stack, ops);
            ops.pop();
        }
    }

    fn stopped(&self) -> bool {
        self.work >= self.limit
    }

    /// Encode at the exact byte length. Nonzero literals absorb the padding
    /// first because widening PUSH0 costs one gas, so the gas is minimal.
    fn assemble(&self, ops: &[Op]) -> Option<(u64, Vec<u8>)> {
        let width = |op: &Op| match op {
            Op::Push(i) => self.constants[*i].byte_len(),
            Op::Code(_) => 0,
        };
        let used = ops.len() + ops.iter().map(width).sum::<usize>();
        let mut padding = self.bytes.checked_sub(used)?;
        let mut widths: Vec<_> = ops.iter().map(width).collect();
        for zero in [false, true] {
            for (op, width) in ops.iter().zip(&mut widths) {
                if matches!(op, Op::Push(_)) && (*width == 0) == zero {
                    let added = padding.min(32 - *width);
                    *width += added;
                    padding -= added;
                }
            }
        }
        if padding != 0 {
            return None;
        }
        let mut after = Vec::with_capacity(self.bytes);
        let mut gas = 0;
        for (op, width) in ops.iter().zip(widths) {
            let code = match op {
                Op::Push(_) => 0x5f + width as u8,
                Op::Code(code) => *code,
            };
            gas += effect(code)?.2;
            after.push(code);
            if let Op::Push(i) = op {
                after.extend(&self.constants[*i].to_be_bytes::<32>()[32 - width..]);
            }
        }
        Some((gas, after))
    }

    fn agrees(&mut self, after: &[u8]) -> bool {
        let after = decode(after);
        for (input, output) in self.inputs.iter().zip(&self.outputs).skip(1) {
            self.work += 1;
            if run(&after, input).as_slice() != output.as_slice() {
                return false;
            }
        }
        true
    }
}

fn run(ops: &[Instruction], input: &Words) -> Words {
    let mut stack = input.clone();
    for op in ops {
        stack.execute(op.bytes[0], push_value(&op.bytes).unwrap_or_default());
    }
    stack
}

/// Search one window and return the work spent; `None` if the window is outside
/// the stated bound.
fn search(before: &[u8], run_work: usize) -> Option<(SearchedWindow, usize)> {
    let window = decode(before);
    let mut target = Profile::default();
    let mut arithmetic = false;
    let mut literal = false;
    for op in &window {
        target = target.step(op.bytes[0])?;
        if (0x5f..=0x7f).contains(&op.bytes[0]) {
            push_value(&op.bytes)?;
            literal = true;
        }
        arithmetic |= op.bytes[0] < 0x50;
    }
    if !arithmetic || !literal {
        return None;
    }
    let mut searched = SearchedWindow {
        original_pc: 0,
        before: hex::encode(before),
        gas: target.gas,
        result: WindowResult::Skipped,
        candidates: Vec::new(),
        omitted: None,
        skipped: None,
        required: target.required,
    };
    let (limit, scope) = if run_work < MAX_WINDOW_WORK {
        (run_work, "run")
    } else {
        (MAX_WINDOW_WORK, "window")
    };
    let skipped = Some(format!("{scope} work limit reached"));
    if limit == 0 {
        searched.skipped = skipped;
        return Some((searched, 0));
    }
    let inputs = samples(target.required);
    let constants = constants(&window, &inputs);
    let tokens = (0x01..=0x9f)
        .filter(|op| !(0x5f..=0x7f).contains(op) && effect(*op).is_some())
        .map(|op| (op, U256::ZERO, Op::Code(op)))
        .chain(
            constants
                .iter()
                .enumerate()
                .map(|(i, value)| (0x5f + value.byte_len() as u8, *value, Op::Push(i))),
        )
        .collect();
    let mut search = Search {
        target,
        bytes: before.len(),
        constants: &constants,
        tokens,
        inputs: &inputs,
        outputs: inputs.iter().map(|input| run(&window, input)).collect(),
        found: Vec::new(),
        work: 0,
        limit,
    };
    search.visit(Profile::default(), &inputs[0], &mut Vec::new());
    let work = search.work;
    if search.stopped() {
        searched.skipped = skipped;
        return Some((searched, work));
    }
    search.found.sort_unstable();
    searched.result = WindowResult::Floor;
    let count = search.found.len();
    let mut checked = 0;
    for (gas, after) in search.found.into_iter().take(MAX_CHECKED) {
        checked += 1;
        let rejected = window_proposal::check(before, &after)
            .err()
            .map(|error| format!("{error:#}"));
        let accepted = rejected.is_none();
        if accepted || searched.candidates.len() < MAX_LISTED {
            searched.candidates.push(WindowCandidate {
                after: hex::encode(after),
                gas_saved: target.gas - gas,
                rejected,
            });
        }
        searched.result = if accepted {
            WindowResult::Cheaper
        } else {
            WindowResult::Unproven
        };
        if accepted {
            break;
        }
    }
    let passed = if searched.result == WindowResult::Cheaper {
        checked
    } else {
        count
    };
    searched.omitted = Some(passed - searched.candidates.len()).filter(|&omitted| omitted > 0);
    let work = work + checked * CHECK_WORK;
    Some((searched, work))
}

/// Results and remaining work of one run. The rounds of a run share it, because
/// equal window bytes have equal results.
pub(super) struct WindowSearch {
    results: HashMap<Vec<u8>, Option<SearchedWindow>>,
    work: usize,
}

impl WindowSearch {
    pub(super) fn new() -> Self {
        Self {
            results: HashMap::default(),
            work: MAX_RUN_WORK,
        }
    }

    /// Search every reachable window, by offset and then by length.
    pub(super) fn search_all(
        &mut self,
        analysis: &LayoutAnalysis,
        instructions: &[Instruction],
    ) -> Vec<SearchedWindow> {
        let mut windows = Vec::new();
        for (index, first) in instructions.iter().enumerate() {
            if !analysis.reachable.contains(&first.pc) {
                continue;
            }
            let mut before = Vec::new();
            for (count, instruction) in (1..=MAX_SOURCE_OPS).zip(&instructions[index..]) {
                if effect(instruction.bytes[0]).is_none() {
                    break;
                }
                before.extend_from_slice(&instruction.bytes);
                if count < MIN_SOURCE_OPS {
                    continue;
                }
                let work = &mut self.work;
                let window = self.results.entry(before.clone()).or_insert_with(|| {
                    let (window, used) = search(&before, *work)?;
                    *work = work.saturating_sub(used);
                    Some(window)
                });
                windows.extend(window.clone().map(|window| SearchedWindow {
                    original_pc: first.pc,
                    ..window
                }));
            }
        }
        windows
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::runtime::{from_hex, layout};

    fn window(before: &str) -> SearchedWindow {
        search(&from_hex(before).unwrap(), MAX_RUN_WORK).unwrap().0
    }

    #[test]
    fn finds_the_cheapest_accepted_window() {
        for (before, after, saved) in [
            ("60ff909116", "906100ff16", 3),
            ("6020015f50", "6200002001", 4),
            ("60e01b6000", "6100e01b5f", 1),
            ("865f01", "865f50", 1),
            ("5f198290", "81600019", 2),
            ("63ffffffff1660e01b", "66000000000000e01b", 6),
        ] {
            let window = window(before);
            assert_eq!(window.result, WindowResult::Cheaper, "{before}");
            let found = window.candidates.last().unwrap();
            assert_eq!((found.after.as_str(), found.gas_saved), (after, saved));
            assert!(found.rejected.is_none());
        }
    }

    #[test]
    #[ignore = "requires Lean 4.34.0"]
    fn lean_proves_the_found_windows() {
        let directory = tempfile::tempdir().unwrap();
        // Commuted AND, folded constants, neutral addition, reused words and
        // a mask that the shift makes redundant.
        for before in [
            "60ff909116",
            "6020015f50",
            "806001019050",
            "865f01",
            "5f198290",
            "63ffffffff1660e01b",
        ] {
            let window = window(before);
            assert_eq!(window.result, WindowResult::Cheaper, "{before}");
            let after = from_hex(&window.candidates.last().unwrap().after).unwrap();
            let proof = window_proposal::certificate(&from_hex(before).unwrap(), &after).unwrap();
            let path = directory.path().join(format!("Window{before}.lean"));
            std::fs::write(&path, proof.source).unwrap();
            crate::proof::verify_named(&path, &proof.names).unwrap();
        }
    }

    #[test]
    fn minimal_windows_get_a_floor() {
        for before in ["600101", "60ff16", "60e01b", "6001900380"] {
            let window = window(before);
            assert_eq!(window.result, WindowResult::Floor, "{before}");
            assert!(window.candidates.is_empty());
        }
    }

    #[test]
    fn candidates_that_the_checker_cannot_prove_are_not_a_floor() {
        for (before, after, reason) in [
            // The shift drops the mask bits, but the mask is wider than needed.
            (
                "64ffffffffff1660e01b",
                "6700000000000000e01b",
                "unsupported symbolic output equality",
            ),
            // ADD operands in the other order.
            (
                "6001909201",
                "9161000101",
                "unsupported symbolic output equality",
            ),
            // Equal words, but the stack faults differ when an input is missing.
            (
                "602081019050",
                "6100205f5001",
                "proposal changes stack fault at height 0",
            ),
        ] {
            let window = window(before);
            assert_eq!(window.result, WindowResult::Unproven, "{before}");
            assert_eq!(window.candidates[0].after, after);
            assert_eq!(window.candidates[0].rejected.as_deref(), Some(reason));
        }
    }

    #[test]
    fn stopped_searches_are_skipped_and_never_a_floor() {
        let before = from_hex("600101").unwrap();
        let (complete, work) = search(&before, MAX_RUN_WORK).unwrap();
        assert_eq!(complete.result, WindowResult::Floor);
        for limit in [0, 1, work] {
            let (window, used) = search(&before, limit).unwrap();
            assert_eq!(window.result, WindowResult::Skipped);
            assert_eq!(window.skipped.as_deref(), Some("run work limit reached"));
            assert!(window.candidates.is_empty());
            assert!(used <= limit);
        }
        assert_eq!(
            search(&before, work + 1).unwrap().0.result,
            WindowResult::Floor
        );
    }

    #[test]
    fn rounds_reuse_results_and_share_the_work_limit() {
        let code = from_hex("3660010100").unwrap();
        let analysis = layout::analyze(&code, true).unwrap();
        let mut windows = WindowSearch::new();
        let first = windows.search_all(&analysis, &decode(&code));
        assert!(windows.work < MAX_RUN_WORK);
        // A cached result needs no work.
        windows.work = 0;
        let second = windows.search_all(&analysis, &decode(&code));
        assert_eq!(
            serde_json::to_string(&first).unwrap(),
            serde_json::to_string(&second).unwrap()
        );
        let code = from_hex("3660020100").unwrap();
        let analysis = layout::analyze(&code, true).unwrap();
        let exhausted = windows.search_all(&analysis, &decode(&code));
        assert!(!exhausted.is_empty());
        assert!(exhausted.iter().all(|w| w.result == WindowResult::Skipped));
    }

    #[test]
    fn long_candidate_lists_are_cut_and_counted() {
        // MUL by a shifted one has many equal forms that the checker rejects.
        let window = window("600160781b02");
        assert_eq!(window.result, WindowResult::Unproven);
        assert_eq!(window.candidates.len(), MAX_LISTED);
        assert!(window.omitted.is_some());
        assert!(FLOOR_CLAIM.contains(&format!("the {MAX_CHECKED} cheapest")));
        assert!(FLOOR_CLAIM.contains(&format!("at most {MAX_LISTED} rejected")));
    }

    #[test]
    fn windows_outside_the_bound_are_not_searched() {
        // No PUSH, no arithmetic, three extra slots, truncated PUSH.
        for before in ["8101", "600190", "60016002600301", "0160"] {
            assert!(
                search(&from_hex(before).unwrap(), MAX_RUN_WORK).is_none(),
                "{before}"
            );
        }
    }

    #[test]
    fn searches_reachable_windows_in_a_fixed_order() {
        let code = from_hex("36363660ff90911660010100600101").unwrap();
        let analysis = layout::analyze(&code, true).unwrap();
        let windows = WindowSearch::new().search_all(&analysis, &decode(&code));
        let order: Vec<_> = windows
            .iter()
            .map(|window| (window.original_pc, window.before.len()))
            .collect();
        assert!(order.is_sorted());
        assert!(order.iter().all(|(pc, _)| (3..11).contains(pc)));
        assert!(windows.iter().any(|w| w.result == WindowResult::Cheaper));
        assert!(windows.iter().any(|w| w.result == WindowResult::Floor));
        assert_eq!(
            serde_json::to_string(&windows).unwrap(),
            serde_json::to_string(&WindowSearch::new().search_all(&analysis, &decode(&code)))
                .unwrap()
        );
    }
}
