//! Exhaustive search for cheaper arithmetic windows inside a stated bound.
//!
//! Every cheaper sequence of the grammar is refuted by a concrete input or a
//! different stack profile, or it is passed to the proposal checker. A floor
//! says that all of them were refuted.
//! It is a search result, not a Lean proof, and it covers only this grammar.
use revm::primitives::{HashMap, U256, hex};
use serde::Serialize;

use super::{Instruction, decode, layout::LayoutAnalysis, push_value, window_proposal};

/// Printed with every report, so that a floor is never read as a proof.
pub const FLOOR_CLAIM: &str = "floor: no cheaper window in grammar G, bound B, has the same outputs and stack faults; search result, not a proof. G: PUSH, DUP, SWAP, POP, ADD, MUL, SUB, SHL, AND, OR, XOR, NOT; PUSH constants are 0, 1, all ones, the literals of the window, constants it computes, and one opcode applied to its literals. B: windows of 2 to 6 instructions with a PUSH and an arithmetic or bitwise opcode, at most 8 input words and 2 extra stack slots; replacements of up to 4 instructions and equal byte length.";

const MIN_SOURCE_OPS: usize = 2;
const MAX_SOURCE_OPS: usize = 6;
// A fifth instruction costs about ten times more search time.
const MAX_REPLACEMENT_OPS: usize = 4;
// Stack bounds of the proposal checker.
const MAX_REQUIRED: usize = 8;
const MAX_PEAK: usize = 2;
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
    /// By decreasing saving, up to and including the first accepted sequence.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub candidates: Vec<WindowCandidate>,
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
/// and one opcode applied to its literals.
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
}

impl Search<'_> {
    fn visit(&mut self, profile: Profile, stack: &Words, ops: &mut Vec<Op>) {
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

    fn agrees(&self, after: &[u8]) -> bool {
        let after = decode(after);
        self.inputs
            .iter()
            .zip(&self.outputs)
            .skip(1)
            .all(|(input, output)| run(&after, input).as_slice() == output.as_slice())
    }
}

fn run(ops: &[Instruction], input: &Words) -> Words {
    let mut stack = input.clone();
    for op in ops {
        stack.execute(op.bytes[0], push_value(&op.bytes).unwrap_or_default());
    }
    stack
}

/// Search one window; `None` if it is outside the stated bound.
fn search(before: &[u8]) -> Option<SearchedWindow> {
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
    };
    search.visit(Profile::default(), &inputs[0], &mut Vec::new());
    search.found.sort_unstable();
    let mut candidates = Vec::new();
    let mut result = WindowResult::Floor;
    for (gas, after) in search.found {
        let rejected = window_proposal::check(before, &after)
            .err()
            .map(|error| format!("{error:#}"));
        result = if rejected.is_none() {
            WindowResult::Cheaper
        } else {
            WindowResult::Unproven
        };
        candidates.push(WindowCandidate {
            after: hex::encode(after),
            gas_saved: target.gas - gas,
            rejected,
        });
        if result == WindowResult::Cheaper {
            break;
        }
    }
    Some(SearchedWindow {
        original_pc: 0,
        before: hex::encode(before),
        gas: target.gas,
        result,
        candidates,
        required: target.required,
    })
}

/// Search every reachable window, by offset and then by length.
pub(super) fn search_all(
    analysis: &LayoutAnalysis,
    instructions: &[Instruction],
) -> Vec<SearchedWindow> {
    let mut searched = HashMap::<Vec<u8>, Option<SearchedWindow>>::default();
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
            let window = searched
                .entry(before.clone())
                .or_insert_with(|| search(&before));
            windows.extend(window.clone().map(|window| SearchedWindow {
                original_pc: first.pc,
                ..window
            }));
        }
    }
    windows
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::runtime::{from_hex, layout};

    fn window(before: &str) -> SearchedWindow {
        search(&from_hex(before).unwrap()).unwrap()
    }

    #[test]
    fn finds_the_cheapest_accepted_window() {
        for (before, after, saved) in [
            ("60ff909116", "906100ff16", 3),
            ("6020015f50", "6200002001", 4),
            ("60e01b6000", "6100e01b5f", 1),
            ("865f01", "865f50", 1),
            ("5f198290", "81600019", 2),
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
        // Commuted AND, folded constants, neutral addition and reused words.
        for before in [
            "60ff909116",
            "6020015f50",
            "806001019050",
            "865f01",
            "5f198290",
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
            // A shift by 224 drops the masked bits.
            (
                "63ffffffff1660e01b",
                "66000000000000e01b",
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
    fn windows_outside_the_bound_are_not_searched() {
        // No PUSH, no arithmetic, three extra slots, truncated PUSH.
        for before in ["8101", "600190", "60016002600301", "0160"] {
            assert!(search(&from_hex(before).unwrap()).is_none(), "{before}");
        }
    }

    #[test]
    fn searches_reachable_windows_in_a_fixed_order() {
        let code = from_hex("36363660ff90911660010100600101").unwrap();
        let analysis = layout::analyze(&code, true).unwrap();
        let windows = search_all(&analysis, &decode(&code));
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
            serde_json::to_string(&search_all(&analysis, &decode(&code))).unwrap()
        );
    }
}
