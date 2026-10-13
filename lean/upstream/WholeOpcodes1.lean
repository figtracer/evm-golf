import WholeOpcodes
set_option Elab.async false
set_option maxRecDepth 8192
open EvmYul EvmYul.EVM

/-! `parseFast` agrees with `parseInstr` on bytes 64 to 127. -/
namespace GolfWhole

theorem opcodes1 : ∀ b : Fin 64,
    parseInstr (UInt8.ofNat (64 + b.val)) = parseFast (64 + b.val) := by
  decide +kernel

#print axioms opcodes1

end GolfWhole
