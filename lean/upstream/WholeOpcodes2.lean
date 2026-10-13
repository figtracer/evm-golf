import WholeOpcodes
set_option Elab.async false
set_option maxRecDepth 8192
open EvmYul EvmYul.EVM

/-! `parseFast` agrees with `parseInstr` on bytes 128 to 191. -/
namespace GolfWhole

theorem opcodes2 : ∀ b : Fin 64,
    parseInstr (UInt8.ofNat (128 + b.val)) = parseFast (128 + b.val) := by
  decide +kernel

#print axioms opcodes2

end GolfWhole
