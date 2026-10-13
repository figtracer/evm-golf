import WholeOpcodes
set_option Elab.async false
set_option maxRecDepth 8192
open EvmYul EvmYul.EVM

/-! `parseFast` agrees with `parseInstr` on bytes 0 to 63. -/
namespace GolfWhole

theorem opcodes0 : ∀ b : Fin 64,
    parseInstr (UInt8.ofNat (0 + b.val)) = parseFast (0 + b.val) := by
  decide +kernel

#print axioms opcodes0

end GolfWhole
