import WholeOpcodes
set_option Elab.async false
set_option maxRecDepth 8192
open EvmYul EvmYul.EVM

/-! `parseFast` agrees with `parseInstr` on bytes 192 to 255. -/
namespace GolfWhole

theorem opcodes3 : ∀ b : Fin 64,
    parseInstr (UInt8.ofNat (192 + b.val)) = parseFast (192 + b.val) := by
  decide +kernel

#print axioms opcodes3

end GolfWhole
