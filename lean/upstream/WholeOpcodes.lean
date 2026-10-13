import EvmYul.EVM.Semantics
set_option Elab.async false
set_option maxRecDepth 8192
open EvmYul EvmYul.EVM

/-! `parseInstr` as a binary search over the byte value.

The kernel evaluates `parseInstr` by trying its 150 arms in order, which costs up to
130 ms per byte. `parseFast` takes eight comparisons. `WholeOpcodes0` to `WholeOpcodes3`
prove that the two agree on every byte, so certificates decode through `parseFast`.
The tree was written from the arms of `parseInstr` at the pinned revision; a wrong leaf
fails those proofs. -/
namespace GolfWhole

def parseFast (b : Nat) : Option (Operation .EVM) :=
  if b < 128 then
    if b < 64 then
      if b < 32 then
        if b < 16 then
          if b < 8 then
            if b < 4 then
              if b < 2 then
                if b < 1 then
                  some .STOP
                else
                  some .ADD
              else
                if b < 3 then
                  some .MUL
                else
                  some .SUB
            else
              if b < 6 then
                if b < 5 then
                  some .DIV
                else
                  some .SDIV
              else
                if b < 7 then
                  some .MOD
                else
                  some .SMOD
          else
            if b < 12 then
              if b < 10 then
                if b < 9 then
                  some .ADDMOD
                else
                  some .MULMOD
              else
                if b < 11 then
                  some .EXP
                else
                  some .SIGNEXTEND
            else
              some .INVALID
        else
          if b < 24 then
            if b < 20 then
              if b < 18 then
                if b < 17 then
                  some .LT
                else
                  some .GT
              else
                if b < 19 then
                  some .SLT
                else
                  some .SGT
            else
              if b < 22 then
                if b < 21 then
                  some .EQ
                else
                  some .ISZERO
              else
                if b < 23 then
                  some .AND
                else
                  some .OR
          else
            if b < 28 then
              if b < 26 then
                if b < 25 then
                  some .XOR
                else
                  some .NOT
              else
                if b < 27 then
                  some .BYTE
                else
                  some .SHL
            else
              if b < 30 then
                if b < 29 then
                  some .SHR
                else
                  some .SAR
              else
                some .INVALID
      else
        if b < 48 then
          if b < 40 then
            if b < 36 then
              if b < 34 then
                if b < 33 then
                  some .KECCAK256
                else
                  some .INVALID
              else
                some .INVALID
            else
              some .INVALID
          else
            some .INVALID
        else
          if b < 56 then
            if b < 52 then
              if b < 50 then
                if b < 49 then
                  some .ADDRESS
                else
                  some .BALANCE
              else
                if b < 51 then
                  some .ORIGIN
                else
                  some .CALLER
            else
              if b < 54 then
                if b < 53 then
                  some .CALLVALUE
                else
                  some .CALLDATALOAD
              else
                if b < 55 then
                  some .CALLDATASIZE
                else
                  some .CALLDATACOPY
          else
            if b < 60 then
              if b < 58 then
                if b < 57 then
                  some .CODESIZE
                else
                  some .CODECOPY
              else
                if b < 59 then
                  some .GASPRICE
                else
                  some .EXTCODESIZE
            else
              if b < 62 then
                if b < 61 then
                  some .EXTCODECOPY
                else
                  some .RETURNDATASIZE
              else
                if b < 63 then
                  some .RETURNDATACOPY
                else
                  some .EXTCODEHASH
    else
      if b < 96 then
        if b < 80 then
          if b < 72 then
            if b < 68 then
              if b < 66 then
                if b < 65 then
                  some .BLOCKHASH
                else
                  some .COINBASE
              else
                if b < 67 then
                  some .TIMESTAMP
                else
                  some .NUMBER
            else
              if b < 70 then
                if b < 69 then
                  some .PREVRANDAO
                else
                  some .GASLIMIT
              else
                if b < 71 then
                  some .CHAINID
                else
                  some .SELFBALANCE
          else
            if b < 76 then
              if b < 74 then
                if b < 73 then
                  some .BASEFEE
                else
                  some .BLOBHASH
              else
                if b < 75 then
                  some .BLOBBASEFEE
                else
                  some .INVALID
            else
              some .INVALID
        else
          if b < 88 then
            if b < 84 then
              if b < 82 then
                if b < 81 then
                  some .POP
                else
                  some .MLOAD
              else
                if b < 83 then
                  some .MSTORE
                else
                  some .MSTORE8
            else
              if b < 86 then
                if b < 85 then
                  some .SLOAD
                else
                  some .SSTORE
              else
                if b < 87 then
                  some .JUMP
                else
                  some .JUMPI
          else
            if b < 92 then
              if b < 90 then
                if b < 89 then
                  some .PC
                else
                  some .MSIZE
              else
                if b < 91 then
                  some .GAS
                else
                  some .JUMPDEST
            else
              if b < 94 then
                if b < 93 then
                  some .TLOAD
                else
                  some .TSTORE
              else
                if b < 95 then
                  some .MCOPY
                else
                  some .PUSH0
      else
        if b < 112 then
          if b < 104 then
            if b < 100 then
              if b < 98 then
                if b < 97 then
                  some .PUSH1
                else
                  some .PUSH2
              else
                if b < 99 then
                  some .PUSH3
                else
                  some .PUSH4
            else
              if b < 102 then
                if b < 101 then
                  some .PUSH5
                else
                  some .PUSH6
              else
                if b < 103 then
                  some .PUSH7
                else
                  some .PUSH8
          else
            if b < 108 then
              if b < 106 then
                if b < 105 then
                  some .PUSH9
                else
                  some .PUSH10
              else
                if b < 107 then
                  some .PUSH11
                else
                  some .PUSH12
            else
              if b < 110 then
                if b < 109 then
                  some .PUSH13
                else
                  some .PUSH14
              else
                if b < 111 then
                  some .PUSH15
                else
                  some .PUSH16
        else
          if b < 120 then
            if b < 116 then
              if b < 114 then
                if b < 113 then
                  some .PUSH17
                else
                  some .PUSH18
              else
                if b < 115 then
                  some .PUSH19
                else
                  some .PUSH20
            else
              if b < 118 then
                if b < 117 then
                  some .PUSH21
                else
                  some .PUSH22
              else
                if b < 119 then
                  some .PUSH23
                else
                  some .PUSH24
          else
            if b < 124 then
              if b < 122 then
                if b < 121 then
                  some .PUSH25
                else
                  some .PUSH26
              else
                if b < 123 then
                  some .PUSH27
                else
                  some .PUSH28
            else
              if b < 126 then
                if b < 125 then
                  some .PUSH29
                else
                  some .PUSH30
              else
                if b < 127 then
                  some .PUSH31
                else
                  some .PUSH32
  else
    if b < 192 then
      if b < 160 then
        if b < 144 then
          if b < 136 then
            if b < 132 then
              if b < 130 then
                if b < 129 then
                  some .DUP1
                else
                  some .DUP2
              else
                if b < 131 then
                  some .DUP3
                else
                  some .DUP4
            else
              if b < 134 then
                if b < 133 then
                  some .DUP5
                else
                  some .DUP6
              else
                if b < 135 then
                  some .DUP7
                else
                  some .DUP8
          else
            if b < 140 then
              if b < 138 then
                if b < 137 then
                  some .DUP9
                else
                  some .DUP10
              else
                if b < 139 then
                  some .DUP11
                else
                  some .DUP12
            else
              if b < 142 then
                if b < 141 then
                  some .DUP13
                else
                  some .DUP14
              else
                if b < 143 then
                  some .DUP15
                else
                  some .DUP16
        else
          if b < 152 then
            if b < 148 then
              if b < 146 then
                if b < 145 then
                  some .SWAP1
                else
                  some .SWAP2
              else
                if b < 147 then
                  some .SWAP3
                else
                  some .SWAP4
            else
              if b < 150 then
                if b < 149 then
                  some .SWAP5
                else
                  some .SWAP6
              else
                if b < 151 then
                  some .SWAP7
                else
                  some .SWAP8
          else
            if b < 156 then
              if b < 154 then
                if b < 153 then
                  some .SWAP9
                else
                  some .SWAP10
              else
                if b < 155 then
                  some .SWAP11
                else
                  some .SWAP12
            else
              if b < 158 then
                if b < 157 then
                  some .SWAP13
                else
                  some .SWAP14
              else
                if b < 159 then
                  some .SWAP15
                else
                  some .SWAP16
      else
        if b < 176 then
          if b < 168 then
            if b < 164 then
              if b < 162 then
                if b < 161 then
                  some .LOG0
                else
                  some .LOG1
              else
                if b < 163 then
                  some .LOG2
                else
                  some .LOG3
            else
              if b < 166 then
                if b < 165 then
                  some .LOG4
                else
                  some .INVALID
              else
                some .INVALID
          else
            some .INVALID
        else
          some .INVALID
    else
      if b < 224 then
        some .INVALID
      else
        if b < 240 then
          some .INVALID
        else
          if b < 248 then
            if b < 244 then
              if b < 242 then
                if b < 241 then
                  some .CREATE
                else
                  some .CALL
              else
                if b < 243 then
                  some .CALLCODE
                else
                  some .RETURN
            else
              if b < 246 then
                if b < 245 then
                  some .DELEGATECALL
                else
                  some .CREATE2
              else
                some .INVALID
          else
            if b < 252 then
              if b < 250 then
                some .INVALID
              else
                if b < 251 then
                  some .STATICCALL
                else
                  some .INVALID
            else
              if b < 254 then
                if b < 253 then
                  some .INVALID
                else
                  some .REVERT
              else
                if b < 255 then
                  some .INVALID
                else
                  some .SELFDESTRUCT

end GolfWhole
