import ConLecheX86.Prove.F1.PsNat

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop

namespace ConLecheX86.Prove.F1.PfNat

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PsNat

variable [XHost]

/-- The address `pf_nat` returns when no NAT token starts at `p` (the label `pf_nat__nil` in `.rodata`). -/
abbrev nilAddr : BitVec 64 := (Kraken.Labels.label! "pf_nat__nil").toBitVec

/-- The nil return: `rdx = pf_nat__nil`, `rax = 0`, and the byte at `p` is neither a digit nor `-`. -/
def NilRes (x : LineArgs) (rax rdx : BitVec 64) : Prop :=
  rdx = nilAddr ∧ rax = 0#64 ∧
    ∃ c, x.L[0]? = some c ∧ ConLeche.Json.isDigit (UInt8.ofBitVec c) = false ∧ c ≠ 0x2D#8

end ConLecheX86.Prove.F1.PfNat
