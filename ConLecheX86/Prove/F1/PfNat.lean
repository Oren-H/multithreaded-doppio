import ConLecheX86.Prove.F1.PsNat

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop

namespace ConLecheX86.Prove.F1.PfNat

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PsNat

variable [XHost]

/-- The address `pf_nat` returns when no NAT token starts at `p` (the label `pf_nat__nil` in `.rodata`). -/
abbrev nilAddr : BitVec 64 := (Kraken.Labels.label! "pf_nat__nil").toBitVec

end ConLecheX86.Prove.F1.PfNat
