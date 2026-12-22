import ConLecheX86.Prove.F1.PsNat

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

/-- The contract of `pf_nat`: `psNatC` with the nil return added to the results. -/
def pfNatC : Contract LineArgs where
  pre x _ := x.p ↦ᵣ x.L
  args x t := t.regs.rdi.toBitVec = x.p ∧ LineInv x.L
  post x _ _ := x.p ↦ᵣ x.L
  res x t s := (NatRes x s.regs.rax.toBitVec s.regs.rdx.toBitVec ∨ NilRes x s.regs.rax.toBitVec s.regs.rdx.toBitVec) ∧
    s.regs.rsi = t.regs.rsi ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.r8 = t.regs.r8 ∧ s.regs.r9 = t.regs.r9 ∧
    s.regs.r10 = t.regs.r10 ∧ s.regs.r11 = t.regs.r11
  ends _ t a s := GiveUpAt t a s
  acc x _ := X86WP.RdOK x.p x.L.length

end ConLecheX86.Prove.F1.PfNat
