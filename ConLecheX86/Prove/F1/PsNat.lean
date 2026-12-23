import ConLecheX86.Prove.F1.Line
import ConLecheX86.Prove.F1.ValBase
import ConLecheX86Text.F1Leaf2

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop

namespace ConLecheX86.Prove.F1.PsNat

open ConLecheX86.Prove.F1

variable [XHost]

/-- What a normal return of `ps_nat` gives: `rdx = p + n`, `rax = v < 10^19`, no LF among the `n` bytes, and
con-leche's number reader reads `v` from the line and leaves the line from `n` on. -/
def NatRes (x : LineArgs) (rax rdx : BitVec 64) : Prop :=
  ∃ n v, rdx = x.p + BitVec.ofNat 64 n ∧ rax = BitVec.ofNat 64 v ∧ v < 10 ^ 19 ∧ n ≤ x.L.length ∧
    0x0A#8 ∉ x.L.take n ∧ ConLeche.Json.parseNumber (line x.L) = some ((v : Int), (line x.L).drop n)

/-- The contract of `ps_nat`: `L` lent read-only at `p = rdi` with the line invariant; a return gives `NatRes`
and rsi, rdi, r8 to r11 as at the call (the code writes only rax, rcx, rdx and the flags); the other ends are
con-leche's give-up exits (`GiveUpAt`). -/
def psNatC : Contract LineArgs where
  pre x _ := x.p ↦ᵣ x.L
  args x t := t.regs.rdi.toBitVec = x.p ∧ LineInv x.L
  post x _ _ := x.p ↦ᵣ x.L
  res x t s := NatRes x s.regs.rax.toBitVec s.regs.rdx.toBitVec ∧ s.regs.rsi = t.regs.rsi ∧
    s.regs.rdi = t.regs.rdi ∧ s.regs.r8 = t.regs.r8 ∧ s.regs.r9 = t.regs.r9 ∧ s.regs.r10 = t.regs.r10 ∧
    s.regs.r11 = t.regs.r11
  ends _ t a s := GiveUpAt t a s
  acc x _ := X86WP.RdOK x.p x.L.length

end ConLecheX86.Prove.F1.PsNat
