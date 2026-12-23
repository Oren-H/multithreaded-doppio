import ConLecheX86.Prove.Kept.View
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp

namespace ConLecheX86.Prove.Kept.PmGetL

/-- The ghost values of a call: the PAIR image, the tower, the overlay's length, the generation, the two keys. -/
structure Args where
  p : PairImg
  e : Bool
  n : Nat
  g : Nat
  a : Nat
  b : Nat

/-- **The value qwords of the ways in use**: the value byte is 0 or 1, the bytes 2 and 3 are 0. -/
def ValsOK (p : PairImg) : Prop :=
  ∀ j, j < 2 * p.n → p.word (2 * j) ≠ 0#64 →
    (X86WP.Heap.fld (p.word (2 * j + 1)).toNat 0 8 = 0 ∨ X86WP.Heap.fld (p.word (2 * j + 1)).toNat 0 8 = 1) ∧
      X86WP.Heap.fld (p.word (2 * j + 1)).toNat 16 16 = 0

/-- What `pm_get_l` returns. -/
def ans (x : Args) : Nat := if x.n = 0 then 0 else x.p.getP x.e x.g x.a x.b

variable [XHost]

/-- The two overlay words: `S_OVL_N` (`S + 536`) and `S_OVL_GEN` (`S + 528`, 32 bits). -/
def OvlWords (S : BitVec 64) (n g : Nat) : SepProp :=
  ((S + 536#64) ↦₆₄ BitVec.ofNat 64 n) ∗ ((S + 528#64) ↦₃₂ BitVec.ofNat 32 g)

/-- The contract of `pm_get_l`. -/
def pmGetLC : Contract Args where
  pre x t := PairCells t.regs.r14.toBitVec x.p ∗ TowerCell t.regs.r14.toBitVec x.e ∗ OvlWords t.regs.r14.toBitVec x.n x.g
  args x t := PairOK x.p ∧ ValsOK x.p ∧ t.regs.rdi.toBitVec.toNat = x.a ∧ 1 ≤ x.a ∧ x.a < 2 ^ 32 ∧
    t.regs.rsi.toBitVec.toNat = x.b ∧ x.b < 2 ^ 32 ∧ x.n < 2 ^ 64 ∧ x.g < 2 ^ 32
  post x t s := ⌜s.regs.rax.toBitVec.toNat = ans x⌝ ∗
    (PairCells t.regs.r14.toBitVec x.p ∗ TowerCell t.regs.r14.toBitVec x.e ∗ OvlWords t.regs.r14.toBitVec x.n x.g)
  acc x t := RdOK t.regs.r14.toBitVec 4096 ∧ RdOK x.p.base (8 * x.p.ws.length)

theorem pmGetLC_pre (x : Args) (t : MachineData) : pmGetLC.pre x t =
    (PairCells t.regs.r14.toBitVec x.p ∗ TowerCell t.regs.r14.toBitVec x.e ∗ OvlWords t.regs.r14.toBitVec x.n x.g) :=
  rfl

end ConLecheX86.Prove.Kept.PmGetL
