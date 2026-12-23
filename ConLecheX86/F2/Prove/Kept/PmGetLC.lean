import ConLecheX86.Prove.Kept.View
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp

namespace ConLecheX86.F2.Prove.Kept.PmGetL
open ConLecheX86.Prove.Kept (PairImg PairCells TowerCell PairOK)

/-- The ghost values of a call: the PAIR image, the tower, the word `S_OVL_N`, the generation, the two keys. -/
structure Args where
  p : PairImg
  e : Bool
  ovl : BitVec 64
  gen : Nat
  a : Nat
  b : Nat

/-- The value words of the ways that hold a key: a value byte `0` or `1`, a tower byte below 4, bytes 2 and 3 zero
(`PairRel.vals`). -/
def ValsOK (p : PairImg) : Prop :=
  ∀ o, o < 2 * p.n → p.word (2 * o) ≠ 0#64 →
    (X86WP.Heap.fld (p.word (2 * o + 1)).toNat 0 8 = 0 ∨ X86WP.Heap.fld (p.word (2 * o + 1)).toNat 0 8 = 1) ∧
      X86WP.Heap.fld (p.word (2 * o + 1)).toNat 8 8 ≤ 3 ∧ X86WP.Heap.fld (p.word (2 * o + 1)).toNat 16 16 = 0

/-- The answer of a call. -/
def ans (x : Args) : Nat := if x.ovl = 0#64 then 0 else x.p.getP x.e x.gen x.a x.b

/-- The cells of a call: the PAIR's, the tower word, `S_OVL_N`, `S_OVL_GEN`. -/
def cells (S : BitVec 64) (x : Args) : SepProp :=
  PairCells S x.p ∗ TowerCell S x.e ∗ ((S + 536#64) ↦₆₄ x.ovl) ∗ ((S + 528#64) ↦₃₂ BitVec.ofNat 32 x.gen)

variable [XHost]

/-- **The contract of `pm_get_l`** (reservation 0). -/
def pmGetLC : Contract Args where
  pre x t := cells t.regs.r14.toBitVec x
  args x t := PairOK x.p ∧ ValsOK x.p ∧ x.gen < 2 ^ 32 ∧ t.regs.rdi.toBitVec.toNat = x.a ∧ 1 ≤ x.a ∧ x.a < 2 ^ 32 ∧
    t.regs.rsi.toBitVec.toNat = x.b ∧ x.b < 2 ^ 32
  post x t s := ⌜s.regs.rax.toBitVec.toNat = ans x⌝ ∗ cells t.regs.r14.toBitVec x
  acc x t := RdOK t.regs.r14.toBitVec 4096 ∧ RdOK x.p.base (8 * x.p.ws.length)

end ConLecheX86.F2.Prove.Kept.PmGetL
