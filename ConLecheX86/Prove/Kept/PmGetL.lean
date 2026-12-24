import ConLecheX86.Prove.Kept.View
import X86WP.Loop.Tactic
import ConLecheX86.Prove.Kept.PmGet
import X86WP.Heap.FldSimp
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Kept.PmGet (key_eq cnt_eq and_m32 off_eq set_lt towerQ idxc idx0 ne_of_beq)

namespace ConLecheX86.Prove.Kept.PmGetL

/-! ## The value qword of a phase entry -/

/-- The word the text builds in `r9`: the tower byte of a phase entry and the generation in the upper half. -/
def base9 (e : Bool) (g : Nat) : BitVec 64 := BitVec.ofNat 64 (256 * (2 + e.toNat) + 2 ^ 32 * g)

theorem base9_eq {e : Bool} {g : Nat} (_hg : g < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 g) <<< 24 + BitVec.ofNat 64 e.toNat + 2#64) <<< 8 = base9 e g := by
  apply BitVec.eq_of_toNat_eq
  have he := Bool.toNat_le e
  simp only [base9, BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  omega

/-- **The text's test of a way in use**: the value qword less `base9` is at most 1 exactly when the tower byte and the
upper half are the phase's, and then it is the value byte. -/
theorem probe {w : BitVec 64} {e : Bool} {g : Nat} (hg : g < 2 ^ 32)
    (hv : X86WP.Heap.fld w.toNat 0 8 = 0 ∨ X86WP.Heap.fld w.toNat 0 8 = 1) (hm : X86WP.Heap.fld w.toNat 16 16 = 0) :
    ((w - base9 e g).toNat ≤ 1 ↔ X86WP.Heap.fld w.toNat 8 8 = 2 + e.toNat ∧ hi32 w = g) ∧
      ((w - base9 e g).toNat ≤ 1 → (w - base9 e g).toNat = X86WP.Heap.fld w.toNat 0 8) := by
  have he := Bool.toNat_le e
  have hw := w.isLt
  simp only [X86WP.Heap.fld, hi32, base9, BitVec.toNat_sub, BitVec.toNat_ofNat] at *
  constructor
  · constructor <;> intro h <;> omega
  · intro h; omega

theorem key_ne {a b : Nat} (h1 : 1 ≤ a) (ha : a < 2 ^ 32) (_hb : b < 2 ^ 32) : PairImg.key a b ≠ 0#64 := by
  intro h
  have := congrArg BitVec.toNat h
  simp only [PairImg.key, BitVec.toNat_ofNat] at this
  omega

theorem ways_def (p : PairImg) (o : Nat) (e : Bool) (g a b : Nat) : p.wayReadP o e g a b =
    if p.word o = PairImg.key a b ∧ X86WP.Heap.fld (p.word (o + 1)).toNat 8 8 = 2 + e.toNat ∧ hi32 (p.word (o + 1)) = g
    then some (X86WP.Heap.fld (p.word (o + 1)).toNat 0 8 + 1) else none := rfl

/-- A way whose key differs answers nothing. -/
theorem wayP_missK {p : PairImg} {o : Nat} {e : Bool} {g a b : Nat} (hk : p.word o ≠ PairImg.key a b) :
    p.wayReadP o e g a b = none := by
  rw [ways_def, ite_eq_right (fun h => hk h.1)]

/-- A way with the key whose value qword passes the test answers its value byte plus 1. -/
theorem wayP_hit {p : PairImg} {o : Nat} {e : Bool} {g a b : Nat} (hg : g < 2 ^ 32) (hk : p.word o = PairImg.key a b)
    (hv : X86WP.Heap.fld (p.word (o + 1)).toNat 0 8 = 0 ∨ X86WP.Heap.fld (p.word (o + 1)).toNat 0 8 = 1)
    (hm : X86WP.Heap.fld (p.word (o + 1)).toNat 16 16 = 0) (ht : (p.word (o + 1) - base9 e g).toNat ≤ 1) :
    p.wayReadP o e g a b = some ((p.word (o + 1) - base9 e g).toNat + 1) := by
  rw [ways_def, ite_eq_left ⟨hk, (probe hg hv hm).1.mp ht⟩, (probe hg hv hm).2 ht]

/-- A way with the key whose value qword fails the test answers nothing. -/
theorem wayP_missV {p : PairImg} {o : Nat} {e : Bool} {g a b : Nat} (hg : g < 2 ^ 32)
    (hv : X86WP.Heap.fld (p.word (o + 1)).toNat 0 8 = 0 ∨ X86WP.Heap.fld (p.word (o + 1)).toNat 0 8 = 1)
    (hm : X86WP.Heap.fld (p.word (o + 1)).toNat 16 16 = 0) (ht : ¬ (p.word (o + 1) - base9 e g).toNat ≤ 1) :
    p.wayReadP o e g a b = none := by
  rw [ways_def, ite_eq_right (fun h => ht ((probe hg hv hm).1.mpr h.2))]

theorem getP_w0 {p : PairImg} {e : Bool} {g a b v : Nat} (h : p.wayReadP (4 * p.set a b) e g a b = some v) :
    p.getP e g a b = v := by
  unfold PairImg.getP; rw [h]

theorem getP_w1 {p : PairImg} {e : Bool} {g a b v : Nat} (h0 : p.wayReadP (4 * p.set a b) e g a b = none)
    (h : p.wayReadP (4 * p.set a b + 2) e g a b = some v) : p.getP e g a b = v := by
  unfold PairImg.getP; rw [h0, h]

theorem getP_miss {p : PairImg} {e : Bool} {g a b : Nat} (h0 : p.wayReadP (4 * p.set a b) e g a b = none)
    (h1 : p.wayReadP (4 * p.set a b + 2) e g a b = none) : p.getP e g a b = 0 := by
  unfold PairImg.getP; rw [h0, h1]

/-- The low half of a small word plus 1. -/
theorem lo_small {w : BitVec 64} (h : w.toNat ≤ 1) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (w + 1#64))).toNat = w.toNat + 1 := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem le1_of {w : BitVec 64} (h : (1#64).ult w = false) : w.toNat ≤ 1 := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at h; omega

theorem gt1_of {w : BitVec 64} (h : (1#64).ult w = true) : ¬ w.toNat ≤ 1 := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at h; omega

variable [XHost]

/-! ## The region -/

end ConLecheX86.Prove.Kept.PmGetL
