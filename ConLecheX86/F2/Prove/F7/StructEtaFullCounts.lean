import ConLecheX86.F2.Prove.Env.View
import X86WP.Loop.Tactic
import X86WP.Heap.Store
import X86WP.Heap.Words
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env

universe u

namespace ConLecheX86.F2.Prove.F7.StructEtaFullCounts
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

/-! ## The 32-bit field reads -/

/-! ## The count a counted u32 list carries -/

/-- The count word of a counted u32 list (`ListAt`'s second conjunct) as a 32-bit field read. -/
theorem fld_count_of_listAt {ws : List (BitVec 64)} {lim p : Nat} {hs : List Nat}
    (h : ListAt ws lim p hs) : fld (ws.getD p 0) 0 32 = hs.length := by
  have h2 := h.2.1
  simpa only [u32At, Nat.zero_div, Nat.add_zero, Nat.zero_mod, Nat.mul_zero] using h2

/-! ## The compare -/

/-- A 64-bit compare that answered "different": the two numbers differ. -/
theorem ne_of_beq_false {w : Nat} {a b : BitVec w} (h : (a == b) = false) : a.toNat ≠ b.toNat := by
  intro h'
  have := BitVec.eq_of_toNat_eq h'
  subst this
  simp at h

theorem count_ne_of_cmp_false {a b : BitVec 64} {p q : Nat} (h : (a == b) = false)
    (ha : a.toNat = p) (hb : b.toNat = q) : p ≠ q := by
  have := ne_of_beq_false h
  rw [ha, hb] at this
  exact this

/-- The word a counted u32 list's count sits in is inside the block. -/
theorem lt_of_listAt {ws : List (BitVec 64)} {lim p : Nat} {hs : List Nat}
    (hL : ListAt ws lim p hs) (hlim : lim ≤ ws.length) : p < ws.length := by
  have h1 := hL.1
  unfold listWords at h1
  omega

/-- **The count cell, carved out of the word block at the machine's own address.**  `r` is the register the
list head is in; the first factor is what `counts_suffix` reads, the rest is what goes into its frame. -/
theorem count_cell_of_listAt {ws : List (BitVec 64)} {lim p : Nat} {hs : List Nat} {a r : BitVec 64}
    (hL : ListAt ws lim p hs) (hlim : lim ≤ ws.length) (hr : r = a + BitVec.ofNat 64 (8 * p)) :
    (a ↦₆₄* ws) =
      ((r ↦₃₂ (ws.getD p 0#64).extractLsb' 0 32) ∗
        (((r + 4#64) ↦₃₂ (ws.getD p 0#64).extractLsb' 32 32) ∗
          ((a ↦₆₄* ws.take p) ∗ ((r + 8#64) ↦₆₄* ws.drop (p + 1))))) := by
  rw [X86WP.Heap.WordList.words_cell a ws p (lt_of_listAt hL hlim), ← hr,
    X86WP.Heap.pointsTo64_halves r (ws.getD p 0#64), X86WP.Heap.SepProp.sepConj_assoc]

/-- The carved cell's value is the list's length. -/
theorem count_cell_val {ws : List (BitVec 64)} {lim p : Nat} {hs : List Nat}
    (hL : ListAt ws lim p hs) : ((ws.getD p 0#64).extractLsb' 0 32).toNat = hs.length := by
  have h := fld_count_of_listAt hL
  simp only [ConLecheX86.Prove.Store.fld, Nat.pow_zero, Nat.div_one] at h
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  omega

end ConLecheX86.F2.Prove.F7.StructEtaFullCounts
