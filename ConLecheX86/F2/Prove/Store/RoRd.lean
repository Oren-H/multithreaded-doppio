import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.Prove.F9.Words32RO
import X86WP.Heap.Store

open Kraken.X64

open X86WP X86WP.Heap SepProp

namespace ConLecheX86.F2.Prove.Store.RoRd

/-- Cell `idx` of a read-only list of 32-bit cells. -/
theorem ro_u32_0 {P F : SepProp} {a idx : BitVec 64} {vs : List (BitVec 32)}
    (h : P ⊢ ConLecheX86.Prove.F9.pointsToWords32RO a vs ∗ F) (hb : idx.toNat < vs.length) :
    X86WP.MemRd (Satisfies P) (a + idx * 4#64) .W32 (vs.getD idx.toNat 0#32) := by
  rw [ConLecheX86.Prove.F9.words32RO_splitB a idx vs hb] at h
  refine X86WP.Heap.MemRd.of_pts32RO (F := ConLecheX86.Prove.F9.pointsToWords32RO a (vs.take idx.toNat) ∗
    ConLecheX86.Prove.F9.pointsToWords32RO (a + idx * 4#64 + 4#64) (vs.drop (idx.toNat + 1)) ∗ F) (entails_trans h ?_)
  rw [show ∀ A B C D : SepProp, ((A ∗ B ∗ C) ∗ D) = (B ∗ (A ∗ C ∗ D)) from fun A B C D => by ac_rfl]
  exact entails_refl _

/-- A 32-bit load of the high half of word `i` of a read-only list. -/
theorem ro_hi {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {i : Nat}
    (h : P ⊢ (a ↦₆₄ᵣ* ws) ∗ F) (hk : (ea - a).toNat = 8 * i + 4) (hi : i < ws.length) :
    X86WP.MemRd (Satisfies P) ea .W32 ((ws.getD i 0#64 >>> (8 * 4)).setWidth 32) := by
  rw [X86WP.eq_add_of_toNat hk, ← BitVec.ofNat_add_ofNat, ← BitVec.add_assoc]
  exact X86WP.Heap.MemRd.of_words64RO_word (w := .W32) (o := 4) h (by decide) hi

/-- A 32-bit store at the start of word `i` of a list of 64-bit words: the word's low half. -/
theorem wr_lo32 {P F : SepProp} {a : BitVec 64} {ws : List (BitVec 64)} {i c : Nat} {v : BitVec 32}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hc : c = 8 * i) (hi : i < ws.length) :
    X86WP.MemWr (Satisfies P) (a + BitVec.ofNat 64 c) .W32 v
      (Satisfies ((a ↦₆₄* ws.set i (putW (ws.getD i 0#64) 0 .W32 v)) ∗ F)) := by
  subst hc
  simpa using X86WP.Heap.MemWr.of_words64_word (w := .W32) (o := 0) (v := v) h (by decide) hi

/-- A 64-bit store at the start of word `i` of a list of 64-bit words. -/
theorem wr_64 {P F : SepProp} {a : BitVec 64} {ws : List (BitVec 64)} {i c : Nat} {v : BitVec 64}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hc : c = 8 * i) (hi : i < ws.length) :
    X86WP.MemWr (Satisfies P) (a + BitVec.ofNat 64 c) .W64 v (Satisfies ((a ↦₆₄* ws.set i v) ∗ F)) := by
  subst hc
  exact X86WP.Heap.MemWr.of_words64_word64 h hi

/-- The displacement behind a base address, as the offset the read lemmas ask. -/
theorem off_eq (a : BitVec 64) {c n : Nat} (hc : c = n) (h : c < 2 ^ 64) : (a + BitVec.ofNat 64 c - a).toNat = n := by
  rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, hc]

end ConLecheX86.F2.Prove.Store.RoRd
