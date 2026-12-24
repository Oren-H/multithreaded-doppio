import ConLecheX86.F2.Prove.Lvl.Nf.Load
import ConLecheX86.F2.Prove.Lvl.Nf.GoState

open Kraken.X64
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Level.Nf

namespace ConLecheX86.F2.Prove.Lvl.Nf

/-- The pool with the five words of piece `e` written. -/
def put5 (W : List (BitVec 64)) (e : Nat) (a b c d f : BitVec 64) : List (BitVec 64) :=
  ((((W.set (5 * e) a).set (5 * e + 1) b).set (5 * e + 2) c).set (5 * e + 3) d).set (5 * e + 4) f

theorem put5_length (W : List (BitVec 64)) (e : Nat) (a b c d f : BitVec 64) : (put5 W e a b c d f).length = W.length := by simp only [put5, List.length_set]

/-- Outside the piece nothing changes. -/
theorem put5_other (W : List (BitVec 64)) {e j : Nat} (a b c d f : BitVec 64) (h : j < 5 * e ∨ 5 * e + 5 ≤ j) : (put5 W e a b c d f).getD j 0#64 = W.getD j 0#64 := by
  unfold put5
  rw [getD_set_ne (by omega), getD_set_ne (by omega), getD_set_ne (by omega), getD_set_ne (by omega), getD_set_ne (by omega)]

/-- The piece written. -/
theorem pcAt_put5 {W : List (BitVec 64)} {e : Nat} (a b c d f : BitVec 64) (h : 5 * e + 5 ≤ W.length) :
    pcAt (put5 W e a b c d f) e = ⟨a, b, c, d, (f.setWidth 32).toNat, (f >>> 32).toNat⟩ := by
  have e0 : (put5 W e a b c d f).getD (5 * e) 0#64 = a := by
    unfold put5; iterate 4 rw [getD_set_ne (by omega)]
    rw [getD_set_eq (by omega)]
  have e1 : (put5 W e a b c d f).getD (5 * e + 1) 0#64 = b := by
    unfold put5; iterate 3 rw [getD_set_ne (by omega)]
    rw [getD_set_eq (by simp only [List.length_set]; omega)]
  have e2 : (put5 W e a b c d f).getD (5 * e + 2) 0#64 = c := by
    unfold put5; iterate 2 rw [getD_set_ne (by omega)]
    rw [getD_set_eq (by simp only [List.length_set]; omega)]
  have e3 : (put5 W e a b c d f).getD (5 * e + 3) 0#64 = d := by
    unfold put5; rw [getD_set_ne (by omega), getD_set_eq (by simp only [List.length_set]; omega)]
  have e4 : (put5 W e a b c d f).getD (5 * e + 4) 0#64 = f := by
    unfold put5; rw [getD_set_eq (by simp only [List.length_set]; omega)]
  unfold pcAt
  rw [e0, e1, e2, e3, e4]

theorem put5_below (W : List (BitVec 64)) {e n : Nat} (a b c d f : BitVec 64) (h : n ≤ 5 * e) : SameBelow n W (put5 W e a b c d f) :=
  ⟨put5_length .., fun _ hj => put5_other W a b c d f (by omega)⟩

/-- A list grown by the piece written behind it. -/
theorem pcs_put5 {W : List (BitVec 64)} {s n : Nat} (a b c d f : BitVec 64) : pcs (put5 W (s + n) a b c d f) s (n + 1) = pcs W s n ++ [pcAt (put5 W (s + n) a b c d f) (s + n)] := by
  rw [pcs_last, (put5_below W a b c d f (Nat.le_refl (5 * (s + n)))).pcs (Nat.le_refl _)]

/-- Piece `i`'s set with the last word `v`, written to `e`. -/
def putv (W : List (BitVec 64)) (i e : Nat) (v : BitVec 64) : List (BitVec 64) :=
  put5 W e (W.getD (5 * i) 0#64) (W.getD (5 * i + 1) 0#64) (W.getD (5 * i + 2) 0#64) (W.getD (5 * i + 3) 0#64) v

theorem pcAt_copy {W : List (BitVec 64)} {i e : Nat} (h : 5 * e + 5 ≤ W.length) : pcAt (putv W i e (W.getD (5 * i + 4) 0#64)) e = pcAt W i := pcAt_put5 _ _ _ _ _ h

theorem pcAt_cond {W : List (BitVec 64)} {i e : Nat} (h : 5 * e + 5 ≤ W.length) : pcAt (putv W i e 0#64) e = (pcAt W i).cond := pcAt_put5 _ _ _ _ _ h

theorem put_steps {B a c : BitVec 64} {W : List (BitVec 64)} {F : SepProp} {i j : Nat} (ha : a = At B i) (hc : c = At B j) (hij : i ≠ j)
    (hi : 5 * i + 5 ≤ W.length) (hj : 5 * j + 5 ≤ W.length) (hW : 8 * W.length < 2 ^ 64) :
    ∃ W1 W2 W3 W4 : List (BitVec 64),
      (MemRd (Satisfies ((B ↦₆₄* W) ∗ F)) a .W64 (W.getD (5 * i) 0#64) ∧ MemWr (Satisfies ((B ↦₆₄* W) ∗ F)) c .W64 (W.getD (5 * i) 0#64) (Satisfies ((B ↦₆₄* W1) ∗ F))) ∧
      (MemRd (Satisfies ((B ↦₆₄* W1) ∗ F)) (a + 8#64) .W64 (W.getD (5 * i + 1) 0#64) ∧
        MemWr (Satisfies ((B ↦₆₄* W1) ∗ F)) (c + 8#64) .W64 (W.getD (5 * i + 1) 0#64) (Satisfies ((B ↦₆₄* W2) ∗ F))) ∧
      (MemRd (Satisfies ((B ↦₆₄* W2) ∗ F)) (a + 16#64) .W64 (W.getD (5 * i + 2) 0#64) ∧
        MemWr (Satisfies ((B ↦₆₄* W2) ∗ F)) (c + 16#64) .W64 (W.getD (5 * i + 2) 0#64) (Satisfies ((B ↦₆₄* W3) ∗ F))) ∧
      (MemRd (Satisfies ((B ↦₆₄* W3) ∗ F)) (a + 24#64) .W64 (W.getD (5 * i + 3) 0#64) ∧
        MemWr (Satisfies ((B ↦₆₄* W3) ∗ F)) (c + 24#64) .W64 (W.getD (5 * i + 3) 0#64) (Satisfies ((B ↦₆₄* W4) ∗ F))) ∧
      MemRd (Satisfies ((B ↦₆₄* W4) ∗ F)) (a + 32#64) .W64 (W.getD (5 * i + 4) 0#64) ∧
        ∀ v, MemWr (Satisfies ((B ↦₆₄* W4) ∗ F)) (c + 32#64) .W64 v (Satisfies ((B ↦₆₄* putv W i j v) ∗ F)) := by
  have rd : ∀ (V : List (BitVec 64)) (o : Nat), V.length = W.length → o < 5 → V.getD (5 * i + o) 0#64 = W.getD (5 * i + o) 0#64 →
      MemRd (Satisfies ((B ↦₆₄* V) ∗ F)) (a + BitVec.ofNat 64 (8 * o)) .W64 (W.getD (5 * i + o) 0#64) := fun V o hl ho he => by
    have := X86WP.Heap.MemRd.of_words64_in (P := (B ↦₆₄* V) ∗ F) (F := F) (entails_refl _) (addr_off (j := 8 * o) ha (by omega)) (by omega) (by omega)
    rwa [show (40 * i + 8 * o) / 8 = 5 * i + o by omega, he] at this
  have wr : ∀ (V : List (BitVec 64)) (o : Nat) (v : BitVec 64), V.length = W.length → o < 5 →
      MemWr (Satisfies ((B ↦₆₄* V) ∗ F)) (c + BitVec.ofNat 64 (8 * o)) .W64 v (Satisfies ((B ↦₆₄* V.set (5 * j + o) v) ∗ F)) := fun V o v hl ho => by
    have := X86WP.Heap.MemWr.of_words64_in (P := (B ↦₆₄* V) ∗ F) (F := F) (v := v) (entails_refl _) (addr_off (j := 8 * o) hc (by omega)) (by omega) (by omega)
    rwa [show (40 * j + 8 * o) / 8 = 5 * j + o by omega] at this
  have a0 : ∀ x : BitVec 64, x + BitVec.ofNat 64 (8 * 0) = x := fun x => BitVec.add_zero x
  have r0 := rd W 0 rfl (by decide) rfl
  have w0 := wr W 0 (W.getD (5 * i) 0#64) rfl (by decide)
  rw [a0] at r0 w0
  refine ⟨_, _, _, _, ⟨r0, w0⟩, ⟨rd _ 1 ?_ (by decide) ?_, wr _ 1 _ ?_ (by decide)⟩, ⟨rd _ 2 ?_ (by decide) ?_, wr _ 2 _ ?_ (by decide)⟩, ⟨rd _ 3 ?_ (by decide) ?_, wr _ 3 _ ?_ (by decide)⟩,
    rd _ 4 ?_ (by decide) ?_, fun v => wr _ 4 v ?_ (by decide)⟩
  all_goals first
    | (simp only [List.length_set]; done)
    | (repeat rw [getD_set_ne (by omega)])

end ConLecheX86.F2.Prove.Lvl.Nf
