import X86WP.Heap.Pick
import X86WP.Heap.Narrow
import X86WP.Rules.Gap.Stack
import ConLecheX86.Pilot.WordArrays

open X86WP.Heap SepProp

namespace ConLecheX86.Prove.Store

theorem words_cell (a : BitVec 64) (ws : List (BitVec 64)) (j : Nat) (hj : j < ws.length) :
    (a ↦₆₄* ws) = ((a + BitVec.ofNat 64 (8 * j)) ↦₆₄ ws.getD j 0#64) ∗
      ((a ↦₆₄* ws.take j) ∗ ((a + BitVec.ofNat 64 (8 * j) + 8#64) ↦₆₄* ws.drop (j + 1))) := by
  rw [ConLecheX86.WordArrays.words_split a ws j hj, ConLecheX86.WordArrays.ofNat_mul8, sepConj_left_comm]

theorem words_cell_set (a : BitVec 64) (ws : List (BitVec 64)) (j : Nat) (hj : j < ws.length) (v : BitVec 64) :
    ((a + BitVec.ofNat 64 (8 * j)) ↦₆₄ v) ∗
      ((a ↦₆₄* ws.take j) ∗ ((a + BitVec.ofNat 64 (8 * j) + 8#64) ↦₆₄* ws.drop (j + 1))) =
      (a ↦₆₄* ws.set j v) := by
  rw [sepConj_left_comm, ← ConLecheX86.WordArrays.ofNat_mul8, ConLecheX86.WordArrays.words_set a ws j hj]

theorem MemWr.weaken {M M' M'' : DataMem → Prop} {a : BitVec 64} {w : Width} {v : w.type}
    (h : X86WP.MemWr M a w v M') (hw : ∀ m, M' m → M'' m) : X86WP.MemWr M a w v M'' :=
  fun m hm => ⟨(h m hm).1, hw _ (h m hm).2⟩

private theorem addr_idx {a ea : BitVec 64} {off : Nat} (hk : (ea - a).toNat = off) (hal : off % 8 = 0) :
    ea = a + BitVec.ofNat 64 (8 * (off / 8)) := by
  rw [X86WP.eq_add_of_toNat hk]; congr 2; omega

/-- A 64-bit load inside a word list. -/
@[xside] theorem MemRd.of_words64_in {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {off : Nat}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hk : (ea - a).toNat = off) (hal : off % 8 = 0) (hoff : off / 8 < ws.length) :
    X86WP.MemRd (Satisfies P) ea .W64 (ws.getD (off / 8) 0#64) := by
  rw [addr_idx hk hal]
  rw [words_cell a ws _ hoff, sepConj_assoc] at h
  exact MemRd.of_pts64 h

/-- A load of any width at the start of a word of a word list (the value: the word's low bits). -/
@[xside] theorem MemRd.of_words64_in_low {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {off : Nat}
    {w : Width} (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hk : (ea - a).toNat = off) (hal : off % 8 = 0)
    (hoff : off / 8 < ws.length) :
    X86WP.MemRd (Satisfies P) ea w ((ws.getD (off / 8) 0#64).setWidth w.bits) := by
  rw [addr_idx hk hal]
  rw [words_cell a ws _ hoff, sepConj_assoc] at h
  exact MemRd.of_pts64_low h

/-- A 64-bit store inside a word list. -/
@[xside] theorem MemWr.of_words64_in {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {off : Nat}
    {v : BitVec 64} (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hk : (ea - a).toNat = off) (hal : off % 8 = 0)
    (hoff : off / 8 < ws.length) :
    X86WP.MemWr (Satisfies P) ea .W64 v (Satisfies ((a ↦₆₄* ws.set (off / 8) v) ∗ F)) := by
  rw [addr_idx hk hal]
  rw [words_cell a ws _ hoff, sepConj_assoc] at h
  refine MemWr.weaken (MemWr.of_pts64 (v := v) h) ?_
  intro m hm
  rw [← sepConj_assoc, words_cell_set a ws _ hoff v] at hm
  exact hm

end ConLecheX86.Prove.Store

attribute [xnorm] List.length_set

/-! ## Lists of 32-bit cells (the 4-byte hot slots of R0 X1-1) -/

namespace ConLecheX86.Prove.Store

/-- `a ↦₃₂* vs`: the 32-bit cells `vs` at `a`, `a + 4`, ... (the analogue of the heap layer's `↦₆₄*`). -/
def pointsToWords32 (a : BitVec 64) : List (BitVec 32) → SepProp
  | [] => emp
  | v :: vs => (a ↦₃₂ v) ∗ pointsToWords32 (a + 4#64) vs

scoped infix:70 " ↦₃₂* " => pointsToWords32

theorem pointsToWords32_nil (a : BitVec 64) : (a ↦₃₂* []) = emp := rfl
theorem pointsToWords32_cons (a : BitVec 64) (v : BitVec 32) (vs : List (BitVec 32)) :
    (a ↦₃₂* (v :: vs)) = ((a ↦₃₂ v) ∗ ((a + 4#64) ↦₃₂* vs)) := rfl

theorem addr4_succ (a : BitVec 64) (k : Nat) :
    a + 4#64 + BitVec.ofNat 64 (4 * k) = a + BitVec.ofNat 64 (4 * (k + 1)) := by
  rw [BitVec.add_assoc]; congr 1
  change BitVec.ofNat 64 4 + BitVec.ofNat 64 (4 * k) = BitVec.ofNat 64 (4 * (k + 1))
  rw [BitVec.ofNat_add_ofNat]; congr 1; omega

theorem pointsToWords32_append (a : BitVec 64) (xs ys : List (BitVec 32)) :
    (a ↦₃₂* (xs ++ ys)) = (a ↦₃₂* xs) ∗ ((a + BitVec.ofNat 64 (4 * xs.length)) ↦₃₂* ys) := by
  induction xs generalizing a with
  | nil => simp [pointsToWords32_nil, emp_sepConj]
  | cons v xs ih =>
    simp only [List.cons_append, pointsToWords32_cons, List.length_cons, ih (a + 4#64), sepConj_assoc]
    rw [addr4_succ]

theorem words32_cell (a : BitVec 64) (vs : List (BitVec 32)) (j : Nat) (hj : j < vs.length) :
    (a ↦₃₂* vs) = ((a + BitVec.ofNat 64 (4 * j)) ↦₃₂ vs.getD j 0#32) ∗
      ((a ↦₃₂* vs.take j) ∗ ((a + BitVec.ofNat 64 (4 * j) + 4#64) ↦₃₂* vs.drop (j + 1))) := by
  conv => lhs; rw [← List.take_append_drop j vs]
  rw [pointsToWords32_append, List.drop_eq_getElem_cons hj, pointsToWords32_cons, List.length_take,
    Nat.min_eq_left (Nat.le_of_lt hj), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
    Option.getD_some, sepConj_left_comm]

theorem words32_cell_set (a : BitVec 64) (vs : List (BitVec 32)) (j : Nat) (hj : j < vs.length) (v : BitVec 32) :
    ((a + BitVec.ofNat 64 (4 * j)) ↦₃₂ v) ∗
      ((a ↦₃₂* vs.take j) ∗ ((a + BitVec.ofNat 64 (4 * j) + 4#64) ↦₃₂* vs.drop (j + 1))) =
      (a ↦₃₂* vs.set j v) := by
  have hj' : j < (vs.set j v).length := by rw [List.length_set]; exact hj
  rw [words32_cell a (vs.set j v) j hj', List.take_set_of_le (Nat.le_refl j),
    List.drop_set_of_lt (Nat.lt_succ_self j), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj',
    Option.getD_some, List.getElem_set_self]

private theorem addr_idx4 {a ea : BitVec 64} {off : Nat} (hk : (ea - a).toNat = off) (hal : off % 4 = 0) :
    ea = a + BitVec.ofNat 64 (4 * (off / 4)) := by
  rw [X86WP.eq_add_of_toNat hk]; congr 2; omega

/-- A 32-bit load inside a list of 32-bit cells. -/
@[xside] theorem MemRd.of_words32_in {P F : SepProp} {a ea : BitVec 64} {vs : List (BitVec 32)} {off : Nat}
    (h : P ⊢ (a ↦₃₂* vs) ∗ F) (hk : (ea - a).toNat = off) (hal : off % 4 = 0) (hoff : off / 4 < vs.length) :
    X86WP.MemRd (Satisfies P) ea .W32 (vs.getD (off / 4) 0#32) := by
  rw [addr_idx4 hk hal]
  rw [words32_cell a vs _ hoff, sepConj_assoc] at h
  exact MemRd.of_pts32 h

/-- A 32-bit store inside a list of 32-bit cells. -/
@[xside] theorem MemWr.of_words32_in {P F : SepProp} {a ea : BitVec 64} {vs : List (BitVec 32)} {off : Nat}
    {v : BitVec 32} (h : P ⊢ (a ↦₃₂* vs) ∗ F) (hk : (ea - a).toNat = off) (hal : off % 4 = 0)
    (hoff : off / 4 < vs.length) :
    X86WP.MemWr (Satisfies P) ea .W32 v (Satisfies ((a ↦₃₂* vs.set (off / 4) v) ∗ F)) := by
  rw [addr_idx4 hk hal]
  rw [words32_cell a vs _ hoff, sepConj_assoc] at h
  refine MemWr.weaken (MemWr.of_pts32 (v := v) h) ?_
  intro m hm
  rw [← sepConj_assoc, words32_cell_set a vs _ hoff v] at hm
  exact hm

end ConLecheX86.Prove.Store
