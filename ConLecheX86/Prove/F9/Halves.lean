import X86WP.Heap.Store
import ConLecheX86.Prove.F9.Words32RO
import X86WP.Heap.Lend
import ConLecheX86.Prove.F1.DeclView

open Kraken.X64

open X86WP.Heap SepProp

namespace ConLecheX86.Prove.F9.Pin

/-- The u32 halves of a word list, low half first (little-endian): cell `j` is bytes `4j .. 4j+3`. -/
def halves : List (BitVec 64) → List (BitVec 32)
  | [] => []
  | w :: ws => w.extractLsb' 0 32 :: w.extractLsb' 32 32 :: halves ws

@[simp] theorem halves_nil : halves [] = [] := rfl

theorem halves_cons (w : BitVec 64) (ws : List (BitVec 64)) :
    halves (w :: ws) = w.extractLsb' 0 32 :: w.extractLsb' 32 32 :: halves ws := rfl

@[simp] theorem halves_length (ws : List (BitVec 64)) : (halves ws).length = 2 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [halves_cons, List.length_cons, ih]; omega

theorem unpack64_split (w : BitVec 64) :
    unpack64 w = unpack32 (w.extractLsb' 0 32) ++ unpack32 (w.extractLsb' 32 32) := by
  show [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8,
      w.extractLsb' 32 8, w.extractLsb' 40 8, w.extractLsb' 48 8, w.extractLsb' 56 8] =
    [(w.extractLsb' 0 32).extractLsb' 0 8, (w.extractLsb' 0 32).extractLsb' 8 8,
      (w.extractLsb' 0 32).extractLsb' 16 8, (w.extractLsb' 0 32).extractLsb' 24 8] ++
    [(w.extractLsb' 32 32).extractLsb' 0 8, (w.extractLsb' 32 32).extractLsb' 8 8,
      (w.extractLsb' 32 32).extractLsb' 16 8, (w.extractLsb' 32 32).extractLsb' 24 8]
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext i hi; simp [BitVec.getElem_extractLsb']) <;>
    first
    | (intro _; omega)
    | (rw [show 32 + (8 + i) = 40 + i by omega]; simp; omega)
    | (rw [show 32 + (16 + i) = 48 + i by omega]; simp; omega)
    | (rw [show 32 + (24 + i) = 56 + i by omega]; simp; omega)

/-- A 64-bit cell is its two u32 halves. -/
theorem pts64_halves (a w : BitVec 64) :
    (a ↦₆₄ w) = (a ↦₃₂ w.extractLsb' 0 32) ∗ ((a + 4#64) ↦₃₂ w.extractLsb' 32 32) := by
  rw [pointsTo64_eq_pointsToBytes, unpack64_split, pointsToBytes_append, pointsTo32_eq_pointsToBytes,
    pointsTo32_eq_pointsToBytes, unpack32_length]

theorem add4_add4 (a : BitVec 64) : a + 4#64 + 4#64 = a + 8#64 := by
  rw [BitVec.add_assoc]; rfl

/-- **A word list is its u32 halves.** -/
theorem words64_halves (a : BitVec 64) (ws : List (BitVec 64)) : (a ↦₆₄* ws) = (a ↦₃₂* halves ws) := by
  induction ws generalizing a with
  | nil => rfl
  | cons w ws ih =>
    rw [pointsToWords64_cons, halves_cons, pointsToWords32_cons, pointsToWords32_cons, pts64_halves, ih,
      add4_add4, sepConj_assoc]

/-- **A slice of a u32 list**: the cells before `i`, the `n` cells from `i`, the cells after. -/
theorem words32_slice (a : BitVec 64) (vs : List (BitVec 32)) (i n : Nat) (h : i + n ≤ vs.length) :
    (a ↦₃₂* vs) = (a ↦₃₂* vs.take i) ∗ ((a + BitVec.ofNat 64 (4 * i)) ↦₃₂* (vs.drop i).take n) ∗
      ((a + BitVec.ofNat 64 (4 * (i + n))) ↦₃₂* vs.drop (i + n)) := by
  have e1 := WordList.words32_append a (vs.take i) (vs.drop i)
  rw [List.take_append_drop, List.length_take_of_le (by omega)] at e1
  have e2 := WordList.words32_append (a + BitVec.ofNat 64 (4 * i)) ((vs.drop i).take n) ((vs.drop i).drop n)
  rw [List.take_append_drop, List.length_take_of_le (by simp; omega), List.drop_drop] at e2
  rw [e1, e2]
  have e3 : a + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 (4 * n) = a + BitVec.ofNat 64 (4 * (i + n)) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega
  rw [e3]

/-- **A u32 list lends itself read-only.** -/
theorem lends_words32 (a : BitVec 64) (vs : List (BitVec 32)) : Lends (a ↦₃₂* vs) (a ↦₃₂ᵣ* vs) := by
  induction vs generalizing a with
  | nil => exact Lends.emp
  | cons v vs ih =>
    rw [pointsToWords32_cons, ConLecheX86.Prove.F9.pointsToWords32RO_cons]
    exact Lends.sepConj (Lends.pointsTo32 a v) (ih _)

/-- A u32 list holds no read-only cell. -/
theorem noRO_words32 (a : BitVec 64) (vs : List (BitVec 32)) : NoRO (a ↦₃₂* vs) := by
  induction vs generalizing a with
  | nil => exact NoRO.emp
  | cons v vs ih => exact NoRO.sepConj (NoRO.pointsTo32 a v) (ih _)

theorem halves_getD (ws : List (BitVec 64)) (o j : Nat) :
    ((halves ws).getD (2 * o + j) 0#32).toNat = ConLecheX86.Prove.F1.Decl.u32At ws o j := by
  rw [show ConLecheX86.Prove.F1.Decl.u32At ws o j =
    (ws.getD (o + j / 2) 0#64).toNat / 2 ^ (32 * (j % 2)) % 2 ^ 32 from rfl]
  induction ws generalizing o j with
  | nil => simp
  | cons w ws ih =>
    rcases o with _ | o
    · rcases j with _ | _ | j
      · simp [halves_cons, BitVec.extractLsb'_toNat]
      · simp [halves_cons, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
      · have e : 2 * 0 + (j + 2) = 2 * 0 + j + 2 := by omega
        rw [e, halves_cons, List.getD_cons_succ, List.getD_cons_succ, ih 0 j]
        have e2 : 0 + (j + 2) / 2 = (0 + j / 2) + 1 := by omega
        have e3 : (j + 2) % 2 = j % 2 := by omega
        rw [e2, e3, List.getD_cons_succ]
    · have e : 2 * (o + 1) + j = 2 * o + j + 2 := by omega
      rw [e, halves_cons, List.getD_cons_succ, List.getD_cons_succ, ih o j]
      have e2 : o + 1 + j / 2 = (o + j / 2) + 1 := by omega
      rw [e2, List.getD_cons_succ]

end ConLecheX86.Prove.F9.Pin
