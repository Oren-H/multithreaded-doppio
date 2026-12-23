import X86WP.Heap.FldSimp
import X86WP.Heap.Words

open Kraken.X64

open X86WP X86WP.Heap SepProp

namespace ConLecheX86.Prove.Env.Halves

/-- Each word as its two 32-bit halves, low half first. -/
def halves : List (BitVec 64) → List (BitVec 32)
  | [] => []
  | w :: ws => w.extractLsb' 0 32 :: w.extractLsb' 32 32 :: halves ws

/-- Pairs of 32-bit cells as words (the first of a pair is the low half); a last odd cell zero-extended. -/
def join32 : List (BitVec 32) → List (BitVec 64)
  | [] => []
  | [a] => [a.setWidth 64]
  | a :: b :: r => (b ++ a) :: join32 r

theorem length_halves (ws : List (BitVec 64)) : (halves ws).length = 2 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [halves, List.length_cons, ih]; omega

theorem halves_append (xs ys : List (BitVec 64)) : halves (xs ++ ys) = halves xs ++ halves ys := by
  induction xs with
  | nil => rfl
  | cons w ws ih => simp only [List.cons_append, halves, ih]

theorem halves_drop (ws : List (BitVec 64)) (k : Nat) : (halves ws).drop (2 * k) = halves (ws.drop k) := by
  induction ws generalizing k with
  | nil => simp [halves]
  | cons w ws ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [show 2 * (k + 1) = 2 * k + 2 by omega]
      simp only [halves, List.drop_succ_cons]
      exact ih k

theorem append_toNat (a b : BitVec 32) : (b ++ a).toNat = a.toNat + b.toNat * 2 ^ 32 := by
  rw [BitVec.toNat_append, Nat.shiftLeft_eq, mul_two_pow_lor _ a.isLt]

theorem extract_lo (a b : BitVec 32) : (b ++ a).extractLsb' 0 32 = a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, append_toNat, Nat.shiftRight_zero]
  have := a.isLt; omega

theorem extract_hi (a b : BitVec 32) : (b ++ a).extractLsb' 32 32 = b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, append_toNat, Nat.shiftRight_eq_div_pow]
  have := a.isLt; have := b.isLt
  rw [Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt (by omega)]
  omega

theorem halves_join (vs : List (BitVec 32)) (h : vs.length % 2 = 0) : halves (join32 vs) = vs := by
  induction vs using join32.induct with
  | case1 => rfl
  | case2 a => simp at h
  | case3 a b r ih =>
    simp only [join32, halves, extract_lo, extract_hi]
    simp only [List.length_cons] at h
    rw [ih (by omega)]

theorem length_join32 (vs : List (BitVec 32)) (h : vs.length % 2 = 0) : (join32 vs).length = vs.length / 2 := by
  have := length_halves (join32 vs)
  rw [halves_join vs h] at this
  omega

/-- The u32 number `i` of the words `join32 vs`. -/
theorem u32At_join32 (vs : List (BitVec 32)) (h : vs.length % 2 = 0) (i : Nat) (hi : i < vs.length) :
    ((join32 vs).getD (i / 2) 0).extractLsb' (32 * (i % 2)) 32 = vs.getD i 0 := by
  induction vs using join32.induct generalizing i with
  | case1 => simp at hi
  | case2 a => simp at h
  | case3 a b r ih =>
    simp only [List.length_cons] at h hi
    rcases i with _ | _ | i
    · simp [join32, extract_lo]
    · simp [join32, extract_hi]
    · have e : (i + 2) / 2 = i / 2 + 1 := by omega
      rw [e, show (i + 2) % 2 = i % 2 by omega]
      simp only [join32, List.getD_cons_succ]
      exact ih (by omega) i (by omega)

theorem words_halves (a : BitVec 64) (ws : List (BitVec 64)) : (a ↦₆₄* ws) = (a ↦₃₂* halves ws) := by
  induction ws generalizing a with
  | nil => rfl
  | cons w ws ih =>
    rw [pointsToWords64_cons, halves, pointsToWords32_cons, pointsToWords32_cons, pointsTo64_halves, ih,
      sepConj_assoc]
    congr 3
    rw [BitVec.add_assoc]; rfl

end ConLecheX86.Prove.Env.Halves
