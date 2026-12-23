import X86WP.Heap.Extra

open Kraken.X64

open X86WP.Heap SepProp

namespace ConLecheX86.Prove.F9

/-- `a ↦₃₂ᵣ* vs`: the 32-bit cells `vs` at `a`, `a + 4`, ..., read-only. -/
def pointsToWords32RO (a : BitVec 64) : List (BitVec 32) → SepProp
  | [] => emp
  | v :: vs => (a ↦₃₂ᵣ v) ∗ pointsToWords32RO (a + 4#64) vs

infix:70 " ↦₃₂ᵣ* " => pointsToWords32RO

theorem pointsToWords32RO_nil (a : BitVec 64) : (a ↦₃₂ᵣ* []) = emp := rfl
theorem pointsToWords32RO_cons (a : BitVec 64) (v : BitVec 32) (vs : List (BitVec 32)) :
    (a ↦₃₂ᵣ* (v :: vs)) = ((a ↦₃₂ᵣ v) ∗ ((a + 4#64) ↦₃₂ᵣ* vs)) := rfl

theorem ofNat_mul4 (i : Nat) : BitVec.ofNat 64 i * 4#64 = BitVec.ofNat 64 (4 * i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_comm]

theorem addr4_succ (a : BitVec 64) (k : Nat) :
    a + 4#64 + BitVec.ofNat 64 (4 * k) = a + BitVec.ofNat 64 (4 * (k + 1)) := by
  rw [BitVec.add_assoc]
  congr 1
  change BitVec.ofNat 64 4 + BitVec.ofNat 64 (4 * k) = BitVec.ofNat 64 (4 * (k + 1))
  rw [BitVec.ofNat_add_ofNat]
  congr 1
  omega

theorem words32RO_append (a : BitVec 64) (xs ys : List (BitVec 32)) :
    (a ↦₃₂ᵣ* (xs ++ ys)) = (a ↦₃₂ᵣ* xs) ∗ ((a + BitVec.ofNat 64 (4 * xs.length)) ↦₃₂ᵣ* ys) := by
  induction xs generalizing a with
  | nil => simp [pointsToWords32RO_nil, emp_sepConj]
  | cons v xs ih =>
    simp only [List.cons_append, pointsToWords32RO_cons, List.length_cons, ih (a + 4#64), sepConj_assoc]
    rw [addr4_succ]

/-- A read-only u32 list around cell `i`. -/
theorem words32RO_split (a : BitVec 64) (vs : List (BitVec 32)) (i : Nat) (hi : i < vs.length) :
    (a ↦₃₂ᵣ* vs) =
      (a ↦₃₂ᵣ* vs.take i) ∗ ((a + BitVec.ofNat 64 i * 4#64) ↦₃₂ᵣ vs.getD i 0#32) ∗
        ((a + BitVec.ofNat 64 i * 4#64 + 4#64) ↦₃₂ᵣ* vs.drop (i + 1)) := by
  conv => lhs; rw [← List.take_append_drop i vs]
  rw [words32RO_append, List.drop_eq_getElem_cons hi, pointsToWords32RO_cons, List.length_take,
    Nat.min_eq_left (Nat.le_of_lt hi), ofNat_mul4, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some]

/-- The same, at a 64-bit index register `j` (the effective address of `(%a,%j,4)`). -/
theorem words32RO_splitB (a j : BitVec 64) (vs : List (BitVec 32)) (hj : j.toNat < vs.length) :
    (a ↦₃₂ᵣ* vs) =
      (a ↦₃₂ᵣ* vs.take j.toNat) ∗ ((a + j * 4#64) ↦₃₂ᵣ vs.getD j.toNat 0#32) ∗
        ((a + j * 4#64 + 4#64) ↦₃₂ᵣ* vs.drop (j.toNat + 1)) := by
  have e : BitVec.ofNat 64 j.toNat = j := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have := words32RO_split a vs j.toNat hj
  rw [e] at this; exact this

end ConLecheX86.Prove.F9
