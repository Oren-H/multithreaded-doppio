import ConLecheX86.Prove.F11.G4T.FieldsOf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4T.FieldsOf

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G4T.Code.IbClassFieldsOf (code code_eq_text)

/-! ## The scan's facts -/

section Scan

/-- `rcx ≠ 0`: a pair is left. -/
theorem hits_lt {x : BitVec 64} {n j : Nat} (hx : x.toNat = n - j) (hj : j ≤ n) (hne : (x == 0#64) = false) :
    j < n := by
  have h1 : x ≠ 0#64 := by simpa using hne
  have h2 : x.toNat ≠ 0 := fun h => h1 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
  omega

/-- `rcx = 0`: every pair scanned. -/
theorem hits_eq {x : BitVec 64} {n j : Nat} (hx : x.toNat = n - j) (hj : j ≤ n) (he : x = 0#64) : j = n := by
  rw [he] at hx; simp only [BitVec.toNat_ofNat, Nat.zero_mod] at hx; omega

/-- The u32 comparison of `ebx = i` with a pair's field. -/
theorem ih_eq_iff {x : BitVec 64} {i q : Nat} (hx : x.toNat = i) (hi : i < 2 ^ 32) (hq : q < 2 ^ 32) :
    BitVec.setWidth 32 x = BitVec.ofNat 32 q ↔ q = i := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_setWidth, hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hq] at this
    exact this.symm
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hq, h]

/-- The pair cursor one pair on. -/
theorem ih_next (A : BitVec 64) (j : Nat) :
    A + BitVec.ofNat 64 (8 * j) + 8#64 = A + BitVec.ofNat 64 (8 * (j + 1)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The count one down. -/
theorem cnt_down {x : BitVec 64} {n j : Nat} (hx : x.toNat = n - j) (hj : j < n) :
    (x - 1#64).toNat = n - (j + 1) := by
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega), hx]
  simp only [BitVec.toNat_ofNat]; omega

/-- A miss: the count and the first class unchanged. -/
theorem hits_miss {ihs : List (Nat × Nat)} {i j : Nat} (hj : j < ihs.length) (he : (ihs[j]).1 ≠ i) :
    (hitsJ ihs i (j + 1)).length = (hitsJ ihs i j).length ∧
      ((hitsJ ihs i (j + 1)).getD 0 default).2 = ((hitsJ ihs i j).getD 0 default).2 := by
  rw [hitsJ_miss ihs i j hj he]; exact ⟨rfl, rfl⟩

/-- The first hit: one hit, its class. -/
theorem hits_first {ihs : List (Nat × Nat)} {i j : Nat} (hj : j < ihs.length) (he : (ihs[j]).1 = i)
    (h0 : (hitsJ ihs i j).length = 0) :
    (hitsJ ihs i (j + 1)).length = 1 ∧ ((hitsJ ihs i (j + 1)).getD 0 default).2 = (ihs[j]).2 := by
  rw [hitsJ_hit ihs i j hj he, List.eq_nil_of_length_eq_zero h0]
  exact ⟨rfl, rfl⟩

/-- A later hit: one more, the first class kept. -/
theorem hits_more {ihs : List (Nat × Nat)} {i j : Nat} (hj : j < ihs.length) (he : (ihs[j]).1 = i)
    (h0 : (hitsJ ihs i j).length ≠ 0) :
    (hitsJ ihs i (j + 1)).length = (hitsJ ihs i j).length + 1 ∧
      ((hitsJ ihs i (j + 1)).getD 0 default).2 = ((hitsJ ihs i j).getD 0 default).2 := by
  rw [hitsJ_hit ihs i j hj he, List.length_append, List.length_singleton,
    getD0_snoc _ _ _ h0]
  exact ⟨rfl, rfl⟩

theorem hitsJ_len_le (ihs : List (Nat × Nat)) (i j : Nat) : (hitsJ ihs i j).length ≤ j := by
  unfold hitsJ
  exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_take]; exact Nat.min_le_left _ _)

variable [XHost] (T : TierI)

end Scan

/-! ## The region -/

section RegionsH

variable [XHost] (T : TierI)

end RegionsH

end ConLecheX86.Prove.F11.G4T.FieldsOf
