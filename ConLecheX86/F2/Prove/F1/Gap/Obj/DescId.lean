import ConLecheX86.Prove.F1.PiObjMem

open Kraken.X64

open X86WP.Heap X86WP.Mech
open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Obj ConLecheX86.Prove.F1.Desc

namespace ConLecheX86.Prove.F1.PlacedObj

def idk (k j : Nat) : Nat :=
  ((if k = 1 then [1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3] else if k = 2 then [0, 1, 0, 1, 1, 0, 0, 3] else if k = 3 then [1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 3]
    else if k = 4 then [1, 0, 3] else [1] : List Nat)).getD j 0

/-- A row as four words, its last byte `i`. -/
def rowWords (r : Row) (i : Nat) : List (BitVec 64) :=
  [BitVec.ofNat 64 r.lo, BitVec.ofNat 64 r.hi, BitVec.ofNat 64 (r.bit + 2 ^ 32 * r.vk + 2 ^ 40 * r.off + 2 ^ 48 * r.sub + 2 ^ 56 * i), 0#64]

/-- The rows from number `j` on. -/
def rowsFrom (k : Nat) : Nat → List Row → List (BitVec 64)
  | _, [] => []
  | j, r :: rs => rowWords r (idk k j) ++ rowsFrom k (j + 1) rs

/-- The rows' words of the descriptor `k`. -/
def rowsW (k : Nat) : List (BitVec 64) := rowsFrom k 0 (tabOf k).rows

/-- The words of the descriptor of kind `k`. -/
def descWords (k : Nat) : List (BitVec 64) :=
  [BitVec.ofNat 64 (tabOf k).m, BitVec.ofNat 64 (tabOf k).req, BitVec.ofNat 64 (tabOf k).words, 0#64] ++ rowsW k

theorem rowsFrom_length (k : Nat) : ∀ (rs : List Row) (j : Nat), (rowsFrom k j rs).length = 4 * rs.length
  | [], _ => rfl
  | r :: rs, j => by
    have hl : (rowWords r (idk k j)).length = 4 := rfl
    simp only [rowsFrom, List.length_append, hl, rowsFrom_length k rs (j + 1), List.length_cons]; omega

theorem rowsW_length (k : Nat) : (rowsW k).length = 4 * (tabOf k).m := by rw [rowsW, rowsFrom_length, tabOf_m]

theorem descWords_length (k : Nat) : (descWords k).length = 4 + 4 * (tabOf k).m := by
  simp only [descWords, List.length_append, rowsW_length]; rfl

theorem descWords_same (k : Nat) : (descWords k).length = (Desc.descWords k).length := by rw [descWords_length, Desc.descWords_length]

theorem descWords_get0 (k : Nat) : (descWords k).getD 0 0#64 = BitVec.ofNat 64 (tabOf k).m := by simp [descWords]

theorem descWords_get1 (k : Nat) : (descWords k).getD 1 0#64 = BitVec.ofNat 64 (tabOf k).req := by simp [descWords]

theorem descWords_get2 (k : Nat) : (descWords k).getD 2 0#64 = BitVec.ofNat 64 (tabOf k).words := by simp [descWords]

theorem mem5 {k : Nat} (h1 : 1 ≤ k) (h5 : k ≤ 5) : k ∈ [1, 2, 3, 4, 5] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

theorem rowsW_get2_l : ∀ k ∈ [1, 2, 3, 4, 5], ∀ j ∈ List.range (tabOf k).m, (rowsW k).getD (4 * j + 2) 0#64 =
    BitVec.ofNat 64 ((rowOf k j).bit + 2 ^ 32 * (rowOf k j).vk + 2 ^ 40 * (rowOf k j).off + 2 ^ 48 * (rowOf k j).sub + 2 ^ 56 * idk k j) := by
  decide +kernel

theorem rowsW_get2 {k : Nat} (h1 : 1 ≤ k) (h5 : k ≤ 5) {j : Nat} (hj : j < (tabOf k).m) : (rowsW k).getD (4 * j + 2) 0#64 =
    BitVec.ofNat 64 ((rowOf k j).bit + 2 ^ 32 * (rowOf k j).vk + 2 ^ 40 * (rowOf k j).off + 2 ^ 48 * (rowOf k j).sub + 2 ^ 56 * idk k j) :=
  rowsW_get2_l k (mem5 h1 h5) j (List.mem_range.mpr hj)

theorem rowPack_l : ∀ k ∈ [1, 2, 3, 4, 5], ∀ j ∈ List.range (tabOf k).m, Key.rowPack (rowsW k) j = Key.rowPack (Obj.rowsW k) j := by decide +kernel

theorem key_of_pack {k j : Nat} {cs : List Char} (hk1 : 1 ≤ k) (hk5 : k ≤ 5) (hj : j < (tabOf k).m) (hlet : ∀ c ∈ cs, Key.IsLetter c) (hlen : cs.length ≤ 15)
    (hp : Key.PACK cs = Key.rowPack (rowsW k) j) : ConLeche.Frontend.Key.ofString (String.ofList cs) = keyOf k j :=
  Obj.key_of_pack hk1 hk5 hj hlet hlen (hp.trans (rowPack_l k (mem5 hk1 hk5) j (List.mem_range.mpr hj)))

theorem idk_l : ∀ k ∈ [1, 2, 3, 4, 5], ∀ j ∈ List.range (tabOf k).m, idk k j ≤ 3 ∧ ((rowOf k j).vk = 2 ∨ (rowOf k j).vk = 4 → idk k j = 0) ∧
    ((rowOf k j).vk = 3 → 1 ≤ idk k j) := by decide +kernel

theorem idk_le {k : Nat} (h1 : 1 ≤ k) (h5 : k ≤ 5) {j : Nat} (hj : j < (tabOf k).m) : idk k j ≤ 3 := (idk_l k (mem5 h1 h5) j (List.mem_range.mpr hj)).1

theorem idk_bool {k : Nat} (h1 : 1 ≤ k) (h5 : k ≤ 5) {j : Nat} (hj : j < (tabOf k).m) (h : (rowOf k j).vk = 2) : idk k j = 0 :=
  (idk_l k (mem5 h1 h5) j (List.mem_range.mpr hj)).2.1 (.inl h)

theorem idk_list {k : Nat} (h1 : 1 ≤ k) (h5 : k ≤ 5) {j : Nat} (hj : j < (tabOf k).m) (h : (rowOf k j).vk = 3) : 1 ≤ idk k j :=
  (idk_l k (mem5 h1 h5) j (List.mem_range.mpr hj)).2.2 h

/-! ## The fields of a row's word 2 -/

section Fields
variable {bit vk off sub i : Nat} (hb : bit < 2 ^ 32) (hv : vk < 256) (ho : off < 256) (hs : sub < 256) (hi : i < 256)
include hb hv ho hs hi

theorem row_bit : (BitVec.ofNat 64 (bit + 2 ^ 32 * vk + 2 ^ 40 * off + 2 ^ 48 * sub + 2 ^ 56 * i)).setWidth 32 = BitVec.ofNat 32 bit := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem row_vk : ((BitVec.ofNat 64 (bit + 2 ^ 32 * vk + 2 ^ 40 * off + 2 ^ 48 * sub + 2 ^ 56 * i)) >>> 32).setWidth 8 = BitVec.ofNat 8 vk := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem row_off : ((BitVec.ofNat 64 (bit + 2 ^ 32 * vk + 2 ^ 40 * off + 2 ^ 48 * sub + 2 ^ 56 * i)) >>> 40).setWidth 8 = BitVec.ofNat 8 off := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem row_sub : ((BitVec.ofNat 64 (bit + 2 ^ 32 * vk + 2 ^ 40 * off + 2 ^ 48 * sub + 2 ^ 56 * i)) >>> 48).setWidth 8 = BitVec.ofNat 8 sub := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem row_idk : ((BitVec.ofNat 64 (bit + 2 ^ 32 * vk + 2 ^ 40 * off + 2 ^ 48 * sub + 2 ^ 56 * i)) >>> 56).setWidth 8 = BitVec.ofNat 8 i := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

end Fields

/-! ## The descriptors in memory -/

variable [XHost]

/-- **The five descriptors in memory**, read-only, each at its label. -/
def DescImg : SepProp :=
  (descAddr 1 ↦₆₄ᵣ* descWords 1) ∗ (descAddr 2 ↦₆₄ᵣ* descWords 2) ∗ (descAddr 3 ↦₆₄ᵣ* descWords 3) ∗ (descAddr 4 ↦₆₄ᵣ* descWords 4) ∗
    (descAddr 5 ↦₆₄ᵣ* descWords 5)

theorem descAcc_of {k : Nat} (hk : 1 ≤ k ∧ k ≤ 5) (h : DescAcc) : X86WP.RdOK (descAddr k) (8 * (descWords k).length) := by
  rw [descWords_same]; exact Desc.descAcc_of hk h

/-- A descriptor: its four head words and its rows. -/
theorem desc_split (k : Nat) : (descAddr k ↦₆₄ᵣ* descWords k) = (descAddr k ↦₆₄ᵣ* (descWords k).take 4) ∗ ((descAddr k + 32#64) ↦₆₄ᵣ* rowsW k) := by
  have hl : ((descWords k).take 4).length = 4 := by rw [List.length_take, descWords_length]; omega
  conv => lhs; rw [← List.take_append_drop 4 (descWords k)]
  rw [ConLecheX86.WordArrays.pointsToWords64RO_append, hl]
  rfl

/-- The descriptor of kind `k` out of the descriptors, as an equality. -/
theorem descImg_eq {k : Nat} (hk1 : 1 ≤ k) (hk5 : k ≤ 5) : ∃ F, DescImg = (descAddr k ↦₆₄ᵣ* descWords k) ∗ F := by
  unfold DescImg
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, rfl⟩
  · exact ⟨(descAddr 1 ↦₆₄ᵣ* descWords 1) ∗ (descAddr 3 ↦₆₄ᵣ* descWords 3) ∗ (descAddr 4 ↦₆₄ᵣ* descWords 4) ∗ (descAddr 5 ↦₆₄ᵣ* descWords 5), by ac_rfl⟩
  · exact ⟨(descAddr 1 ↦₆₄ᵣ* descWords 1) ∗ (descAddr 2 ↦₆₄ᵣ* descWords 2) ∗ (descAddr 4 ↦₆₄ᵣ* descWords 4) ∗ (descAddr 5 ↦₆₄ᵣ* descWords 5), by ac_rfl⟩
  · exact ⟨(descAddr 1 ↦₆₄ᵣ* descWords 1) ∗ (descAddr 2 ↦₆₄ᵣ* descWords 2) ∗ (descAddr 3 ↦₆₄ᵣ* descWords 3) ∗ (descAddr 5 ↦₆₄ᵣ* descWords 5), by ac_rfl⟩
  · exact ⟨(descAddr 1 ↦₆₄ᵣ* descWords 1) ∗ (descAddr 2 ↦₆₄ᵣ* descWords 2) ∗ (descAddr 3 ↦₆₄ᵣ* descWords 3) ∗ (descAddr 4 ↦₆₄ᵣ* descWords 4), by ac_rfl⟩

/-- `pi_key`'s rows out of the descriptors. -/
theorem descImg_key {k : Nat} (hk1 : 1 ≤ k) (hk5 : k ≤ 5) : ∃ F, DescImg = ((descAddr k + 32#64) ↦₆₄ᵣ* rowsW k) ∗ F := by
  obtain ⟨F, hF⟩ := descImg_eq hk1 hk5
  exact ⟨(descAddr k ↦₆₄ᵣ* (descWords k).take 4) ∗ F, by rw [hF, desc_split, SepProp.sepConj_assoc, SepProp.sepConj_left_comm]⟩

/-- The descriptor of kind `k` out of a memory that holds the descriptors. -/
theorem desc_in {P F : SepProp} {k : Nat} (hk1 : 1 ≤ k) (hk5 : k ≤ 5) (h : P ⊢ DescImg ∗ F) : ∃ G, P ⊢ (descAddr k ↦₆₄ᵣ* descWords k) ∗ G := by
  obtain ⟨G, hG⟩ := descImg_eq hk1 hk5
  rw [hG, SepProp.sepConj_assoc] at h
  exact ⟨G ∗ F, h⟩

/-- The rows of kind `k`'s descriptor out of a memory that holds the descriptors. -/
theorem rows_in {P F : SepProp} {k : Nat} (hk1 : 1 ≤ k) (hk5 : k ≤ 5) (h : P ⊢ DescImg ∗ F) : ∃ G, P ⊢ ((descAddr k + 32#64) ↦₆₄ᵣ* rowsW k) ∗ G := by
  obtain ⟨G, hG⟩ := descImg_key hk1 hk5
  rw [hG, SepProp.sepConj_assoc] at h
  exact ⟨G ∗ F, h⟩

end ConLecheX86.Prove.F1.PlacedObj
