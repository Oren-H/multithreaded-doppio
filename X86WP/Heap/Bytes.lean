module

public import X86WP.Heap.Laws

@[expose] public section

namespace X86WP.Heap

open SepProp

namespace Heap

/-- The heap of the bytes `bs` at `a, a+1, ...` (wrapping), each in a cell of kind `k`. -/
def bytesK (k : BitVec 8 → HeapCell) (a : BitVec 64) (bs : List (BitVec 8)) : Heap :=
  { phys := fun x => if h : (x - a).toNat < bs.length then some (k bs[(x - a).toNat]) else none }

/-- Singleton heap of kind `k`. -/
def singletonK (k : BitVec 8 → HeapCell) (a : BitVec 64) (b : BitVec 8) : Heap :=
  { phys := fun x => if x = a then some (k b) else none }

@[simp] theorem bytesK_mapped (k : BitVec 8 → HeapCell) (a x : BitVec 64) (bs : List (BitVec 8)) :
    (bytesK k a bs).mapped x = false := rfl

@[simp] theorem bytesK_nil (k : BitVec 8 → HeapCell) (a : BitVec 64) : bytesK k a [] = Heap.empty := by
  ext x <;> simp [bytesK, Heap.empty]

theorem sub_succ_toNat {a x : BitVec 64} (hx : x ≠ a) :
    (x - a).toNat = (x - (a + 1#64)).toNat + 1 := by
  bv_omega

theorem sub_succ_self_toNat (a : BitVec 64) : (a - (a + 1#64)).toNat = 2 ^ 64 - 1 := by
  bv_omega

/-- The heap of `b :: bs` at `a` is the singleton at `a` beside the heap of `bs` at `a + 1`. -/
theorem bytesK_cons (k : BitVec 8 → HeapCell) (a : BitVec 64) (b : BitVec 8) (bs : List (BitVec 8))
    (hlen : bs.length < 2 ^ 64) :
    bytesK k a (b :: bs) = (singletonK k a b).union (bytesK k (a + 1#64) bs) := by
  ext x
  · simp only [bytesK, singletonK, union_phys]
    by_cases hx : x = a
    · subst hx; simp
    · rw [if_neg hx, sub_succ_toNat hx]; simp
  · simp [singletonK]

theorem singletonK_disjoint_bytesK (k : BitVec 8 → HeapCell) (a : BitVec 64) (b : BitVec 8)
    (bs : List (BitVec 8)) (hlen : bs.length < 2 ^ 64) :
    (singletonK k a b).Disjoint (bytesK k (a + 1#64) bs) := by
  refine ⟨fun x => ?_, fun x => Or.inr rfl⟩
  by_cases hx : x = a
  · subst hx
    right; left
    simp only [bytesK, sub_succ_self_toNat]
    rw [dif_neg (by omega)]
  · left; simp [singletonK, hx]

end Heap

/-! ## Byte lists of a kind -/

/-- A byte list of cells of kind `k` (ARM's `↦ₛ` for `k = .rw`, `↦ᵣ` for `k = .ro`). -/
def pointsToBytesK (k : BitVec 8 → HeapCell) (a : BitVec 64) : List (BitVec 8) → SepProp
  | []      => emp
  | b :: bs => ⟨fun h => h = Heap.singletonK k a b⟩ ∗ pointsToBytesK k (a + 1#64) bs

theorem pointsToBytes_eq (a : BitVec 64) (bs : List (BitVec 8)) :
    (a ↦ₛ bs) = pointsToBytesK .rw a bs := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih => simp only [pointsToBytes, pointsToBytesK, ih]; rfl

theorem pointsToBytesRO_eq (a : BitVec 64) (bs : List (BitVec 8)) :
    (a ↦ᵣ bs) = pointsToBytesK .ro a bs := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih => simp only [pointsToBytesRO, pointsToBytesK, ih]; rfl

/-- A byte list of at most `2^64` bytes holds of exactly its explicit heap. -/
theorem pointsToBytesK_holds (k : BitVec 8 → HeapCell) (a : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64) (h : Heap) :
    (pointsToBytesK k a bs).holds h ↔ h = Heap.bytesK k a bs := by
  induction bs generalizing a h with
  | nil => simp [pointsToBytesK, emp]
  | cons b bs ih =>
    have hl : bs.length < 2 ^ 64 := by simp at hlen; omega
    rw [Heap.bytesK_cons k a b bs hl]
    simp only [pointsToBytesK, sepConj]
    constructor
    · rintro ⟨h₁, h₂, _, rfl, rfl, h2⟩
      rw [(ih (a + 1#64) (by omega) h₂).mp h2]
    · rintro rfl
      exact ⟨_, _, Heap.singletonK_disjoint_bytesK k a b bs hl, rfl, rfl,
        (ih (a + 1#64) (by omega) _).mpr rfl⟩

/-- A read-write byte list holds of no heap if it has more than `2^64` bytes. -/
theorem pointsToBytes_length {a : BitVec 64} {bs : List (BitVec 8)} {h : Heap}
    (hh : (a ↦ₛ bs).holds h) : bs.length ≤ 2 ^ 64 := by
  induction bs generalizing a h with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨h₁, h₂, hd, rfl, rfl, h2⟩ := hh
    have hl := ih h2
    rw [pointsToBytes_eq, pointsToBytesK_holds _ _ _ hl] at h2
    subst h2
    have := (hd.1 a)
    simp only [Heap.singleton, if_pos rfl] at this
    have h3 := Heap.CellDisjoint.rw_left.mp this
    simp only [Heap.bytesK, Heap.sub_succ_self_toNat] at h3
    simp only [List.length_cons]
    by_cases hc : 2 ^ 64 - 1 < bs.length
    · rw [dif_pos hc] at h3; cases h3
    · omega

theorem pointsToBytes_holds {a : BitVec 64} {bs : List (BitVec 8)} {h : Heap} :
    (a ↦ₛ bs).holds h ↔ bs.length ≤ 2 ^ 64 ∧ h = Heap.bytesK .rw a bs := by
  constructor
  · intro hh
    have hl := pointsToBytes_length hh
    rw [pointsToBytes_eq, pointsToBytesK_holds _ _ _ hl] at hh
    exact ⟨hl, hh⟩
  · rintro ⟨hl, rfl⟩
    rw [pointsToBytes_eq, pointsToBytesK_holds _ _ _ hl]

theorem pointsToBytesRO_holds {a : BitVec 64} {bs : List (BitVec 8)} (hl : bs.length ≤ 2 ^ 64)
    {h : Heap} : (a ↦ᵣ bs).holds h ↔ h = Heap.bytesK .ro a bs := by
  rw [pointsToBytesRO_eq, pointsToBytesK_holds _ _ _ hl]

/-! ## Words as byte lists -/

theorem pointsTo8_eq (a : BitVec 64) (v : BitVec 8) : (a ↦₈ v) = (a ↦ₛ [v]) := by
  simp [pointsToBytes]

theorem pointsTo16_eq (a : BitVec 64) (v : BitVec 16) :
    (a ↦₁₆ v) = (a ↦ₛ [v.extractLsb' 0 8, v.extractLsb' 8 8]) := by
  simp [pointsToBytes, pointsTo16, BitVec.add_assoc]

theorem pointsTo32_eq (a : BitVec 64) (v : BitVec 32) :
    (a ↦₃₂ v) = (a ↦ₛ [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8]) := by
  simp [pointsToBytes, pointsTo32, BitVec.add_assoc]

theorem pointsTo64_eq (a : BitVec 64) (v : BitVec 64) :
    (a ↦₆₄ v) = (a ↦ₛ [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8,
      v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8, v.extractLsb' 56 8]) := by
  simp [pointsToBytes, pointsTo64, BitVec.add_assoc]

theorem pointsTo8RO_eq (a : BitVec 64) (v : BitVec 8) : (a ↦₈ᵣ v) = (a ↦ᵣ [v]) := by
  simp [pointsToBytesRO]

theorem pointsTo16RO_eq (a : BitVec 64) (v : BitVec 16) :
    (a ↦₁₆ᵣ v) = (a ↦ᵣ [v.extractLsb' 0 8, v.extractLsb' 8 8]) := by
  simp [pointsToBytesRO, pointsTo16RO, BitVec.add_assoc]

theorem pointsTo32RO_eq (a : BitVec 64) (v : BitVec 32) :
    (a ↦₃₂ᵣ v) = (a ↦ᵣ [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8]) := by
  simp [pointsToBytesRO, pointsTo32RO, BitVec.add_assoc]

theorem pointsTo64RO_eq (a : BitVec 64) (v : BitVec 64) :
    (a ↦₆₄ᵣ v) = (a ↦ᵣ [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8,
      v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8, v.extractLsb' 56 8]) := by
  simp [pointsToBytesRO, pointsTo64RO, BitVec.add_assoc]

end X86WP.Heap
