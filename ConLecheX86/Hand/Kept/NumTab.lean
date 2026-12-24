import ConLecheX86.F2.Store.Tables2

open Kraken.X64

open X86WP X86WP.Heap SepProp

namespace ConLecheX86.F2.Prove.Walk.Wn

/-- The places of the table, and its words. -/
def wnSlots : Nat := 131072
def wnWords : Nat := 2 * wnSlots

/-- The table's place behind the state's base. -/
def oWn : BitVec 64 := 278921216#64

/-- A place's key. -/
def nKey (wn : List (BitVec 64)) (j : Nat) : BitVec 64 := wn.getD (2 * j) 0#64

/-- No slot carries a number above `N`. -/
def NFresh (N : Nat) (wn : List (BitVec 64)) : Prop := ∀ j, j < wnSlots → (nKey wn j).toNat / 2 ^ 48 ≤ N

theorem NFresh.mono {N M : Nat} {wn : List (BitVec 64)} (h : NFresh N wn) (hN : N ≤ M) : NFresh M wn := fun j hj => Nat.le_trans (h j hj) hN

/-- An empty table carries no number. -/
theorem NFresh.zero (N n : Nat) : NFresh N (List.replicate n 0#64) := by
  intro j _
  have h : nKey (List.replicate n 0#64) j = 0#64 := by
    unfold nKey
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  rw [h]
  exact Nat.zero_le _

/-- What the counter's state is: the number, the walk that the older table's generation was taken for, the table. -/
structure NumSt where
  num : Nat
  old : Nat
  wn : List (BitVec 64)

/-- Between two walks, and in one. -/
structure NumOK (c : NumSt) : Prop where
  num : c.num < 2 ^ 16
  old : c.old ≤ c.num
  len : c.wn.length = wnWords
  fresh : NFresh c.num c.wn

/-- **An empty table** under any number: the entry's (number 0), and `inst_rev_n_clear`'s (number 1). -/
theorem NumOK.zero {N : Nat} (hN : N < 2 ^ 16) : NumOK ⟨N, 0, List.replicate wnWords 0#64⟩ :=
  ⟨hN, Nat.zero_le _, List.length_replicate, NFresh.zero _ _⟩

/-- A counter's state with its fact. -/
abbrev NumK := { c : NumSt // NumOK c }

/-- The state at the program's entry: the number 0, the table zero. -/
def numEntry : NumK := ⟨⟨0, 0, List.replicate wnWords 0#64⟩, NumOK.zero (by decide)⟩

/-- The word that holds the number `N`: `N << 16`. It is not unfolded by itself. -/
@[irreducible] def numW (N : Nat) : BitVec 32 := BitVec.ofNat 32 (N * 65536)

theorem numW_toNat {N : Nat} (h : N < 2 ^ 16) : (numW N).toNat = N * 65536 := by
  unfold numW; rw [BitVec.toNat_ofNat]; omega

theorem numW_inj {a b : Nat} (ha : a < 2 ^ 16) (hb : b < 2 ^ 16) (h : numW a = numW b) : a = b := by
  have := congrArg BitVec.toNat h
  rw [numW_toNat ha, numW_toNat hb] at this; omega

theorem numW_zero : numW 0 = 0#32 := by unfold numW; rfl
theorem numW_one : numW 1 = 65536#32 := by unfold numW; rfl

/-- The cells: the number and the older one as `N << 16`, the step of a depth in `r13`, the table. -/
def NumCells (S : BitVec 64) (c : NumSt) : SepProp :=
  ((S + 3640#64) ↦₃₂ numW c.num) ∗ ((S + 3644#64) ↦₃₂ numW c.old) ∗
    ((S + 3648#64) ↦₆₄ 4294967296#64) ∗ ((S + oWn) ↦₆₄* c.wn)

theorem numCells_noro (S : BitVec 64) (c : NumSt) : (NumCells S c).NoRO :=
  NoRO.sepConj (NoRO.pointsTo32 _ _) (NoRO.sepConj (NoRO.pointsTo32 _ _) (NoRO.sepConj (NoRO.pointsTo64 _ _) (NoRO.pointsToWords64 _ _)))

/-- Where the table lies: 8-aligned, its bytes do not wrap. -/
def NumGeom (S : BitVec 64) : Prop := (S + oWn).toNat % 8 = 0 ∧ (S + oWn).toNat + 8 * wnWords ≤ 2 ^ 64

/-- The table's access facts at the state block `S`. -/
def NumAcc [XHost] (S : BitVec 64) : Prop := WrOK (S + oWn) (8 * wnWords) ∧ NumGeom S

/-- A state block that is 8-aligned and has the table's room behind it gives the table its place. -/
theorem NumGeom.of_room {S : BitVec 64} (h8 : S.toNat % 8 = 0) (hr : S.toNat + 281018368 ≤ 2 ^ 64) : NumGeom S := by
  unfold NumGeom oWn wnWords wnSlots
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

end ConLecheX86.F2.Prove.Walk.Wn
