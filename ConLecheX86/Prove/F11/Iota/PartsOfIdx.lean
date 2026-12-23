import ConLecheX86.Prove.F11.Iota.PartsOfCuts
import ConLecheX86.Prove.F11.Iota.PartsOfNone
import ConLecheX86.Prove.F11.Iota.PartsOfIdxExit198

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Iota.PartsOf

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota
open ConLecheX86.Prove.F11.G0 (cells32)

/-! ## List facts of the in-place write -/

/-- The cell of a list at the length of a prefix. -/
theorem getD_mid : ∀ (A : List (BitVec 32)) (w : BitVec 32) (B : List (BitVec 32)),
    (A ++ w :: B).getD A.length 0#32 = w
  | [], w, B => rfl
  | x :: A, w, B => by
    simp only [List.cons_append, List.length_cons, List.getD_cons_succ]
    exact getD_mid A w B

/-- Writing that cell: the prefix grows by one, the rest is the tail. -/
theorem cells_set : ∀ (A : List (BitVec 32)) (v w : BitVec 32) (B : List (BitVec 32)),
    (A ++ w :: B).set A.length v = (A ++ [v]) ++ B
  | [], v, w, B => rfl
  | x :: A, v, w, B => by
    have ih := cells_set A v w B
    simp only [List.cons_append, List.length_cons, List.set_cons_succ, ih]

/-- `IbList` is `X86WP.Heap.pointsToWords32`: its append law in the form `RoomIdx` uses. -/
theorem ib_append (L : BitVec 64) (xs ys : List (BitVec 32)) :
    IbList L (xs ++ ys) = (IbList L xs ∗ IbList (L + BitVec.ofNat 64 (4 * xs.length)) ys) :=
  X86WP.Heap.WordList.words32_append L xs ys

theorem cells32_append (xs ys : List Handle) : cells32 (xs ++ ys) = cells32 xs ++ cells32 ys := by
  simp [cells32]

theorem cells32_length (xs : List Handle) : (cells32 xs).length = xs.length := by
  simp [cells32]

/-- A frame on the left is absorbed into `anyHeap`. -/
theorem po_any {A Rr : SepProp} {m : DataMem} (hm : m ⊨ A ∗ Rr) : m ⊨ anyHeap ∗ Rr :=
  SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

theorem knot_front (F K Rm TL : SepProp) : (F ∗ (K ∗ (Rm ∗ TL))) = (K ∗ (F ∗ (Rm ∗ TL))) := by
  ac_rfl

/-- A 32-bit load of cell `j` of a u32 list inside the memory assertion of a WP goal. -/
theorem wpS_rd32 [XHost] {pr : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M Fw : SepProp} {a addr : BitVec 64} {vs : List (BitVec 32)} (j : Nat)
    (hM : M ⊢ IbList a vs ∗ Fw) (hj : j < vs.length) (haddr : addr = a + BitVec.ofNat 64 (4 * j))
    (h : MemRd (Satisfies M) addr .W32 (vs.getD j 0#32) → wpS pr Q E s (Satisfies M)) :
    wpS pr Q E s (Satisfies M) := by
  refine h ?_
  subst haddr
  replace hM : M ⊢ (a ↦₃₂* vs) ∗ Fw := hM
  rw [WordList.words32_cell a vs j hj, sepConj_assoc] at hM
  exact MemRd.of_pts32 hM

/-- A 32-bit store into cell `j` of a u32 list inside the memory assertion of a WP goal. -/
theorem wpS_wr32 [XHost] {pr : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M Fw : SepProp} {a addr : BitVec 64} {vs : List (BitVec 32)} (j : Nat)
    (v : BitVec 32)
    (hM : M ⊢ IbList a vs ∗ Fw) (hj : j < vs.length) (haddr : addr = a + BitVec.ofNat 64 (4 * j))
    (h : MemWr (Satisfies M) addr .W32 v (Satisfies (IbList a (vs.set j v) ∗ Fw)) →
      wpS pr Q E s (Satisfies M)) :
    wpS pr Q E s (Satisfies M) := by
  refine h ?_
  subst haddr
  replace hM : M ⊢ (a ↦₃₂* vs) ∗ Fw := hM
  rw [WordList.words32_cell a vs j hj, sepConj_assoc] at hM
  refine MemWr.weaken (MemWr.of_pts32 (v := v) hM) ?_
  intro m hm
  rw [← sepConj_assoc, WordList.words32_cell_set a vs j hj v] at hm
  exact hm

variable [XHost] (T : TierI)

/-! ## The region of the index loop's head -/

end ConLecheX86.Prove.F11.Iota.PartsOf
