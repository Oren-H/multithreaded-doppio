import ConLecheX86.Prove.F11.DreadSlotsCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open ConLecheX86.Prove.F11.G4T.MinorSlot (u32s ihWords SlotFits)

namespace ConLecheX86.Prove.F11.Dread.SlotsProof

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dread ConLecheX86.Prove.F11.Dread.SlotsModel
open ConLecheX86.Prove.F11.Code.IbClassReadSlots (code)

set_option linter.unusedVariables false

theorem pr_lt32 {a b : Nat} (h : a + 3 ≤ b) (hb : b < 2 ^ 32) : a < 2 ^ 32 := by omega

theorem pr_lt3 {a b : Nat} (h : a + 3 ≤ b) : a < b := by omega

/-! ## The room around the SLOT of slot `j` -/

/-- The room at slot `j` without slot `j`'s free SLOT bytes and without the motive positions' cells (these two are
handed to `ib_class_read_minor`). -/
def RoomH (A M : BitVec 64) (n j : Nat) (sls : List ClassSlot) (Ps : List (BitVec 64)) (top : BitVec 64) :
    SepProp :=
  slotArr A sls Ps ∗ memRegion (A + BitVec.ofNat 64 (24 * (j + 1))) (24 * n - 24 * (j + 1)) ∗
    memRegion (M + BitVec.ofNat 64 (4 * (motPosOf sls).length)) (round8 (4 * n) - 4 * (motPosOf sls).length) ∗
    chunksTo sls Ps (M + BitVec.ofNat 64 (round8 (4 * n))) top

/-- **The SLOT of slot `j` and the motive positions split off the room.** -/
theorem roomS_hole {A M : BitVec 64} {n j : Nat} {sls : List ClassSlot} {Ps : List (BitVec 64)} {top : BitVec 64}
    (hj : j < n) (hA : A.toNat + 24 * n < 2 ^ 64) :
    RoomS A M n j sls Ps top =
      memRegion (A + BitVec.ofNat 64 (24 * j)) 24 ∗ IbList M (mpWords sls) ∗ RoomH A M n j sls Ps top := by
  unfold RoomS RoomH
  have e1 : 24 * n - 24 * j = 24 + (24 * n - 24 * (j + 1)) := by omega
  have e2 : A + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 24 = A + BitVec.ofNat 64 (24 * (j + 1)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [e1, memRegion_split _ 24 _ (by omega), e2]
  ac_rfl

/-- **A `none` of the minor reader**: the room's bytes from `A` to the new top are any. -/
theorem roomH_none {A M : BitVec 64} {n j : Nat} {sls : List ClassSlot} {Ps : List (BitVec 64)}
    {top rt' : BitVec 64} (hPs : Ps.length = sls.length) (hj : sls.length = j) (hjn : j < n)
    (hM : M.toNat = A.toNat + 24 * n) (htop : M.toNat + round8 (4 * n) ≤ top.toNat) (hrt : top.toNat ≤ rt'.toNat) :
    (memRegion (A + BitVec.ofNat 64 (24 * j)) 24 ∗ IbList M (mpWords sls) ∗ RoomH A M n j sls Ps top) ∗
      memRegion top (rt'.toNat - top.toNat) ⊢ memRegion A (rt'.toNat - A.toNat) := by
  have hMl := M.isLt
  have hrl := rt'.isLt
  rw [← roomS_hole hjn (by omega)]
  refine entails_trans (sepConj_mono_left (roomS_region hPs hj (Nat.le_of_lt hjn) hM htop)) ?_
  have := region_join' (a := A) (b := top) (i := top.toNat - A.toNat) (j := rt'.toNat - top.toNat) (by omega)
    (by omega)
  rwa [show top.toNat - A.toNat + (rt'.toNat - top.toNat) = rt'.toNat - A.toNat by omega] at this

/-- **A minor slot made**: the room at slot `j + 1`. -/
theorem roomH_minor {A M : BitVec 64} {n j : Nat} {sls : List ClassSlot} {Ps : List (BitVec 64)}
    {top rt' P : BitVec 64} {c : Nat} {cn : Handle} {ihs : List (Nat × Nat)}
    (hPs : Ps.length = sls.length) (hj : sls.length = j) :
    slotCells (A + BitVec.ofNat 64 (24 * j)) (.minor c cn ihs) P ∗ IbList M (mpWords sls) ∗
      RoomH A M n j sls Ps top ∗ chunk (.minor c cn ihs) top rt' P ⊢
      RoomS A M n (j + 1) (sls ++ [.minor c cn ihs]) (Ps ++ [P]) rt' := by
  unfold RoomS RoomH
  rw [slotArr_snoc _ _ _ _ _ hPs, hj]
  simp only [mpWords, motPosOf_snoc_minor]
  refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (chunksTo_snoc sls Ps _ top rt' _ P hPs)))))
  exact Entails.of_eq

variable (T : TierI) [XHost]

end ConLecheX86.Prove.F11.Dread.SlotsProof
