import ConLecheX86.Compose.Bridge.FrPreSplit12J
import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.F2.Compose.FrPost.FrameJ5
import ConLecheX86.F2.Prove.F9.ClPartsELM

open X86WP
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Model.Layout
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof padOf wr_from)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK mapOf mapOf_is)
open ConLecheX86.F2.Compose.FrPost.FrameJ5 (capGJ)

namespace ConLecheX86.F2.Compose.FrPost.InstAccJ5

/-- **The INST carve area fits the work region of either map**: `M.inst + 16 * 2 ^ M.sideMaxLog ≤
M.endB`. -/
theorem inst_fit (M : LMap) (L' : Nat) (hM : M.Is L') : M.inst + 16 * 2 ^ M.sideMaxLog ≤ M.endB := by
  rcases hM with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
  · decide
  · have h : W_INST_SM + 16 * 2 ^ C_SIDE_MAXLOG_SM ≤ W_ARENA_SM := by decide
    exact Nat.le_trans h (Nat.le_add_right _ _)

variable [XHost]

/-- **The INST area's write grant at the entry's cap ghost**, from the work region's. -/
theorem instAcc_capGJ (a : CallArgs) (hok : ElOK a) (hw : WrOK a.work a.wlen) :
    ConLecheX86.Compose.OuterCap.InstAcc (capGJ (mapOf a) (Wof a) a.b.size (Lof a)) := by
  have hM := mapOf_is hok
  have hle : (mapOf a).endB ≤ Lof a := hM.ok.endB_le
  have hfit := inst_fit (mapOf a) (Lof a) hM
  have hok' : W_SMALL_MIN ≤ a.wlen - (padOf a.work).toNat := hok
  have h0 : 0 < W_SMALL_MIN := by decide
  have hwF : WrOK (Wof a) (Lof a) := wr_from a.work hw (by omega)
  have hk : 2 ^ ConLecheX86.Prove.F0.LayoutM.lgSideM (mapOf a).toLMap a.b.size ≤ 2 ^ (mapOf a).sideMaxLog :=
    Nat.pow_le_pow_right (by decide)
      (ConLecheX86.Compose.Bridge.FrPreSplit12J.lgSideM_le (mapOf a).toLMap a.b.size)
  show WrOK (Wof a + BitVec.ofNat 64 (mapOf a).inst)
    (8 * (2 * 2 ^ ConLecheX86.Prove.F0.LayoutM.lgSideM (mapOf a).toLMap a.b.size))
  exact hwF.sub (mapOf a).inst _ (by omega)

/-- **The kept memo tables' write grant at their entry image**, from the work region's: both tables lie in the
INST carve area's first `2 * 2 ^ lgInstM` words. -/
theorem tblAcc_entry (a : CallArgs) (hok : ElOK a) (hw : WrOK a.work a.wlen) :
    ConLecheX86.F2.Prove.Kept.MemoTable.TblAcc
      (ConLecheX86.Hand.KeptTblEntry.tblEntry (mapOf a) (Wof a) a.b.size) := by
  have hM := mapOf_is hok
  have hle : (mapOf a).endB ≤ Lof a := hM.ok.endB_le
  have hfit := inst_fit (mapOf a) (Lof a) hM
  have hok' : W_SMALL_MIN ≤ a.wlen - (padOf a.work).toNat := hok
  have h0 : 0 < W_SMALL_MIN := by decide
  have hwF : WrOK (Wof a) (Lof a) := wr_from a.work hw (by omega)
  have hk : 2 ^ ConLecheX86.Hand.Prove.F0.MemoLayout.lgInstM (mapOf a) a.b.size ≤ 2 ^ (mapOf a).sideMaxLog :=
    Nat.pow_le_pow_right (by decide)
      (Nat.le_trans (ConLecheX86.Hand.Prove.F0.MemoLayout.lgInstM_le_side (mapOf a) a.b.size)
        (ConLecheX86.Compose.Bridge.FrPreSplit12J.lgSideM_le (mapOf a).toLMap a.b.size))
  refine ⟨?_, ?_⟩
  · show WrOK (Wof a + BitVec.ofNat 64 (mapOf a).inst)
      (8 * (List.replicate (2 ^ ConLecheX86.Hand.Prove.F0.MemoLayout.lgInstM (mapOf a) a.b.size) 0#64).length)
    rw [List.length_replicate]
    exact hwF.sub (mapOf a).inst _ (by omega)
  · show WrOK (Wof a + BitVec.ofNat 64 (mapOf a).inst +
        BitVec.ofNat 64 (2 ^ ConLecheX86.Hand.Prove.F0.MemoLayout.lgInstM (mapOf a) a.b.size * 8))
      (8 * (List.replicate (2 ^ ConLecheX86.Hand.Prove.F0.MemoLayout.lgInstM (mapOf a) a.b.size) 0#64).length)
    rw [List.length_replicate, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hwF.sub _ _ (by omega)

end ConLecheX86.F2.Compose.FrPost.InstAccJ5
