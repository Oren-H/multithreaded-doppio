import ConLecheX86.Compose.OuterCap
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.F2.Prove.F1.Gap.FarMem
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Compose.OuterCap (smallBit)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.F1.Gap (farPlace farWords FarMemAcc)

namespace ConLecheX86.F2.Compose.Bridge.FarPlace

/-- **The bit names the map's area.** -/
theorem far_place {M : LMap} {L : Nat} (hM : M.Is L) (W : BitVec 64) :
    farPlace W (smallBit L) = W + BitVec.ofNat 64 M.far ∧ 8 * farWords (smallBit L) = 16 * 2 ^ M.farMaxLog := by
  rcases hM with ⟨rfl, h⟩ | ⟨rfl, -, h⟩
  · have h' : ConLecheX86.Model.Layout.W_END ≤ L := h
    rw [show smallBit L = 0#64 by simp [smallBit, h']]
    exact ⟨rfl, by decide⟩
  · have h' : L < ConLecheX86.Model.Layout.W_END := h
    rw [show smallBit L = 1#64 by simp [smallBit, Nat.not_le.mpr h']]
    refine ⟨rfl, ?_⟩
    show _ = 16 * 2 ^ ConLecheX86.Hand.Prove.F0.FarLayout.C_FAR_LOG_SM
    decide

/-- The list's words and its area lie in the work region. -/
theorem farMemAcc_of [XHost] {M : LMap} {L : Nat} (hM : M.Is L) {W : BitVec 64} (h : WrOK W M.endB) : FarMemAcc W (smallBit L) := by
  obtain ⟨e1, e2⟩ := far_place hM W
  have hin := hM.far_lt_endB
  have hs := hM.small_le_endB
  have c : ConLecheX86.F2.Model.Layout.W_SMALL_MIN = 14159970304 := rfl
  refine ⟨ConLecheX86.Prove.F9.ClCheck.wr_at h 0 4096 (by omega) (BitVec.add_zero W).symm, ?_, ConLecheX86.Prove.F9.ClCheck.wr_at h 3133440 2048 (by omega) rfl,
    ConLecheX86.Prove.F9.ClCheck.wr_at h 57741376 (4 * 2 ^ 17) (by omega) rfl⟩
  rw [e1, e2]
  exact ConLecheX86.Prove.F9.ClCheck.wr_at h M.far _ (by omega) rfl

end ConLecheX86.F2.Compose.Bridge.FarPlace
