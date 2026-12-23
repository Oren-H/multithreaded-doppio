import ConLecheX86.Prove.F9.ClEnvGeomM
import ConLecheX86.F2.Prove.F9.ClPartsELM
import ConLecheX86.F2.Model.Layout
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.LayoutFactsM

open Kraken.X64

open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.F2.Model.Layout (W_END W_OVL W_OVLREC C_OVLREC W_SMALL_MIN)
open ConLecheX86.Prove.Env (EnvImg COVL)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK padOf)
open ConLecheX86.F2.Prove.F0.LayoutMap
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (mapOf mapOf_is)
open ConLecheX86.Prove.F9.ClEnvGeomM (area_geom area_geom_le)

namespace ConLecheX86.F2.Prove.F9.ClEnvGeomM

/-- **The layout's region does not wrap**: `W' + endB ≤ 2^64` at a call whose capped `entry_layout` returned. -/
theorem wEnd_of_call {a : CallArgs} (hb : BootOK a) (he : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a)
    (hs : SliceOk a.work a.wlen) : (Wof a).toNat + (mapOf a).endB ≤ 2 ^ 64 := by
  have hM := mapOf_is he
  have hle := hM.ok.endB_le
  unfold ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK Lof at he
  unfold Lof at hle
  unfold BootOK at hb
  unfold SliceOk at hs
  have hW : (Wof a).toNat = a.work.toNat + (padOf a.work).toNat := by
    show (a.work + padOf a.work).toNat = _
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by unfold W_SMALL_MIN at he; omega)]
  rw [hW]; omega

end ConLecheX86.F2.Prove.F9.ClEnvGeomM
