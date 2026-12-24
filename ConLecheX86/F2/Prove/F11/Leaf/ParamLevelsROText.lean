import ConLecheX86.F2.Prove.F11.Leaf.ParamLevelsRO
import ConLecheX86.F2.Prove.F11.Leaf.ParamLevelsCodeText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F11
open ConLecheX86.Prove.F7 hiding KAcc KArgs KAt KCells KGeom KImg KRep KView rmC
open ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Leaf
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_cons words32RO_splitB)
open ConLecheX86.F2.Prove.F11.Leaf.ParamLevels (go_nil go_cons paramLevels_eq restRun restRun_start restRun_step
  paramLevels_ok restRun_nil ibList_region end_any wpS_ent bufOf bufOf_ge bufOf_mod)
open ConLecheX86.F2.Prove.F11.Leaf.ParamLevelsRK (paramLevelsRK)
open ConLecheX86.Prove.F11.Leaf.ParamLevelsRK (wpS_lpsRO lpsRO_eq)
open ConLecheX86.Prove.F11.Leaf.CloseTeleRK (getD_of_map)

namespace ConLecheX86.F2.Prove.F11.Leaf.ParamLevelsRO

open ConLecheX86.F2.Prove.F11.Leaf.ParamLevelsCode (code)
variable [XHost] (T : TierI)

/-- **`ib_param_levels` meets `paramLevelsRK T nd`**, at every placement `k` of the
pinned text, for every tier `T` and every stack need `nd ≥ 24` (the three pushes), when the code at `st_mk_lparam`
and `st_mk_llist` meets its contract at a need `c` with `c + 64 ≤ cStackSlack` (they run below the buffer, which the
code tests against the limit word). The statement of `Stated.ib_param_levels_meets`. -/
theorem ib_param_levels_meetsRK {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_param_levels k)
    (c nd : Nat) (hnd : 24 ≤ nd) (hc : c + 64 ≤ cStackSlack)
    (hlp : (mkLParamK T c).Meets 0 (Kraken.Labels.label! "st_mk_lparam"))
    (hll : (mkLListK T c).Meets 0 (Kraken.Labels.label! "st_mk_llist")) :
    (paramLevelsRK T nd).Meets 0 (Kraken.Labels.label! "ib_param_levels") := by
  have hk' : XInfixAt code k := ConLecheX86.F2.Prove.F11.Leaf.ParamLevelsCode.code_eq_text ▸ hk
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  simp only [paramLevelsRK, rmC, KnotWords, LimitCell, FuelCell, TowerCell, BitVec.sub_zero, memRegion_zero,
    emp_sepConj] at hmem
  exact (cuts T nd x R ra t).runs_label
    (fun
      | .entry => r_entry T nd hk' hnd x R ra t
      | .loop σm xm φm us vs =>
        r_loop T nd hk' c c (by omega) (by omega) hlp hll x R ra t σm xm φm us vs)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

theorem ib_param_levels_meetsIC {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_param_levels k)
    (c nd : Nat) (hnd : 24 ≤ nd) (hc : c + 64 ≤ cStackSlack)
    (hlp : (mkLParamK T c).Meets 0 (Kraken.Labels.label! "st_mk_lparam"))
    (hll : (mkLListK T c).Meets 0 (Kraken.Labels.label! "st_mk_llist")) :
    (ConLecheX86.F2.Prove.F11.G4.paramLevelsIC T nd).Meets 0 (Kraken.Labels.label! "ib_param_levels") :=
  ConLecheX86.F2.Prove.F11.Leaf.ParamLevelsRK.paramLevelsIC_of_RK T (ib_param_levels_meetsRK T hk c nd hnd hc hlp hll)

end ConLecheX86.F2.Prove.F11.Leaf.ParamLevelsRO
