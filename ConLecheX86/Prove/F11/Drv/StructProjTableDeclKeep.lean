import ConLecheX86.Prove.F11.DgenDeclKeepA
import ConLecheX86.Prove.F11.Drv.ClassRecsRulesDeclKeep
import ConLecheX86.M4b.StructInstall
import ConLecheX86.Prove.F11.Drv.BlockDeclKeepShared

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.DeclKeepA

namespace ConLecheX86.Prove.F11.Drv.StructProjTableDeclKeep

open ConLecheX86.Prove.F11.Drv.ClassRecsRulesDeclKeep (dk_allM dk_hasFvarFast dk_looseBVarsBoundedFast)

variable (T : TierI)

/-- **`EnvV.findTable?` keeps the words**: a `getStore` and a table lookup. -/
theorem dk_findTable (fe : EnvV) (n : Handle) : DK (@EnvV.findTable? RState T.I fe n) := by
  unfold EnvV.findTable?; dkA

theorem dk_checkStructProjTable_of
    (hALPD : ∀ (ps : List Handle) (e : Handle), DK (@allLevelParamsDefined RState T.I ps e))
    (hCRF : ∀ (fe : EnvV) (e : Handle), DK (@constsResolveFFast RState T.I fe e)) :
    ∀ (fe : EnvV) (t : ProjTableH), DK (@checkStructProjTable RState T.I t fe) := by
  letI : IndCtx RState := T.I
  intro fe t
  unfold checkStructProjTable
  dkA
  all_goals first
    | exact dk_allM (fun b => by dkA) _
    | exact dk_findTable T _ _
    | dkA

theorem dk_checkStructProjTable :
    ∀ (fe : EnvV) (t : ProjTableH), DK (@checkStructProjTable RState T.I t fe) :=
  dk_checkStructProjTable_of T (ConLecheX86.Prove.F11.Drv.DeclKeepShared.dk_allLevelParamsDefined T)
    (ConLecheX86.Prove.F11.Drv.DeclKeepShared.dk_constsResolveFFast T)

end ConLecheX86.Prove.F11.Drv.StructProjTableDeclKeep
