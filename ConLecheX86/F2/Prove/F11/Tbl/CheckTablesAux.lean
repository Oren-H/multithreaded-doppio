import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tbl.CtModel
import ConLecheX86.Prove.Env.Halves
import ConLecheX86.Prove.F11.Tbl.CheckTablesAux
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.F2.Prove.F11.Tbl.CheckTablesAux
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Tbl
open_if_ns ConLecheX86.Prove.F11.Tbl.CheckTablesAux

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Tbl

/-! ## The model's runs -/

theorem bodyCheck_run {I : IndCtx RState} {fe : EnvV} {t : ProjTableH} {b : Handle} {σ σ2 σ3 σ4 : RState}
    {f v2 v3 v4 : Bool}
    (h1 : (@hasFvarFast RState I coreWalkFuel b) σ = .ok (f, σ))
    (h2 : @allLevelParamsDefined RState I t.levelParams b σ = .ok (v2, σ2))
    (h3 : @constsResolveFFastF2 RState I fe b σ2 = .ok (v3, σ3))
    (h4 : @looseBVarsBoundedFast RState I coreWalkFuel (t.numParams + 1) b σ3 = .ok (v4, σ4)) :
    @CtModel.bodyCheck RState I fe t b σ = .ok (!f && v2 && v3 && v4, σ4) := by
  unfold CtModel.bodyCheck
  rw [RM.bind_ok h1, RM.bind_ok h2, RM.bind_ok h3, RM.bind_ok h4]
  rfl

/-- **One table passes**: its bodies' checks all true, the structure found, no table yet. -/
theorem tab_ok {I : IndCtx RState} {fe : EnvV} {t : ProjTableH} {σi σ σ1 σ2 : RState} {v1 : Option CInfoH}
    {v2 : Option ProjTableH}
    (hsz : t.bodies.size = t.numFields)
    (ha : t.bodies.toList.allM (@CtModel.bodyCheck RState I fe t) σi = .ok (true, σ))
    (hf : @EnvV.find? RState I fe t.structName σ = .ok (v1, σ1)) (hv1 : v1 ≠ none)
    (ht : @EnvV.findTable? RState I fe t.structName σ1 = .ok (v2, σ2)) (hv2 : v2 = none) :
    @checkStructProjTableF2 RState I t fe σi = .ok ((), σ2) := by
  rw [@CtModel.checkStructProjTable_eq RState I t fe]
  rw [RM.bind_ok ha]
  have hc : (t.bodies.size = t.numFields ∧ true = true) := ⟨hsz, rfl⟩
  simp only [hc, and_self, ite_true]
  rw [RM.bind_ok hf]
  have h1 : v1.isSome = true := Option.isSome_iff_ne_none.mpr hv1
  simp only [h1, ite_true]
  rw [RM.bind_ok ht, hv2]
  rfl

/-! ## The u32 view of a table's words -/

/-! ## The flag cell -/

end ConLecheX86.F2.Prove.F11.Tbl.CheckTablesAux
