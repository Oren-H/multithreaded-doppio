-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.Prove.F11.Tbl.CtModelAux
import ConLecheX86.Prove.F11.Tbl.CtModel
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
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Tbl.CtModel
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Tbl
open_if_ns ConLecheX86.Prove.F11.Tbl.CtModel

variable {σ : Type} [IndCtx σ]

/-! ## 1. The member loop -/

theorem ctab_none (fe : EnvV) {es : List (Option ProjTableH)} {i : Nat} (hi : i < es.length)
    (h : es[i] = none) :
    checkBlockTablesF2 (σ := σ) fe ((es.drop i).filterMap id) = checkBlockTablesF2 fe ((es.drop (i + 1)).filterMap id) := by
  rw [List.drop_eq_getElem_cons hi, h]; rfl

theorem ctab_some (fe : EnvV) {es : List (Option ProjTableH)} {i : Nat} {t : ProjTableH} (hi : i < es.length)
    (h : es[i] = some t) :
    checkBlockTablesF2 (σ := σ) fe ((es.drop i).filterMap id) =
      (do checkStructProjTableF2 t fe; checkBlockTablesF2 fe ((es.drop (i + 1)).filterMap id)) := by
  rw [List.drop_eq_getElem_cons hi, h]; rfl

theorem ctab_end (fe : EnvV) {es : List (Option ProjTableH)} {i : Nat} (hi : es.length ≤ i) :
    checkBlockTablesF2 (σ := σ) fe ((es.drop i).filterMap id) = pure () := by
  rw [List.drop_eq_nil_of_le hi]; rfl

/-! ## 2. One table -/

/-- One body's four checks, in `checkStructProjTable`'s order (all four run; then their conjunction). -/
noncomputable def bodyCheck (fe : EnvV) (t : ProjTableH) (b : Handle) : AM σ Bool := do
  pure (!(← hasFvarFast coreWalkFuel b) && (← allLevelParamsDefined t.levelParams b) &&
    (← constsResolveFFastF2 fe b) && (← looseBVarsBoundedFast coreWalkFuel (t.numParams + 1) b))

theorem checkStructProjTable_eq (t : ProjTableH) (fe : EnvV) :
    checkStructProjTableF2 (σ := σ) t fe = (do
      let ok ← t.bodies.toList.allM (bodyCheck fe t)
      unless t.bodies.size = t.numFields ∧ ok do
        fail (.internal "direct structure: projection body scoping")
      unless (← fe.find? t.structName).isSome do
        fail (.internal "direct structure: projection table before its structure")
      unless (← fe.findTable? t.structName).isNone do
        fail (.invalid "projection table taken")) := by
  rfl

end ConLecheX86.F2.Prove.F11.Tbl.CtModel
