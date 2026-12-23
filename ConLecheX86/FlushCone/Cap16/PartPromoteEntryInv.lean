import ConLecheX86.FlushCone.Cap16.TopValueInv

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open X86WP
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvGeom EnvRep kindOf c5Of tableAt tableOfK)

namespace ConLecheX86.Prove.Cap16.Top.Entry54

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.Top

variable [XHost]

/-! ## The renaming at the entry is the identity -/

omit [XHost] in
theorem cv_mapH_id (v : CValH) : v.mapH id = v := by
  cases v; simp [CValH.mapH]

omit [XHost] in
theorem fire_mapH_id (f : RecRuleFireH) : f.mapH id = f := by
  cases f <;> simp [RecRuleFireH.mapH]

omit [XHost] in
theorem rule_mapH_id (r : RecRuleH) : r.mapH id = r := by
  cases r; simp [RecRuleH.mapH, fire_mapH_id]

omit [XHost] in
theorem rule_mapH_id_fun : RecRuleH.mapH id = id := funext rule_mapH_id

omit [XHost] in
theorem caps_mapH_id (c : IndCapsH) : c.mapH id = c := by
  cases c; simp [IndCapsH.mapH]

omit [XHost] in
theorem cinfo_mapH_id (c : CInfoH) : c.mapH id = c := by
  cases c <;> simp [CInfoH.mapH, cv_mapH_id, caps_mapH_id, rule_mapH_id_fun]

omit [XHost] in
theorem ptab_mapH_id (t : ProjTableH) : t.mapH id = t := by
  cases t; simp [ProjTableH.mapH]

omit [XHost] in
theorem opt_mapH_id (o : Option CInfoH) : o = o.map (CInfoH.mapH id) := by
  cases o with
  | none => rfl
  | some c => exact (congrArg some (cinfo_mapH_id c)).symm

omit [XHost] in
theorem opt_map_self {α : Type} (o : Option α) : o = o.map (fun c => c) := by
  cases o <;> rfl

/-! ## The zone store and the entry ghost -/

/-! ## Facts that read the store only through `node?` and `declOf` do not see the capacity -/

theorem litres_cap {st : Store} {lr : BitVec 64} (hl : LitResOK st lr) (c : Nat) :
    LitResOK { st with cap := c } lr := by
  unfold LitResOK at hl ⊢; exact hl

/-! ## The entry invariant -/

end ConLecheX86.Prove.Cap16.Top.Entry54
