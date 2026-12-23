import ConLecheX86.FlushCone.Cap16.TopIndOwn
import ConLecheX86.FlushCone.Cap16.TopIndStep
import ConLecheX86.F2.FlushCone.Cap16.TopIndStep
import ConLecheX86.FlushCone.Cap16.ListFrame
import ConLecheX86.FlushCone.Cap16.RecFrame
import ConLecheX86.FlushCone.Cap16.PromoteRun
import ConLecheX86.F2.FlushCone.Cap16.PromoteRun
import ConLecheX86.F2.Flush.PromoteStmt
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Env (EnvRep)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvGeom CRecOK crecSize kindOf KindAt u32At tableOfK listWords
  tableAt c5Of tableWords ListAt FireAt RuleAt)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.F2.Prove.Cap16.TopIndCtors
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.TopIndCtors
open ConLecheX86.F2.Flush.Promote

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.Top ConLecheX86.Prove.Cap16.EnvFrame
open_if_ns ConLecheX86.F2.Prove.Cap16.Top ConLecheX86.F2.Prove.Cap16.EnvFrame ConLecheX86.F2.Prove.Cap16.TopValue ConLecheX86.F2.Prove.Cap16.EnvGate ConLecheX86.F2.Prove.Cap16.GoLeafArms
open_if_ns ConLecheX86.F2.Prove.Cap16
open ConLecheX86.Prove.Cap16.TopInd ConLecheX86.Prove.Cap16.TopValue

variable [X86WP.XHost]

theorem pw_keeps {src st st' : Store} {sb h h' : Handle} (hw : PromotedW src st st' sb h h') :
    KeepsBelow st st' sb := by
  by_cases hl : h < sb
  · rw [(hw.1 hl).2]; intro _ _ _; rfl
  · exact (hw.2 (Nat.le_of_not_lt hl)).keeps

theorem pl_keeps {sb : Nat} {src st st' : Store} {L L' : List Handle} (hl : PromotedList sb src st st' L L') :
    KeepsBelow st st' sb := by
  induction hl with
  | nil => intro _ _ _; rfl
  | cons hw _ ih =>
    intro h h1 h2
    rw [ih h h1 (Nat.lt_of_lt_of_le h2 (TopCrec.pw_ext hw).top), pw_keeps hw h h1 h2]

/-! ## Part A. An IND's two lists, generic in the half of word 4 -/

theorem run_bound {V : Tables2} {x : PromoArgs2 V} {gh : Ghost V}
    {cur : (Handle → Handle) → CInfoH → CInfoH} {hsCur : CInfoH → List Handle} (hinv : Inv x gh cur hsCur)
    {k0 : Nat} {v : CValH} {caps : IndCapsH} (hrow : gh.V.consts[k0]? = some (.indInfo v caps))
    (hgo : gh.e.off[k0]? = some gh.i) {m : Nat} (hm : m < 2) {hs' : List (BitVec 32)}
    (hlen : hs'.length = (listHs gh.e.ews (u32At gh.e.ews (gh.i + 4) m)).length) :
    2 * u32At gh.e.ews (gh.i + 4) m + 1 + hs'.length ≤ 2 * gh.e.ews.length :=
  run_bound_of_listAt (ind_listAt (hinv.rep.crec k0 _ gh.i hrow hgo).2.2.2.2 hm) hinv.rep.et_le hlen

/-! ## Part C. The tables equation for one row, and the phases inside the arm -/

end ConLecheX86.F2.Prove.Cap16.TopIndCtors
