import ConLecheX86.FlushCone.Cap16.RecFireNamed
import ConLecheX86.F2.FlushCone.Cap16.PromoteRecInst
import ConLecheX86.F2.FlushCone.Cap16.PartFireLive
import ConLecheX86.F2.Flush.PromoteStmt
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvGeom CRecOK crecSize kindOf KindAt u32At tableOfK listWords
  ListAt c5Of RuleAt FireAt)
open ConLecheX86.Cap16 (denoteAgree)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.F2.Prove.Cap16.RecInv
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.RecInv
open ConLecheX86.F2.Flush.Promote

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.Top ConLecheX86.Prove.Cap16.EnvFrame
open_if_ns ConLecheX86.F2.Prove.Cap16.Top ConLecheX86.F2.Prove.Cap16.EnvFrame ConLecheX86.F2.Prove.Cap16.TopValue ConLecheX86.F2.Prove.Cap16.EnvGate ConLecheX86.F2.Prove.Cap16.GoLeafArms
open_if_ns ConLecheX86.F2.Prove.Cap16
open ConLecheX86.Prove.Cap16.TopValue
open_if_ns ConLecheX86.Prove.Cap16.RecRho ConLecheX86.F2.Prove.Cap16.RecRho ConLecheX86.Prove.Cap16.RecMem

variable [X86WP.XHost]

/-! ## The premise at the arm -/

/-- **The record at `r12` is laid out in the current words**, its third conjunct: the invariant carries the
view (`AtArm`'s `rep`), and route (C) gave that view the field `laid` for every row. The twin of `arm_rec`'s
`fire_at_cur`, from the view instead of the invariant's own fire clause. -/
theorem arm_named {V : Tables2} {x : PromoArgs2 V} {gh : Ghost V} (hinv : AtArm x gh) {k0 : Nat} {v : CValH}
    {mI rP : Nat} {isK : Bool} {rs : List RecRuleH}
    (hc : x.fe.base.consts[k0]? = some (.recInfo v mI rP isK rs)) (ho : x.e.off[k0]? = some gh.i) :
    ConLecheX86.Prove.Env.Laid.FireNamed gh.e.ews gh.i := by
  have hgo : gh.e.off[k0]? = some gh.i := by rw [hinv.off]; exact ho
  have hrow : gh.V.consts[k0]? = some (.recInfo (v.mapH gh.rho) mI rP isK rs) := by
    rw [hinv.view_cur k0 gh.i ho rfl, hc]; rfl
  exact (hinv.rep.laid k0 _ gh.i hrow hgo).2.2

end ConLecheX86.F2.Prove.Cap16.RecInv
