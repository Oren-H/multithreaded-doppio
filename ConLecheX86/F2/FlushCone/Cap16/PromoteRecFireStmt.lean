import ConLecheX86.FlushCone.Cap16.PromoteRecFireStmt
import ConLecheX86.F2.FlushCone.Cap16.PromoteRecRules
import ConLecheX86.F2.Flush.PromoteStmt
import ConLecheX86.F2.Store.GenView2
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

/-- **Case C, stated**: the fire record walked. -/
def RecInvFire : Prop :=
  ∀ {V : Tables2} (_hP : ∀ {st : Store} {img : StoreImg2} {vi : V.Img}, V.ok st img vi → PayloadOK2 st img.us)
    {x : PromoArgs2 V} {gh : Ghost V} (_hb : EnvAtBoundary2 x) (_hz : x.pl ≤ x.sb) (_hinv : AtArm x gh)
    {k0 : Nat} {v : CValH} {mI rP : Nat} {isK : Bool} {rs : List RecRuleH}
    (_hc : x.fe.base.consts[k0]? = some (.recInfo v mI rP isK rs)) (_ho : x.e.off[k0]? = some gh.i)
    (_hwk : FireWalked gh.e.ews gh.i)
    {rs' : List Rule} {fi' : Fire} (_hn : rs'.length = nOf gh.e.ews gh.i)
    (_hkd : fi'.kind = (fireOf gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i)).1.kind)
    (_hlv : fi'.lev.length = (fireOf gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i)).1.lev.length)
    (_hpn : fi'.pins.length = (fireOf gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i)).1.pins.length)
    (_hnf : rs'.map Rule.nfields =
      (rulesAt gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i)).map Rule.nfields)
    (_hfo : rs'.map Rule.fire = (rulesAt gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i)).map Rule.fire)
    {st' : Store} {img' : StoreImg2} {vi' : V.Img}
    (_hl : PromotedList x.sb x.st gh.st st' (fireHs gh.e.ews gh.i) (ruleHs rs' ++ fi'.hs))
    (_hok' : StoreImgOK2 st' img')
    (_hvok' : V.ok st' img' vi') (_hgr' : Grow2 gh.img img') (_hlr' : LitResOK st' x.lr)
    (_hsc' : ScratchOK x.st img'.us gh.sc.old) (_hsa' : SrcAgree x.st st' x.sb)
    (_hdecl' : st'.decl = gh.st.decl)
    (_hnw' : ∀ (hh : Handle) (v : NodeN), st'.node? hh = some (.n v) → gh.st.node? hh = none →
      ConLecheX86.F2.Prove.Env.nw img'.us hh = 0)
    (_hcz' : F2.Flush.Promote.CacheZero2 st' img'.us gh.st.top)
    (_hpz' : ConLecheX86.Model.Store.PadsOK2 st' img'.us),
    AtDone x (afterR gh k0 (.recInfo v mI rP isK rs) st' img' vi'
      (fireHs gh.e.ews gh.i) (ruleHs rs' ++ fi'.hs)
      (setHalves gh.e.ews (2 * pOf gh.e.ews gh.i)
        (recRun gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i) rs' fi')))

end ConLecheX86.F2.Prove.Cap16.RecInv
