import ConLecheX86.F2.Prove.F7.Infer.Binders
import ConLecheX86.F2.Prove.F7.Infer.BindDone
import ConLecheX86.F2.Prove.F7.Infer.BindLoop
import ConLecheX86.F2.Prove.F7.Infer.BindLeaf
import ConLecheX86.F2.Prove.F7.Infer.BindOut
import ConLecheX86.F2.Prove.F7.Infer.BindWant
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLeche
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.Infer.Body.Bind
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer ConLecheX86.F2.Prove.F7.Infer.Body

section
variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- **The binder arm** (`infer_body__binders` .. `infer_body__bdone`, ∀ and λ at `io = 0`): for every fuel `n` whose knot
meets its contracts, from the arm's label every run reaches the arm's outcome (`armC`). A lambda's wanted type `P` (`0`:
none) is a live handle in the cell `pw`; an arrow's cell is any word. The callees: the knot (`KnotMeets`), `st_mk_fvar`,
`inst_rev_range_m`, `abs_range`, `st_mk_pi`, `st_mk_limax`, `st_mk_sort`, `dom_match_go0`. -/
theorem binders_arm {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k)
    {nfv : Nat} (hnfv : nfv + 512 ≤ cStackSlack)
    (hfv : (mkFVarK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nfv).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    {nir : Nat} (hnir : nir + 512 ≤ cStackSlack)
    (hir : (instRevRangeK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nir).Meets 0 (Kraken.Labels.label! "inst_rev_range_m"))
    {nab : Nat} (hnab : nab + 512 ≤ cStackSlack)
    (hab : (absRangeI (ConLecheX86.F2.Prove.F7.KView.withEnv W) nab).Meets 0 (Kraken.Labels.label! "abs_range"))
    {npi : Nat} (hnpi : npi + 512 ≤ cStackSlack)
    (hpi : (mkPiK (ConLecheX86.F2.Prove.F7.KView.withEnv W) npi).Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    {nlm : Nat} (hnlm : nlm + 512 ≤ cStackSlack)
    (hlm : (mkLIMaxK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nlm).Meets 0 (Kraken.Labels.label! "st_mk_limax"))
    {nso : Nat} (hnso : nso + 512 ≤ cStackSlack)
    (hso : (mkSortK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nso).Meets 0 (Kraken.Labels.label! "st_mk_sort"))
    {ndm : Nat} (hndm : ndm + 512 ≤ cStackSlack)
    (hdm : (domMatchGoK (ConLecheX86.F2.Prove.F7.KView.withEnv W) ndm).Meets 0 (Kraken.Labels.label! "dom_match_go0"))
    (n : Nat) (hKM : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n) (P : Handle) (pw : BitVec 64)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (pi : Bool)
    (ty b : Handle) (hf : y.a.f = false) (hpw : pi = false → pw.toNat = P) (hP : P = 0 ∨ LiveE y.σ.store P) :
    BindGoal L W K P pw n y R ra t pi ty b := by
  intro s hpre m hm
  have hall : ∀ i, (cuts L W K P pw n y R ra t pi ty b).Region ((armC L W K pi P n).Outcome 0 y R ra t) i := by
    intro i
    cases i with
    | entry => exact r_entry L W K P pw hk n hKM hnfv hfv y R ra t pi ty b
    | count u fv0 σc xc φc w0 cnt tc => exact r_count L W K P pw hk n y R ra t pi ty b u fv0 σc xc φc w0 cnt tc
    | counted u fv0 σc xc φc w0 nm tc => exact r_counted L W K P pw hk n y R ra t pi ty b u fv0 σc xc φc w0 nm tc
    | loop σc xc φc nm p tp fvs ss gf gs w24 w16 =>
      exact Loop.r_loop L W K P pw hk n hKM hnir hir hnfv hfv y R ra t pi ty b σc xc φc nm p tp fvs ss gf gs w24 w16
    | leaf σc xc φc nm tp fvs ss w24 w16 =>
      exact Leaf.r_leaf L W K P pw hk n hKM hnir hir y R ra t pi ty b hpw hP σc xc φc nm tp fvs ss w24 w16
    | lout σc xc φc nm J cur fvs ss w24 w16 =>
      exact Out.r_lout L W K P pw hk n hnab hab hnpi hpi y R ra t pi ty b σc xc φc nm J cur fvs ss w24 w16
    | pout σc xc φc nm J cur fvs ss w24 w16 =>
      exact Out.r_pout L W K P pw hk n hnlm hlm hnso hso y R ra t pi ty b σc xc φc nm J cur fvs ss w24 w16
    | lclose σc xc φc nm bt fvs ss w24 w16 =>
      exact Leaf.r_lclose L W K P pw hk n hnab hab y R ra t pi ty b σc xc φc nm bt fvs ss w24 w16
    | want σc xc φc nm bt p j fvs ss w24 w16 =>
      exact Leaf.r_want L W K P pw hk n hndm hdm y R ra t pi ty b σc xc φc nm bt p j fvs ss w24 w16
    | wbuild σc xc φc nm bt p fvs ss =>
      exact Leaf.r_wbuild L W K P pw hk n hKM hnir hir y R ra t pi ty b σc xc φc nm bt p fvs ss
    | done σc xc φc nm v fl fw sw w24 w16 =>
      exact r_done L W K P pw hk n y R ra t pi ty b (body_retW L W K hk pi P n y R ra t) σc xc φc nm v fl fw sw w24 w16
  exact (cuts L W K P pw n y R ra t pi ty b).runs_label hall .entry rfl (s := { s with dmem := m }) ⟨hpre, hf⟩ hm

end

end ConLecheX86.F2.Prove.F7.Infer.Body.Bind
