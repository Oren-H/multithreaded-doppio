import ConLecheX86.F2.Prove.F7.Infer.Binders
import ConLecheX86.F2.Prove.F7.Infer.BindDone
import ConLecheX86.F2.Prove.F7.Infer.BindLoop
import ConLecheX86.F2.Prove.F7.Infer.BindLeaf
import ConLecheX86.F2.Prove.F7.Infer.BindOut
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
variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- **The binder arm** (`infer_body__binders` .. `infer_body__bdone`, ∀ and λ at `io = 0`): for every fuel `n`
whose knot meets its contracts, from the arm's label every run reaches `infer_body`'s outcome. The callees: the knot
(`KnotMeets`), `st_mk_fvar`, `inst_rev_range_m`, `abs_range`, `st_mk_pi`, `st_mk_limax`, `st_mk_sort`; the epilogue
`infer_body__ret` (`hret`). -/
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
    (hret : ∀ (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData),
      RetGoal W K n y R ra t) :
    ∀ n, KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n →
      ∀ (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (v : NodeE),
        y.a.f = false → (∃ ty b, v = .forallE ty b ∨ v = .lam ty b) →
          ArmGoal W K "infer_body__binders" n y R ra t v := fun n hKM =>
  binders_goal W K hk n hKM hnfv hfv
    (Loop.r_loop W K hk n hKM hnir hir hnfv hfv)
    (Leaf.r_leaf W K hk n hKM hnir hir hnab hab)
    (Out.r_lout W K hk n hnab hab hnpi hpi)
    (Out.r_pout W K hk n hnlm hlm hnso hso)
    (r_done W K hk n)
    (hret n)

end

end ConLecheX86.F2.Prove.F7.Infer.Body.Bind
