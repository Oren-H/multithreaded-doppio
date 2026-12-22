import ConLecheX86Text.Version9
import ConLecheX86.F2.Prove.F7.Infer.Dispatch
import ConLecheX86.F2.Prove.F7.Infer.LetIO
import ConLecheX86.F2.Prove.F7.Infer.Simple
import ConLecheX86.F2.Prove.F7.Infer.App
import ConLecheX86.Hand.Prove.F7.InferNioMC
import ConLecheX86.F2.Prove.F7.Infer.GuardSig
import ConLecheX86.F2.Prove.F7.Infer.ProjView
import ConLecheX86.F2.Prove.F7.Infer.Proj
import ConLecheX86.F2.Prove.F7.Infer.ProjTail
import ConLecheX86.F2.Prove.F7.Infer.ProjMiss
import ConLecheX86.F2.Prove.F7.Infer.ConstB
import ConLecheX86.F2.Prove.F7.Infer.LitEq
import ConLecheX86.F2.Prove.F7.Infer.BindArm
import ConLecheX86.F2.Prove.F7.Infer.Text
import ConLecheX86Text.F2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.Infer.Body.Top
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer ConLecheX86.F2.Prove.F7.Infer.Body

section
variable [XHost] (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH)

/-- `infer_body__lam` with `abs1` in the form `abs1I` (M3b's `abstract1H`). -/
theorem lam_goal_abs1I {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    (hKM : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
    {nf ni na np : Nat} (hnf : nf + 512 ≤ cStackSlack) (hni : ni + 512 ≤ cStackSlack)
    (hna : na + 512 ≤ cStackSlack) (hnp : np + 512 ≤ cStackSlack)
    (hFV : (mkFVarK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nf).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hI1 : (inst1K (ConLecheX86.F2.Prove.F7.KView.withEnv W) ni).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (hAB : (abs1I (ConLecheX86.F2.Prove.F7.KView.withEnv W) na).Meets 0 (Kraken.Labels.label! "abs1"))
    (hMP : (mkPiK (ConLecheX86.F2.Prove.F7.KView.withEnv W) np).Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (hbind : ∀ y R ra t v, y.a.f = false → (∃ ty b, v = .forallE ty b ∨ v = .lam ty b) →
      ArmGoal W K "infer_body__binders" n y R ra t v)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) :
    ∀ ty b, ArmGoal W K "infer_body__lam" n y R ra t (.lam ty b) := by
  intro ty b s hpre m hm
  exact (LetIO.armCuts W n y R ra t (.lam ty b) "infer_body__lam").runs_label
    (fun _ => LetIO.r_lam W K hk n hbind y R ra t ty b
      (fun hf => LetIO.lam_io_goal_abs1I W K hk n hKM hnf hni hna hnp hFV hI1 hAB hMP
        (fun y R ra t => body_ret W K hk n y R ra t) y R ra t ty b hf)) () rfl hpre hm

/-- **`infer_body` meets `bodyC W K f`**, relative to the binder arm (`hbindA`: see the header). -/
theorem infer_body_meets_arms {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k)
    (hH : ∀ fe x σ, KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) fe x σ → InferH fe σ.store x.hs)
    (hL : ∀ fe x σ, KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) fe x σ → 83 ≤ x.hs.length)
    (hmax : ∀ fe img kp σ, (ConLecheX86.F2.Prove.F7.KView.withEnv W).keptOK fe img kp σ →
      σ.maxNatSize = ConLeche.Cached.maxNatSizeDefault)
    (hwk : ∀ fe x σ, KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) fe x σ → WkOK σ.store fe.wk)
    {ns nf np nls nli : Nat} (hns : ns + 512 ≤ cStackSlack) (hnf : nf + 512 ≤ cStackSlack)
    (hnp : np + 512 ≤ cStackSlack) (hnls : nls + 512 ≤ cStackSlack) (hnli : nli + 512 ≤ cStackSlack)
    (hms : (mkSortK (ConLecheX86.F2.Prove.F7.KView.withEnv W) ns).Meets 0 (Kraken.Labels.label! "st_mk_sort"))
    (hfv : (mkFVarK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nf).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hpi : (mkPiK (ConLecheX86.F2.Prove.F7.KView.withEnv W) np).Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (hls : (mkLSuccK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nls).Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (hli : (mkLIMaxK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nli).Meets 0 (Kraken.Labels.label! "st_mk_limax"))
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hefp : ConLecheX86.F2.Prove.Env.envFindProjC.Meets 0 (Kraken.Labels.label! "env_find_proj"))
    (heft : ConLecheX86.F2.Prove.Env.envFindTableC.Meets 0 (Kraken.Labels.label! "env_find_table"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    {nlo nl nrr nin nab : Nat} (hnlo : nlo + 512 ≤ cStackSlack)
    (hnl : nl + 512 ≤ cStackSlack) (hnrr : nrr + 512 ≤ cStackSlack)
    (hnin : nin + 512 ≤ cStackSlack) (hnab : nab + 512 ≤ cStackSlack)
    (hlo : (litOkK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nlo).Meets 0 (Kraken.Labels.label! "lit_ok"))
    {nlt : Nat} (hnlt : nlt + 512 ≤ cStackSlack)
    (hlt : (litTypeK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nlt).Meets 0 (Kraken.Labels.label! "lit_type"))
    (hct : (ConLecheX86.F2.Prove.F5c.constTyAtK (ConLecheX86.F2.Prove.F7.KView.withEnv W)).Meets 0
      (Kraken.Labels.label! "const_ty_at"))
    (hilp : (instLPK W nl).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hrr : (instRevRangeK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nrr).Meets 0
      (Kraken.Labels.label! "inst_rev_range_m"))
    (hin : (inst1K (ConLecheX86.F2.Prove.F7.KView.withEnv W) nin).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (hab : (abs1I (ConLecheX86.F2.Prove.F7.KView.withEnv W) nab).Meets 0 (Kraken.Labels.label! "abs1"))
    (hdarg : ∀ n, KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n →
      (dargC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "infer_darg"))
    (hguard : ∀ n, KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n →
      (ConLecheX86.F2.Prove.F7.Infer.GuardSig.guardC2 W K n).Meets 0 (Kraken.Labels.label! "infer_guard"))
    {nm : Nat} (hnm : nm + 512 ≤ cStackSlack)
    (hdm : (domMatchGoK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nm).Meets 0 (Kraken.Labels.label! "dom_match_go0"))
    (hmiss : ∀ n, App.MissStep K n)
    (probeT : EnvV → Bool → Handle → RM (Option Handle))
    (putT : EnvV → Bool → Handle → Handle → RM Unit)
    (hK : ∀ fe f e d i, (K fe (f + 1) e).infer d i =
      ConLecheX86.Prove.F7.Infer.Entry.slotI (probeT fe e) (putT fe e) (fun i => inferBodySHF2 (K fe f e) fe d i) i)
    (hT1 : ConLecheX86.F2.Prove.F7.Infer.Entry.T1Inline (ConLecheX86.F2.Prove.F7.KView.withEnv W) probeT)
    (hbindA : ∀ n, KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n →
      ∀ (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData)
        (v : NodeE), y.a.f = false → (∃ ty b, v = .forallE ty b ∨ v = .lam ty b) →
        ArmGoal W K "infer_body__binders" n y R ra t v)
    (f : Nat) (hb : KnotBelow (ConLecheX86.F2.Prove.F7.KView.withEnv W) K (f + 1))
    (hniom : (ConLecheX86.Hand.Prove.F7.InferNioM.inferNioMC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K probeT f).Meets 0
      (Kraken.Labels.label! "infer_nio_m")) :
    (bodyC W K f).Meets 0 (Kraken.Labels.label! "infer_body") := by
  have hKM : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K f := hb f (Nat.lt_succ_self f)
  have hlq : Simple.LitOkEq W := ConLecheX86.F2.Prove.F7.Infer.Body.LitEq.litOkEq W hwk
  have hret : ∀ y R ra t, RetGoal W K f y R ra t := fun y R ra t => body_ret W K hk f y R ra t
  have hmx : ∀ fe x σ, KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) fe x σ →
      σ.maxNatSize = ConLeche.Cached.maxNatSizeDefault :=
    fun fe x σ h => hmax fe x.img x.kept σ h.2.2.2.2
  exact body_meets_of_arms hk W K f hret
    (fun y R ra t u => Simple.sort_arm W K hk hls hms hnls hns f y R ra t u)
    (fun y R ra t i ty => Simple.fvar_arm W K hk f y R ra t i ty)
    (ConstB.const_arm hk W K f hL hef hct)
    (fun y R ra t m => Simple.natlit_arm W K hk hlo hlq hnlo hH hL hmx f y R ra t m)
    (fun y R ra t sx => Simple.strlit_arm W K hk hlt hnlt f y R ra t sx)
    (fun y R ra t ty v b => LetIO.let_goal W K hk f hKM hnin hin y R ra t (hret y R ra t) ty v b)
    (fun y R ra t ty b => LetIO.pi_goal W K hk f hKM hnf hnin hnli hns hfv hin hli hms (hbindA f hKM) y R ra t
      (hret y R ra t) ty b)
    (fun y R ra t ty b => lam_goal_abs1I W K hk f hKM hnf hnin hnab hnp hfv hin hab hpi (hbindA f hKM) y R ra t ty b)
    (fun y R ra t g a => App.app_goal W K probeT hk f hKM hsl hsf (hdarg f hKM) hnrr hrr hnm hdm (hmiss f) putT hK hT1
      hniom hret y R ra t (.app g a) ⟨g, a, rfl⟩)
    (fun y R ra t sn i pe => Proj.proj_goal W K hk f hKM hsl hefp hguard nl (by omega) hilp
      (ProjView.hTy_of_krep W) (ProjView.hPT_of_krep W)
      (Proj.r_ptail W K hk f hsf nrr (by omega) hrr) (Proj.r_pmiss W K hk f heft hef) hret
      y R ra t (.proj sn i pe) ⟨sn, i, pe, rfl⟩)

/-- **`infer_body` meets `bodyC W K f`**: every arm is its theorem (`Bind.binders_arm` for the telescope of `pi` and
`lam`). -/
theorem infer_body_meets {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k)
    (hH : ∀ fe x σ, KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) fe x σ → InferH fe σ.store x.hs)
    (hL : ∀ fe x σ, KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) fe x σ → 83 ≤ x.hs.length)
    (hmax : ∀ fe img kp σ, (ConLecheX86.F2.Prove.F7.KView.withEnv W).keptOK fe img kp σ →
      σ.maxNatSize = ConLeche.Cached.maxNatSizeDefault)
    (hwk : ∀ fe x σ, KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) fe x σ → WkOK σ.store fe.wk)
    {ns nf np nls nli : Nat} (hns : ns + 512 ≤ cStackSlack) (hnf : nf + 512 ≤ cStackSlack)
    (hnp : np + 512 ≤ cStackSlack) (hnls : nls + 512 ≤ cStackSlack) (hnli : nli + 512 ≤ cStackSlack)
    (hms : (mkSortK (ConLecheX86.F2.Prove.F7.KView.withEnv W) ns).Meets 0 (Kraken.Labels.label! "st_mk_sort"))
    (hfv : (mkFVarK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nf).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hpi : (mkPiK (ConLecheX86.F2.Prove.F7.KView.withEnv W) np).Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (hls : (mkLSuccK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nls).Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (hli : (mkLIMaxK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nli).Meets 0 (Kraken.Labels.label! "st_mk_limax"))
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hefp : ConLecheX86.F2.Prove.Env.envFindProjC.Meets 0 (Kraken.Labels.label! "env_find_proj"))
    (heft : ConLecheX86.F2.Prove.Env.envFindTableC.Meets 0 (Kraken.Labels.label! "env_find_table"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    {nlo nl nar nrr nin nab : Nat} (hnlo : nlo + 512 ≤ cStackSlack)
    (hnl : nl + 512 ≤ cStackSlack) (hnar : nar + 512 ≤ cStackSlack) (hnrr : nrr + 512 ≤ cStackSlack)
    (hnin : nin + 512 ≤ cStackSlack) (hnab : nab + 512 ≤ cStackSlack)
    (hlo : (litOkK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nlo).Meets 0 (Kraken.Labels.label! "lit_ok"))
    {nlt : Nat} (hnlt : nlt + 512 ≤ cStackSlack)
    (hlt : (litTypeK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nlt).Meets 0 (Kraken.Labels.label! "lit_type"))
    (hct : (ConLecheX86.F2.Prove.F5c.constTyAtK (ConLecheX86.F2.Prove.F7.KView.withEnv W)).Meets 0
      (Kraken.Labels.label! "const_ty_at"))
    (hilp : (instLPK W nl).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (har : (absRangeI (ConLecheX86.F2.Prove.F7.KView.withEnv W) nar).Meets 0 (Kraken.Labels.label! "abs_range"))
    (hrr : (instRevRangeK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nrr).Meets 0
      (Kraken.Labels.label! "inst_rev_range_m"))
    (hin : (inst1K (ConLecheX86.F2.Prove.F7.KView.withEnv W) nin).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (hab : (abs1I (ConLecheX86.F2.Prove.F7.KView.withEnv W) nab).Meets 0 (Kraken.Labels.label! "abs1"))
    (hdarg : ∀ n, KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n →
      (dargC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "infer_darg"))
    (hguard : ∀ n, KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n →
      (ConLecheX86.F2.Prove.F7.Infer.GuardSig.guardC2 W K n).Meets 0 (Kraken.Labels.label! "infer_guard"))
    {nm : Nat} (hnm : nm + 512 ≤ cStackSlack)
    (hdm : (domMatchGoK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nm).Meets 0 (Kraken.Labels.label! "dom_match_go0"))
    (hmiss : ∀ n, App.MissStep K n)
    (probeT : EnvV → Bool → Handle → RM (Option Handle))
    (putT : EnvV → Bool → Handle → Handle → RM Unit)
    (hK : ∀ fe f e d i, (K fe (f + 1) e).infer d i =
      ConLecheX86.Prove.F7.Infer.Entry.slotI (probeT fe e) (putT fe e) (fun i => inferBodySHF2 (K fe f e) fe d i) i)
    (hT1 : ConLecheX86.F2.Prove.F7.Infer.Entry.T1Inline (ConLecheX86.F2.Prove.F7.KView.withEnv W) probeT)
    (f : Nat) (hb : KnotBelow (ConLecheX86.F2.Prove.F7.KView.withEnv W) K (f + 1))
    (hniom : (ConLecheX86.Hand.Prove.F7.InferNioM.inferNioMC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K probeT f).Meets 0
      (Kraken.Labels.label! "infer_nio_m")) :
    (bodyC W K f).Meets 0 (Kraken.Labels.label! "infer_body") :=
  infer_body_meets_arms W K hk hH hL hmax hwk hns hnf hnp hnls hnli hms hfv hpi hls hli hef hefp heft hsl hsf
    hnlo hnl hnrr hnin hnab hlo hnlt hlt hct hilp hrr hin hab hdarg hguard hnm hdm hmiss probeT putT hK hT1
    (ConLecheX86.F2.Prove.F7.Infer.Body.Bind.binders_arm W K hk hnf hfv hnrr hrr hnar har hnp hpi hnli hli hns hms
      (fun n y R ra t => body_ret W K hk n y R ra t))
    f hb hniom

end

end ConLecheX86.F2.Prove.F7.Infer.Body.Top
