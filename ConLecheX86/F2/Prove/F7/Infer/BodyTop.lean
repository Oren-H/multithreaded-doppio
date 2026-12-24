import ConLecheX86.F2.Prove.F7.InstLrC
import ConLecheX86.F2.Prove.F7.DomMatchLv.Contract
import ConLecheX86.F2.Prove.F7.Infer.HeadCuts
import ConLecheX86.F2.Prove.F7.Infer.RawBase
import ConLecheX86.F2.Prove.Head.RawF
import ConLecheX86.F2.Prove.F7.Infer.LetNestTop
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
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.Infer.LamTop

open Kraken.X64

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
variable [XHost] (L : Lim2) (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH)

/-- **`infer_body` meets `bodyC L W K f`**: every arm is its theorem (`Bind.binders_arm` for the telescope of `pi` and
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
    (hfv : (ctxOpenC (ConLecheX86.F2.Prove.F7.KView.withEnv W) nf).Meets 0 (Kraken.Labels.label! "ctx_open"))
    (hcf : CtxFree (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (hSt : ∀ n fe e, KnotSt (K fe n e))
    (hpi : (mkPiK (ConLecheX86.F2.Prove.F7.KView.withEnv W) np).Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (hls : (mkLSuccK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nls).Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (hli : (mkLIMaxK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nli).Meets 0 (Kraken.Labels.label! "st_mk_limax"))
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hefp : ConLecheX86.F2.Prove.Env.envFindProjC.Meets 0 (Kraken.Labels.label! "env_find_proj"))
    (heft : ConLecheX86.F2.Prove.Env.envFindTableC.Meets 0 (Kraken.Labels.label! "env_find_table"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    {nlo nl nar nrr nin : Nat} (hnlo : nlo + 512 ≤ cStackSlack)
    (hnl : nl + 512 ≤ cStackSlack) (hnar : nar + 512 ≤ cStackSlack) (hnrr : nrr + 512 ≤ cStackSlack)
    (hnin : nin + 512 ≤ cStackSlack)
    (hlo : (litOkK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nlo).Meets 0 (Kraken.Labels.label! "lit_ok"))
    {nlt : Nat} (hnlt : nlt + 512 ≤ cStackSlack)
    (hlt : (litTypeK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nlt).Meets 0 (Kraken.Labels.label! "lit_type"))
    (hct : (ConLecheX86.F2.Prove.F5c.constTyAtK (ConLecheX86.F2.Prove.F7.KView.withEnv W)).Meets 0
      (Kraken.Labels.label! "const_ty_at"))
    (hilp : (instLPK W nl).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (har : (ctxCloseC (ConLecheX86.F2.Prove.F7.KView.withEnv W) nar).Meets 0 (Kraken.Labels.label! "ctx_close"))
    (hrr : (instRevRangeK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nrr).Meets 0
      (Kraken.Labels.label! "inst_rev_range_m"))
    {nrc : Nat} (hnrc : nrc + 512 ≤ cStackSlack)
    (hrc : (ConLecheX86.F2.Prove.F7.instRevRangeCK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nrc).Meets 0 (Kraken.Labels.label! "inst_rev_range_c"))
    (hin : (inst1K (ConLecheX86.F2.Prove.F7.KView.withEnv W) nin).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (hdarg : ∀ n, KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n →
      (dargC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "infer_darg"))
    (hguard : ∀ n, KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n →
      (ConLecheX86.F2.Prove.F7.Infer.GuardSig.guardC2 W K n).Meets 0 (Kraken.Labels.label! "infer_guard"))
    {nm : Nat} (hnm : nm + 512 ≤ cStackSlack)
    (hdm : (ConLecheX86.Hand.Prove.F7.DomMatch.domMatchGo0FK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nm).Meets 0 (Kraken.Labels.label! "dom_match_go0"))
    (hLR : (ConLecheX86.F2.Prove.F7.InstLr.instLrK (ConLecheX86.F2.Prove.F7.KView.withEnv W)).Meets 0 (Kraken.Labels.label! "inst_lr"))
    (hdmLv : ConLecheX86.F2.Prove.F7.DomMatchLv.dmLvC.Meets 0 (Kraken.Labels.label! "dom_match_lv"))
    (hmiss : ∀ n, App.MissStep L K n)
    (probeT : EnvV → Bool → Handle → RM (Option Handle))
    (putT : EnvV → Bool → Handle → Handle → RM Unit)
    (hK : ∀ fe f e d i, (K fe (f + 1) e).infer d i =
      ConLecheX86.Prove.F7.Infer.Entry.slotI (probeT fe e) (putT fe e) (fun i => inferBodyRHF2 L ConLecheX86.F2.Prove.Head.rawF e (K fe f e) fe d i) i)
    (hT1 : ConLecheX86.F2.Prove.F7.Infer.Entry.T1InlineK (ConLecheX86.F2.Prove.F7.KView.withEnv W) probeT)
    (hfar : (ConLecheX86.F2.Prove.Kept.KrFarX.farC 1536#64 1544#64).Meets 56 (Kraken.Labels.label! "kr_far_t1m"))
    (hputE : ∀ fe h v σ, putT fe false h v σ = putUMF2 L fe false .infer h v σ)
    {npt : Nat} (hnpt : npt + 512 ≤ cStackSlack)
    (htp : (ConLecheX86.F2.Prove.F7.Infer.Entry.typePutK (ConLecheX86.F2.Prove.F7.KView.withEnv W) putT npt).Meets 0
      (Kraken.Labels.label! "kr_type_put"))
    {ngw : Nat} (hngw : ngw + 512 ≤ cStackSlack)
    (hwg : (ConLecheX86.F2.Prove.F7.Infer.Entry.wantGetK (ConLecheX86.F2.Prove.F7.KView.withEnv W) ngw).Meets 0 (Kraken.Labels.label! "kr_x_get"))
    {npw : Nat} (hnpw : npw + 512 ≤ cStackSlack)
    (hwp : (ConLecheX86.F2.Prove.F7.Infer.Entry.wantPutK (ConLecheX86.F2.Prove.F7.KView.withEnv W) npw).Meets 0 (Kraken.Labels.label! "kr_x_put"))
    {ngt : Nat} (hngt : ngt + 512 ≤ cStackSlack)
    (htg : (ConLecheX86.F2.Prove.F7.Infer.Entry.typeGetK (ConLecheX86.F2.Prove.F7.KView.withEnv W) probeT ngt).Meets 0
      (Kraken.Labels.label! "kr_type_get"))
    (hCW : App.ConstWords W probeT)
    (hpT : ∀ (fe : EnvV) (h : Handle) (σ : RState), fe.ovl = [] → probeT fe false h σ = keptTypeH false h σ)
    (hpU : ∀ fe e h σ, probeT fe e h σ = probeU fe e .infer h σ)
    (hself : ∀ n, App.SelfOK K n)
    (f : Nat) (hf1 : 1 ≤ f) (hb : KnotBelow (ConLecheX86.F2.Prove.F7.KView.withEnv W) K (f + 1))
    (hniom : (ConLecheX86.Hand.Prove.F7.InferNioM.inferNioMC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K probeT f).Meets 0
      (Kraken.Labels.label! "infer_nio_m")) :
    (bodyC L W K f).Meets 0 (Kraken.Labels.label! "infer_body") := by
  have hKM : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K f := hb f (Nat.lt_succ_self f)
  have hlq : Simple.LitOkEq W := ConLecheX86.F2.Prove.F7.Infer.Body.LitEq.litOkEq W hwk
  have hret : ∀ y R ra t, RetGoal L W K f y R ra t := fun y R ra t => body_ret L W K hk f y R ra t
  have hmx : ∀ fe x σ, KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) fe x σ →
      σ.maxNatSize = ConLeche.Cached.maxNatSizeDefault :=
    fun fe x σ h => hmax fe x.img x.kept σ h.2.2.2.2
  have hbindG : ∀ (P : Handle) (pw : BitVec 64) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp)
      (ra : Int64) (t : MachineData) (pi : Bool) (ty b : Handle), y.a.f = false → (pi = false → pw.toNat = P) →
      (P = 0 ∨ LiveE y.σ.store P) → Bind.BindGoal L W K P pw f y R ra t pi ty b :=
    fun P pw y R ra t pi ty b => Bind.binders_arm L W K hk hnf hfv hnrr hrr hnrc hrc hnar har hnp hpi hnli hli hns hms hnm hdm hpU hngt htg f
      hKM hcf (hSt f) P pw y R ra t pi ty b
  have hlamW : ∀ P, (lamWC W K P f).Meets 0 (Kraken.Labels.label! "infer_body") := fun P =>
    infer_body_w_meets L W K hk hnf hfv hnrr hrr hnrc hrc hnar har hnp hpi hnli hli hns hms hnm hdm hpU hngt htg f hKM hcf (hSt f) P
  exact body_meets_of_arms hk L W K f hret
    (fun y R ra t u => Simple.sort_arm L W K hk hls hms hnls hns f y R ra t u)
    (fun y R ra t i ty => Simple.fvar_arm L W K hk f y R ra t i ty)
    (ConstB.const_arm hk L W K f hL hef hct)
    (fun y R ra t m => Simple.natlit_arm L W K hk hlo hlq hnlo hH hL hmx f y R ra t m)
    (fun y R ra t sx => Simple.strlit_arm L W K hk hlt hnlt f y R ra t sx)
    (fun y R ra t ty v b => LetIO.let_goal L W K hk f hKM hnin hin y R ra t (hret y R ra t)
      (LetNest.lets_goal L W K hk f hKM hnrr hrr hnrc hrc y R ra t (hret y R ra t)) ty v b)
    (fun y R ra t ty b => LetIO.pi_goal L W K hk f hKM hnf hnin hnli hns hfv hcf (hSt f) hin hli hms
      (fun y R ra t ty b hf => pi_binders L W K fun pw => hbindG 0 pw y R ra t true ty b hf (by simp) (Or.inl rfl)) y R ra t
      (hret y R ra t) ty b)
    (fun y R ra t ty b => lam_goalB L W K hk f y R ra t ty b
      (fun hf => lam0_goal L W K hk f 0 y R ra t ty b hf fun pw hpw =>
        hbindG 0 pw y R ra t false ty b hf (fun _ => hpw) (Or.inl rfl))
      (LetIO.lam_io_goal L W K hk f hKM hnf hnin hnar hnp hfv hcf (hSt f) hin har hpi hret y R ra t ty b))
    (fun y R ra t g a => App.app_goal L W K probeT hk f hf1 hKM hsl hsf (hdarg f hKM) hnrr hrr hnrc hrc hnm hdm (hmiss f) putT hK hT1 hfar
      hniom hlamW hputE hnpt htp hngw hwg hnpw hwp (hLR := hLR) (hdmLv := hdmLv) (hngt := hngt) (htg := htg) (hCW := hCW) (hpT := hpT) (hself := hself f) hret y R ra t (.app g a) ⟨g, a, rfl⟩)
    (fun y R ra t sn i pe => Proj.proj_goal L W K hk f hKM hsl hefp hguard nl (by omega) hilp
      (ProjView.hTy_of_krep W) (ProjView.hPT_of_krep W)
      (Proj.r_ptail L W K hk f hsf nrr (by omega) hrr) (Proj.r_pmiss L W K hk f heft hef) hret
      y R ra t (.proj sn i pe) ⟨sn, i, pe, rfl⟩)

end

end ConLecheX86.F2.Prove.F7.Infer.Body.Top
