import ConLecheX86.F2.Prove.F7.Infer.AppSl
import ConLecheX86.F2.Prove.F7.Infer.AppNm
import ConLecheX86.F2.Prove.F7.Infer.AppLam
import ConLecheX86.Hand.Prove.F7.InferNioMC
import ConLecheX86.F2.Prove.F7.Infer.AppSm
import ConLecheX86.F2.Prove.F7.Infer.AppSend
import ConLecheX86.F2.Prove.F7.Infer.AppSn
import ConLecheX86.F2.Prove.F7.Infer.AppSw
import ConLecheX86.F2.Prove.F7.Infer.AppSio
import ConLecheX86.F2.Prove.F7.Infer.AppEl
import ConLecheX86.F2.Prove.F7.Infer.AppEw
import ConLecheX86.F2.Prove.F7.Infer.AppEs
import ConLecheX86.F2.Prove.F7.Infer.AppApp
import ConLecheX86.F2.Prove.F7.Infer.HeadApp
import ConLecheX86.F2.Prove.F7.Infer.HeadCall
import ConLecheX86.F2.Prove.F7.Infer.HeadRaw
import ConLecheX86.F2.Prove.F7.Infer.HeadMark
import ConLecheX86.F2.Prove.F7.Infer.RawGot
import ConLecheX86.F2.Prove.F7.Infer.RawAsk
import ConLecheX86.F2.Prove.F7.Infer.RawLam
import ConLecheX86.F2.Prove.F7.Infer.RawLv
import ConLecheX86.F2.Prove.F7.Infer.RawSm
import ConLecheX86.F2.Prove.F7.Infer.RawLoop
import ConLecheX86.F2.Prove.F7.Infer.RawEnd
import ConLecheX86.F2.Prove.F7.Infer.RawWhnf
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.Code
import ConLecheX86.F2.Prove.F7.Infer.Frame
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
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.Infer.Body.App
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer

section

variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH) (probeT : EnvV → Bool → Handle → RM (Option Handle))

omit [XHost] in
/-- A run of the model's knot at a term with a kept type. -/
theorem infer_kept {n : Nat} {putT : EnvV → Bool → Handle → Handle → RM Unit}
    (hK : ∀ fe f e d i, (K fe (f + 1) e).infer d i =
      ConLecheX86.Prove.F7.Infer.Entry.slotI (probeT fe e) (putT fe e) (fun i => inferBodyRHF2 L ConLecheX86.F2.Prove.Head.rawF e (K fe f e) fe d i) i)
    (fe : EnvV) (d : Nat) (i r : Handle) (σ : RState) (h1 : 1 ≤ n) (h : probeT fe false i σ = .ok (some r, σ)) : (K fe n false).infer d i σ = .ok (r, σ) := by
  obtain ⟨f, rfl⟩ : ∃ f, n = f + 1 := ⟨n - 1, by omega⟩
  rw [hK]; exact ConLecheX86.Prove.F7.Infer.Entry.slotI_hit h

/-- An end of a cut table whose run another cut table has. -/
theorem region_of_runs {ι : Type} {C : Cuts ι} {post : MachineState → Prop} {i : ι}
    (h : ∀ s m, C.pre i s → C.mem i s m → Runs (Kraken.Labels.label! (C.lab i)) { s with dmem := m } post) : C.Region post i :=
  fun s hp m hm => runs_trans (h s m hp hm) fun _ hst => Runs.done (Or.inl hst)

/-- **The app arm of `infer_body`**, both values of `io`. -/
theorem app_goal {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat) (hn1 : 1 ≤ n)
    (hKM : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
    (hlen : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hfill : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hdarg : (dargC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "infer_darg"))
    {nr : Nat} (hnr : nr + 512 ≤ cStackSlack)
    (hrr : (instRevRangeK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nr).Meets 0 (Kraken.Labels.label! "inst_rev_range_m"))
    {nrc : Nat} (hnrc : nrc + 512 ≤ cStackSlack)
    (hrrc : (instRevRangeCK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nrc).Meets 0 (Kraken.Labels.label! "inst_rev_range_c"))
    {nm : Nat} (hnm : nm + 512 ≤ cStackSlack)
    (hdm : (ConLecheX86.Hand.Prove.F7.DomMatch.domMatchGo0FK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nm).Meets 0 (Kraken.Labels.label! "dom_match_go0"))
    (hmiss : MissStep L K n)
    (putT : EnvV → Bool → Handle → Handle → RM Unit)
    (hK : ∀ fe f e d i, (K fe (f + 1) e).infer d i =
      ConLecheX86.Prove.F7.Infer.Entry.slotI (probeT fe e) (putT fe e) (fun i => inferBodyRHF2 L ConLecheX86.F2.Prove.Head.rawF e (K fe f e) fe d i) i)
    (hT1 : ConLecheX86.F2.Prove.F7.Infer.Entry.T1InlineK (ConLecheX86.F2.Prove.F7.KView.withEnv W) probeT)
    (hfar : (ConLecheX86.F2.Prove.Kept.KrFarX.farC 1536#64 1544#64).Meets 56 (Kraken.Labels.label! "kr_far_t1m"))
    (hniom : (ConLecheX86.Hand.Prove.F7.InferNioM.inferNioMC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K probeT n).Meets 0
      (Kraken.Labels.label! "infer_nio_m"))
    (hlamW : ∀ P, (lamWC W K P n).Meets 0 (Kraken.Labels.label! "infer_body"))
    (hputE : ∀ fe h v σ, putT fe false h v σ = putUMF2 L fe false .infer h v σ)
    {npt : Nat} (hnpt : npt + 512 ≤ cStackSlack)
    (htp : (ConLecheX86.F2.Prove.F7.Infer.Entry.typePutK (ConLecheX86.F2.Prove.F7.KView.withEnv W) putT npt).Meets 0
      (Kraken.Labels.label! "kr_type_put"))
    {ngw : Nat} (hngw : ngw + 512 ≤ cStackSlack)
    (hwg : (ConLecheX86.F2.Prove.F7.Infer.Entry.wantGetK (ConLecheX86.F2.Prove.F7.KView.withEnv W) ngw).Meets 0 (Kraken.Labels.label! "kr_x_get"))
    {npw : Nat} (hnpw : npw + 512 ≤ cStackSlack)
    (hwp : (ConLecheX86.F2.Prove.F7.Infer.Entry.wantPutK (ConLecheX86.F2.Prove.F7.KView.withEnv W) npw).Meets 0 (Kraken.Labels.label! "kr_x_put"))
    (hLR : (ConLecheX86.F2.Prove.F7.InstLr.instLrK (ConLecheX86.F2.Prove.F7.KView.withEnv W)).Meets 0 (Kraken.Labels.label! "inst_lr"))
    (hdmLv : ConLecheX86.F2.Prove.F7.DomMatchLv.dmLvC.Meets 0 (Kraken.Labels.label! "dom_match_lv"))
    {ngt : Nat} (hngt : ngt + 512 ≤ cStackSlack)
    (htg : (ConLecheX86.F2.Prove.F7.Infer.Entry.typeGetK (ConLecheX86.F2.Prove.F7.KView.withEnv W) probeT ngt).Meets 0
      (Kraken.Labels.label! "kr_type_get"))
    (hCW : ConstWords W probeT)
    (hpT : ∀ (fe : EnvV) (h : Handle) (σ : RState), fe.ovl = [] → probeT fe false h σ = keptTypeH false h σ)
    (hself : SelfOK K n)
    (hret : ∀ y R ra t, RetGoal L W K n y R ra t) :
    ∀ y R ra t v, (∃ f a, v = .app f a) → ArmGoal L W K "infer_body__app" n y R ra t v := by
  intro y R ra t v hv s hpre m hmem
  have hold : ∀ i, (cuts L W K probeT n y R ra t v).Region ((bodyC L W K n).Outcome 0 y R ra t) i := by
    intro i
    cases i with
    | sl g => exact r_sl L W K probeT hk n y R ra t v g
    | st g => exact r_st L W K probeT hk n hn1 putT hK hT1 y R ra t v g
    | sw g => exact r_sw L W K probeT hk n hnrc hrrc y R ra t v g
    | swt g ty' => exact r_swt L W K probeT hk n hKM hdarg y R ra t v g ty'
    | sio g => exact r_sio L W K probeT hk n y R ra t v g
    | siow g => exact r_siow L W K probeT hk n hKM hnr hrr y R ra t v g
    | el g => exact r_el L W K probeT hk n hKM hdarg hnr hrr y R ra t v g
    | ew g => exact r_ew L W K probeT hk n hKM hnr hrr y R ra t v g
    | es g => exact r_es L W K probeT hk n hnr hrr y R ra t v g (hret y R ra t)
    | send g => exact r_send L W K probeT hk n hnrc hrrc y R ra t v g (hret y R ra t)
    | sm g ta => exact r_sm L W K probeT hk n hdarg hnrc hrrc hmiss y R ra t v g ta
    | sn g ta => exact r_sn L W K probeT hk n y R ra t v g ta
    | np g a Fr d => exact r_np L W K probeT hk n hn1 putT hK y R ra t v g hfar a Fr d
    | nm g => exact r_nm L W K probeT hk n hT1 y R ra t v g
    | nc g a Fr => exact r_nc L W K probeT hk n hniom y R ra t v g a Fr
    | nl g a Fr => exact r_nl L W K probeT hk n hlamW putT hputE hnpt htp hngw hwg hnpw hwp hdarg hnrc hrrc y R ra t v g a Fr
    | ng g ta => exact r_ng L W K probeT hk n hnm hdm y R ra t v g ta
  have hF : RawFnsOK ConLecheX86.F2.Prove.Head.rawF := ⟨rfl, rfl⟩
  have hlrQ := instLrQ_of hLR
  have hdmK := dmLvK_of (W := W) hdmLv
  have hraw : ∀ hd i, (rcuts L W K ConLecheX86.F2.Prove.Head.rawF (bodyM L K n y.a y.fe y.e) n y R ra t hd).Region ((bodyC L W K n).Outcome 0 y R ra t) i := by
    intro hd i
    cases i with
    | loop g => exact rw_loop L W K _ hk n _ y R ra t hd g
    | lam g => exact rw_lam L W K _ hk n hF hlrQ hdarg hlamW probeT hpT (infer_kept L K probeT hK) hngt htg putT hputE hnpt htp hngw hwg hnpw hwp _ y R ra t hd g
    | nio g => exact rw_nio L W K _ hk n hKM.inferNio _ y R ra t hd g
    | got g ta => exact rw_got L W K _ hk n hF hself hdmK _ y R ra t hd g ta
    | lv g ta => exact rw_lv L W K _ hk n hF hself hdmK _ y R ra t hd g ta
    | bv g ta => exact rw_bv L W K _ hk n hF hself _ y R ra t hd g ta
    | sm g ta => exact rw_sm L W K _ hk n hF hlrQ hdarg _ y R ra t hd g ta
    | next g => exact rw_next L W K _ hk n _ y R ra t hd g
    | fin g => exact r_fin L W K _ hk n hLR rfl y R ra t hd g rfl (hret y R ra t)
    | whnf g => exact r_rwhnf L W K _ hk n hLR rfl y R ra t hd g
    | swt g ty' σ₀ =>
      refine region_of_runs fun q m' hp hm => ?_
      obtain ⟨hR, hf, hi, hax, hl, ty, v0, hv0, hne, hAt, hlr⟩ := hp
      have hA := hAt
      unfold AtWalk at hA
      rw [drop_consD hi] at hA
      refine (cuts L W K probeT n y R ra t v).runs_label hold (.swt g ty') rfl ⟨hR, hf, hi, hax, hl, fun h2 hw => ⟨fun h0 _ _ _ h3 h4 => ?_, fun h0 => ?_⟩⟩ hm
      · refine hA.trans ((spineR_npi _ _ _ _ _ _ _ _ _ hv0 hne hlr h2 hw h0 h3 h4).trans ?_)
        unfold spW
        rw [hf.plain]
        rfl
      · exact hA.trans (spineR_npi_open _ _ _ _ _ _ _ _ _ hv0 hne hlr h2 hw h0)
  have hent : ∀ i, (ecuts L W K probeT n y R ra t v).Region ((bodyC L W K n).Outcome 0 y R ra t) i := by
    intro i
    cases i with
    | app => exact r_app L W K probeT hk n hn1 putT hK hCW y R ra t v hv
    | hc a => exact r_hc L W K probeT hk n hKM y R ra t v a
    | hg g hd tf => exact r_hg L W K probeT hk n y R ra t v g hd tf
    | raw a => exact r_raw L W K probeT hk n y R ra t v a
    | ridl a nm us vs c o j => exact r_ridl L W K probeT hk n y R ra t v a nm us vs c o j
    | rmark a nm us vs c o => exact r_rmark L W K probeT hk n hCW y R ra t v a nm us vs c o
    | sl g => exact region_of_runs fun q m' hp hm => (cuts L W K probeT n y R ra t v).runs_label hold (.sl g) rfl hp hm
    | el g => exact region_of_runs fun q m' hp hm => (cuts L W K probeT n y R ra t v).runs_label hold (.el g) rfl hp hm
    | sio g => exact region_of_runs fun q m' hp hm => (cuts L W K probeT n y R ra t v).runs_label hold (.sio g) rfl hp hm
    | rl g hd =>
      refine region_of_runs fun q m' hp hm => ?_
      obtain ⟨hR, hM⟩ := hp
      exact (rcuts L W K _ _ n y R ra t hd).runs_label (hraw hd) (.loop g) rfl
        ⟨⟨hR.regs, hR.full, hR.plain, hR.head, hR.bound, hR.args0, hR.range⟩, hM⟩ hm
  exact (ecuts L W K probeT n y R ra t v).runs_label hent .app rfl hpre hmem

end

end ConLecheX86.F2.Prove.F7.Infer.Body.App
