import ConLecheX86.F2.Prove.F7.Infer.AppSl
import ConLecheX86.F2.Prove.F7.Infer.AppNm
import ConLecheX86.F2.Prove.F7.Infer.AppLam
import ConLecheX86.Hand.Prove.F7.InferNioMC
import ConLecheX86.F2.Prove.F7.Infer.AppSm
import ConLecheX86.F2.Prove.F7.Infer.AppSn
import ConLecheX86.F2.Prove.F7.Infer.AppSw
import ConLecheX86.F2.Prove.F7.Infer.AppSio
import ConLecheX86.F2.Prove.F7.Infer.AppApp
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

/-- **The app arm of `infer_body`**, both values of `io`. -/
theorem app_goal {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    (hKM : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
    (hlen : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hfill : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hdarg : (dargC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "infer_darg"))
    {nr : Nat} (hnr : nr + 512 ≤ cStackSlack)
    (hrr : (instRevRangeK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nr).Meets 0 (Kraken.Labels.label! "inst_rev_range_m"))
    {nm : Nat} (hnm : nm + 512 ≤ cStackSlack)
    (hdm : (domMatchGoK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nm).Meets 0 (Kraken.Labels.label! "dom_match_go0"))
    (hmiss : MissStep L K n)
    (putT : EnvV → Bool → Handle → Handle → RM Unit)
    (hK : ∀ fe f e d i, (K fe (f + 1) e).infer d i =
      ConLecheX86.Prove.F7.Infer.Entry.slotI (probeT fe e) (putT fe e) (fun i => inferBodyWHF2 L e (K fe f e) fe d i) i)
    (hT1 : ConLecheX86.F2.Prove.F7.Infer.Entry.T1InlineK (ConLecheX86.F2.Prove.F7.KView.withEnv W) probeT)
    (hniom : (ConLecheX86.Hand.Prove.F7.InferNioM.inferNioMC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K probeT n).Meets 0
      (Kraken.Labels.label! "infer_nio_m"))
    (hlamW : ∀ P, (lamWC W K P n).Meets 0 (Kraken.Labels.label! "infer_body"))
    (hputE : ∀ fe h v σ, putT fe false h v σ = putUMF2 L fe false .infer h v σ)
    {npt : Nat} (hnpt : npt + 512 ≤ cStackSlack)
    (htp : (ConLecheX86.F2.Prove.F7.Infer.Entry.typePutK (ConLecheX86.F2.Prove.F7.KView.withEnv W) putT npt).Meets 0
      (Kraken.Labels.label! "kr_type_put"))
    (hret : ∀ y R ra t, RetGoal L W K n y R ra t) :
    ∀ y R ra t v, (∃ f a, v = .app f a) → ArmGoal L W K "infer_body__app" n y R ra t v := by
  intro y R ra t v hv s hpre m hmem
  have hreg : ∀ i, (cuts L W K probeT n y R ra t v).Region ((bodyC L W K n).Outcome 0 y R ra t) i := by
    intro i
    cases i with
    | app => exact r_app L W K probeT hk n hKM hlen hfill y R ra t v hv
    | sl g => exact r_sl L W K probeT hk n y R ra t v g
    | st g => exact r_st L W K probeT hk n putT hK hT1 hKM y R ra t v g
    | sw g => exact r_sw L W K probeT hk n hKM hdarg hnr hrr y R ra t v g
    | sio g => exact r_sio L W K probeT hk n y R ra t v g
    | siow g => exact r_siow L W K probeT hk n hKM hnr hrr y R ra t v g
    | send g => exact r_send L W K probeT hk n hnr hrr y R ra t v g (hret y R ra t)
    | sm g ta => exact r_sm L W K probeT hk n hdarg hnr hrr hmiss y R ra t v g ta
    | sn g ta => exact r_sn L W K probeT hk n y R ra t v g ta
    | np g a Fr d => exact r_np L W K probeT hk n putT hK y R ra t v g a Fr d
    | nm g a Fr => exact r_nm L W K probeT hk n y R ra t v g a Fr
    | nc g a Fr => exact r_nc L W K probeT hk n hniom y R ra t v g a Fr
    | nl g a Fr => exact r_nl L W K probeT hk n hlamW putT hputE hnpt htp hdarg hnr hrr y R ra t v g a Fr
    | ng g ta => exact r_ng L W K probeT hk n hnm hdm y R ra t v g ta
  exact (cuts L W K probeT n y R ra t v).runs_label hreg .app rfl hpre hmem

end

end ConLecheX86.F2.Prove.F7.Infer.Body.App
