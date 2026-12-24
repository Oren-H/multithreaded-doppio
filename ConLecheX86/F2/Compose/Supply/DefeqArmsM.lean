import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.FieldsF7
import ConLecheX86.F2.Compose.Bridge.KnotArmsM
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Compose.Bridge.LitKnotM
import ConLecheX86.F2.Compose.Bridge.PinLaws
import ConLecheX86.F2.Compose.Bridge.LvlEquivK
import ConLecheX86.F2.Compose.BridgeF7
import ConLecheX86.F2.Prove.F7.QuickDefeqMeets2
import ConLecheX86.F2.Prove.F7.DefeqStated
import ConLecheX86.F2.Prove.F7.Binders
import ConLecheX86.F2.Prove.F7.OffsetMeets2
import ConLecheX86.F2.Prove.F7.Offset
import ConLecheX86.F2.Prove.F7.Spine
import ConLecheX86.F2.Prove.F7.Step
import ConLecheX86.F2.Prove.F7.LazyMeets
import ConLecheX86.F2.Prove.F7.RnViewM
import ConLecheX86.F2.Prove.F7.ProjPairMeets2
import ConLecheX86.F2.Prove.F7.PairText
import ConLecheX86.F2.Prove.F7.LoopC
import ConLecheX86.F2.Prove.F7.KnotWc
import ConLecheX86.F2.Prove.F7.ProjFieldDef
import ConLecheX86.F2.Prove.F7.UnfoldDefBase
import ConLecheX86.F2.Prove.F5.MkAppNKUnfold
import ConLecheX86.F2.Prove.F7.LitOk
import ConLecheX86.F2.Prove.F7.SlcLink
import ConLecheX86.F2.Prove.F7.ReduceNatC
import ConLecheX86.F2.Prove.F7.ReduceNatTop
import ConLecheX86.F2.Prove.F7.ByteLitC
import ConLecheX86.F2.Prove.Env.EnvFindX
import ConLecheX86.F2.Prove.F7.G7aEtaSpec
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.F7.CtxK
import ConLecheX86.F2.Prove.F7.ProjPairMeets2Text
import ConLecheX86.F2.Prove.F7.OffsetMeets2Text
import ConLecheX86.F2.Prove.F7.SpineText
import ConLecheX86.F2.Prove.F7.DefeqStatedText
import ConLecheX86.F2.Prove.F7.QuickDefeqMeets2Text
import ConLecheX86.F2.Prove.F7.LitOkText
import ConLecheX86.F2.Prove.F7.DqLastC

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full)
open ConLecheX86.F2.Prove.View (WholeLaws)

namespace ConLecheX86.F2.Compose

open ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

variable [XHost] (K : EnvV → Nat → Bool → KnotH) (UW : ConLecheX86.F2.Prove.F7.Loop.UnfoldM)

/-- **The arms that `defeq_lazy` calls, at rank `n`, at the knot's view over the map `M`**, for the knot `K` and the unfolding `UW`. -/
def DefeqArmsAt {L2 : Lim2} (M : LMap) (L : WholeLaws L2) (n : Nat) : Prop :=
  (ConLecheX86.F2.Prove.F7.Arm.quickC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L) K n).Meets 0 (Kraken.Labels.label! "quick_defeq") ∧
  (ConLecheX86.F2.Prove.F7.Loop.lazyLC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L) K UW n).Meets 0 (Kraken.Labels.label! "lazy_delta") ∧
  (ConLecheX86.F2.Prove.F7.Loop.pairUC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L) K UW n).Meets 0 (Kraken.Labels.label! "defeq_proj_pair") ∧
  (armC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L) K M3c.defeqStuckHF2 n).Meets 0 (Kraken.Labels.label! "defeq_stuck") ∧
  (ConLecheX86.F2.Prove.F7.V13.quickNeC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L) K n).Meets 0 (Kraken.Labels.label! "quick_defeq_ne") ∧
  (armC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L) K M3c.stuckIrrelHF2 n).Meets 0 (Kraken.Labels.label! "stuck_irrel") ∧
  ∀ fe f e d a σ, (K fe (f + 1) e).defeq d a a σ = .ok (true, σ)

omit K UW in
/-- **The same at the knot of the composition**, `KnotWc.Km L2` with its unfolding `KnotWc.UWm L2`. -/
abbrev DefeqArmsOutM {L2 : Lim2} (M : LMap) (L : WholeLaws L2) (n : Nat) : Prop :=
  DefeqArmsAt (ConLecheX86.F2.Prove.F7.KnotWc.Km L2) (ConLecheX86.F2.Prove.Head.UWm L2) M L n

def BodyBelow {L2 : Lim2} (M : LMap) (L : WholeLaws L2) (n : Nat) : Prop :=
  ∀ f, n = f + 1 → 1 ≤ f → (ConLecheX86.F2.Prove.F7.V13.armNeC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L) K (ConLecheX86.F2.Prove.F7.DefeqStated.bodyU UW) f).Meets 0
    (Kraken.Labels.label! "defeq_body")

omit K UW in
abbrev BodyBelowM {L2 : Lim2} (M : LMap) (L : WholeLaws L2) (n : Nat) : Prop :=
  BodyBelow (ConLecheX86.F2.Prove.F7.KnotWc.Km L2) (ConLecheX86.F2.Prove.Head.UWm L2) M L n

end ConLecheX86.F2.Compose

namespace ConLecheX86.F2.Compose.Supply.DefeqArmsM

open ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Compose (Views F7Shared DefeqArmsAt)
open ConLecheX86.F2.Compose.Bridge.KnotArmsM (KV)

variable [XHost] (K : EnvV → Nat → Bool → KnotH) (UW : ConLecheX86.F2.Prove.F7.Loop.UnfoldM)

theorem litOkK_wholeM (M : LMap) {L2 : Lim2} (L : WholeLaws L2) {klo : Nat}
    (hklo : XInfixAt ConLecheX86.Text.Version37.fn.lit_ok klo)
    (hfd : ConLecheX86.F2.Prove.Env.envFindX.Meets 0 (Kraken.Labels.label! "env_find"))
    {nd : Nat} (hnd : 16 ≤ nd) :
    (ConLecheX86.F2.Prove.F7.litOkK (KV M L) nd).Meets 0 (Kraken.Labels.label! "lit_ok") :=
  ConLecheX86.F2.Compose.Bridge.LitKnotM.litOkK_of_litOkCM M L
    (fun hwf hd => ConLecheX86.F2.Prove.F7.Slc.nameH_hit' hwf hd)
    (ConLecheX86.F2.Compose.Bridge.LitKnotM.litBasisWk_of_keptOKWM M)
    (ConLecheX86.F2.Prove.F7.LitOk.lit_ok_meetsC hklo hfd) hnd

/-- `quick_defeq` at `KV M L`. -/
theorem quick_defeq_fieldM (M : LMap) {L2 : Lim2} (L : WholeLaws L2) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.quick_defeq k)
    (hlvl : (ConLecheX86.F2.Prove.Lvl.Equiv.equivK (KV M L) fuelTop).Meets 0 (Kraken.Labels.label! "lvl_equiv"))
    (n : Nat)
    (hb : (ConLecheX86.F2.Prove.F7.Arm.bindersC (KV M L) K n).Meets 0 (Kraken.Labels.label! "defeq_binders")) :
    (ConLecheX86.F2.Prove.F7.Arm.quickC (KV M L) K n).Meets 0 (Kraken.Labels.label! "quick_defeq") :=
  ConLecheX86.F2.Prove.F7.QuickDefeq.quick_defeq_meets (KV M L) K hk ⟨hlvl, hb⟩

/-- `quick_defeq_ne` at `KV M L`, for two different handles: the callees are `quick_defeq`'s. -/
theorem quick_defeq_ne_fieldM (M : LMap) {L2 : Lim2} (L : WholeLaws L2) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.quick_defeq k)
    (hlvl : (ConLecheX86.F2.Prove.Lvl.Equiv.equivK (KV M L) fuelTop).Meets 0 (Kraken.Labels.label! "lvl_equiv"))
    (n : Nat)
    (hb : (ConLecheX86.F2.Prove.F7.Arm.bindersC (KV M L) K n).Meets 0 (Kraken.Labels.label! "defeq_binders")) :
    (ConLecheX86.F2.Prove.F7.V13.quickNeC (KV M L) K n).Meets 0 (Kraken.Labels.label! "quick_defeq_ne") :=
  ConLecheX86.F2.Prove.F7.DefeqStated.quick_defeq_ne_meets (KV M L) K hk ⟨hlvl, hb⟩

theorem defeq_binders_fieldM (M : LMap) {L2 : Lim2} (L : WholeLaws L2)
    (defeq_binders_meets : ∀ (V : ConLecheX86.F2.Prove.F7.KView) (K' : EnvV → Nat → Bool → KnotH) {k : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.defeq_binders k → ∀ {n : Nat}, ConLecheX86.F2.Prove.F7.Binders.Callees V K' n →
      (ConLecheX86.F2.Prove.F7.Arm.bindersC V K' n).Meets 0 (Kraken.Labels.label! "defeq_binders"))
    {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.defeq_binders k)
    (oB : (F2.Prove.F7.instRevRangeCK (KV M L) Binders.calleeNeed).Meets 0
        (Kraken.Labels.label! "inst_rev_range_c") ∧
      (ConLecheX86.F2.Prove.F7.ctxOpenC (KV M L) Binders.calleeNeed).Meets 0 (Kraken.Labels.label! "ctx_open") ∧
      ConLecheX86.F2.Prove.F7.CtxFree (KV M L))
    (n : Nat) (hK : KnotMeets (KV M L) K n) :
    (ConLecheX86.F2.Prove.F7.Arm.bindersC (KV M L) K n).Meets 0 (Kraken.Labels.label! "defeq_binders") :=
  defeq_binders_meets (KV M L) K hk ⟨oB.1, oB.2.1, hK, oB.2.2⟩

theorem defeq_offset_fieldM (M : LMap) {L2 : Lim2} (L : WholeLaws L2) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.defeq_offset k)
    (oO : ConLecheX86.F2.Prove.F7.Arm.HSlots (KV M L) ∧
      ∃ nd : Nat, nd + 32 ≤ cStackSlack ∧
        (Offset.natPredC (KV M L) nd).Meets 0 (Kraken.Labels.label! "nat_pred"))
    (n : Nat) (hK : KnotMeets (KV M L) K n) :
    (ConLecheX86.F2.Prove.F7.Arm.offsetC (KV M L) K n).Meets 0 (Kraken.Labels.label! "defeq_offset") := by
  obtain ⟨hS, _, hnd, hnp⟩ := oO
  exact ConLecheX86.F2.Prove.F7.Offset.defeq_offset_meets (KV M L) K hk hS hK hnd hnp

theorem defeq_spine_fieldM (M : LMap) {L2 : Lim2} (L : WholeLaws L2) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.defeq_spine k)
    (oS : (F2.Prove.Lvl.Equiv.equivListK (KV M L) fuelTop).Meets 0 (Kraken.Labels.label! "lvl_equiv_list"))
    (hrefl : ∀ fe f e d a σ, (K fe (f + 1) e).defeq d a a σ = .ok (true, σ))
    (n : Nat) (hK : KnotMeets (KV M L) K n) :
    (ConLecheX86.F2.Prove.F7.Arm.spineC (KV M L) K n).Meets 0 (Kraken.Labels.label! "defeq_spine") :=
  ConLecheX86.F2.Prove.F7.Spine.defeq_spine_meets (KV M L) K hk hK hrefl oS

/-- `lazy_delta_step` at `KV M L` (`Step.lazy_delta_step_meets` at the bare view over the map, whose `withEnv` is `KV M L`). Its text calls `unfold_whnf_c`
without a limit (`huwl`: `Loop.uwlC`, whose arguments have the model's unfoldable-head fact). -/
theorem lazy_delta_step_fieldM (M : LMap) {L2 : Lim2} (L : WholeLaws L2) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.lazy_delta_step k)
    (hfd : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (nu n : Nat) (hnu : nu + 112 ≤ cStackSlack)
    (hK : (F2.Prove.F7.whnfCoreC (KV M L) K n).Meets 0 (Kraken.Labels.label! "whnf_core"))
    (hs : (ConLecheX86.F2.Prove.F7.Arm.spineC (KV M L) K n).Meets 0 (Kraken.Labels.label! "defeq_spine"))
    (hq : (ConLecheX86.F2.Prove.F7.Arm.quickC (KV M L) K n).Meets 0 (Kraken.Labels.label! "quick_defeq"))
    (huwl : (ConLecheX86.F2.Prove.F7.Loop.uwlC (KV M L) K UW n nu).Meets 0
      (Kraken.Labels.label! "unfold_whnf_c"))
    (hsx : (ConLecheX86.F2.Prove.F7.strExpK (KV M L) 65536).Meets 0 (Kraken.Labels.label! "str_of_list_expand")) :
    (ConLecheX86.F2.Prove.F7.Loop.stepUC (KV M L) K UW n).Meets 0 (Kraken.Labels.label! "lazy_delta_step") :=
  ConLecheX86.F2.Prove.F7.Step.lazy_delta_step_meets K UW (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) hk
    hnu ⟨hK, hs, hq, hfd, huwl, 65536, by simp only [cStackSlack]; lia, hsx⟩

/-- `lazy_delta` at `KV M L`: its text makes `lazy_delta_step`'s steps itself, so it takes the step's own callees (as
`lazy_delta_step_fieldM`) in place of the step's contract. -/
theorem lazy_delta_ofM (M : LMap) {L2 : Lim2} (L : WholeLaws L2) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.lazy_delta k)
    (n : Nat) (hK : (F2.Prove.F7.defeqC (KV M L) K n).Meets 0 (Kraken.Labels.label! "defeq"))
    (hoff : (ConLecheX86.F2.Prove.F7.Arm.offsetC (KV M L) K n).Meets 0 (Kraken.Labels.label! "defeq_offset"))
    (hrn : (ConLecheX86.F2.Prove.F7.Whnf.rnC (KV M L) K 0 n).Meets 0 (Kraken.Labels.label! "reduce_nat"))
    (hfd : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (nu : Nat) (hnu : nu + 112 ≤ cStackSlack)
    (hKw : (F2.Prove.F7.whnfCoreC (KV M L) K n).Meets 0 (Kraken.Labels.label! "whnf_core"))
    (hs : (ConLecheX86.F2.Prove.F7.Arm.spineC (KV M L) K n).Meets 0 (Kraken.Labels.label! "defeq_spine"))
    (hq : (ConLecheX86.F2.Prove.F7.Arm.quickC (KV M L) K n).Meets 0 (Kraken.Labels.label! "quick_defeq"))
    (huwl : (ConLecheX86.F2.Prove.F7.Loop.uwlC (KV M L) K UW n nu).Meets 0
      (Kraken.Labels.label! "unfold_whnf_c"))
    (hsx : (ConLecheX86.F2.Prove.F7.strExpK (KV M L) 65536).Meets 0 (Kraken.Labels.label! "str_of_list_expand"))
    (hfield : (ConLecheX86.F2.Prove.F7.ProjField.fieldC (KV M L) K n).Meets 0 (Kraken.Labels.label! "proj_field"))
    (hS : ConLecheX86.F2.Prove.F7.Arm.HSlots (KV M L)) :
    (ConLecheX86.F2.Prove.F7.Loop.lazyLC (KV M L) K UW n).Meets 0 (Kraken.Labels.label! "lazy_delta") :=
  ConLecheX86.F2.Prove.F7.Lazy.lazy_delta_meets K UW (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) hk hnu
    ⟨hK, hoff, hrn, ⟨hKw, hs, hq, hfd, huwl, hfield, 65536, by simp only [cStackSlack]; lia, hsx⟩⟩ hS
    (ConLecheX86.F2.Prove.F7.ReduceNat.ViewFlagsM.rnView_of_whole M L)

/-- `lazy_delta_proj` at `KV M L`. -/
theorem lazy_delta_proj_ofM (M : LMap) {L2 : Lim2} (L : WholeLaws L2) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.lazy_delta_proj k)
    (n : Nat) (hD : (F2.Prove.F7.defeqC (KV M L) K n).Meets 0 (Kraken.Labels.label! "defeq"))
    (hst : (ConLecheX86.F2.Prove.F7.Loop.stepUC (KV M L) K UW n).Meets 0 (Kraken.Labels.label! "lazy_delta_step"))
    (hrp : (ConLecheX86.F2.Prove.F7.rpC (KV M L) K n).Meets 0 (Kraken.Labels.label! "reduce_proj")) :
    (ConLecheX86.F2.Prove.F7.Loop.projUC (KV M L) K UW n).Meets 0 (Kraken.Labels.label! "lazy_delta_proj") :=
  ConLecheX86.F2.Prove.F7.ProjPair.lazy_delta_proj_meets (KV M L) K UW hk hst
    (ConLecheX86.F2.Compose.BridgeF7.projPair_rp_of_rp hrp) hD

/-- `defeq_proj_pair` at `KV M L`. -/
theorem defeq_proj_pair_ofM (M : LMap) {L2 : Lim2} (L : WholeLaws L2) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.defeq_proj_pair k)
    (n : Nat)
    (hproj : (ConLecheX86.F2.Prove.F7.Loop.projUC (KV M L) K UW n).Meets 0 (Kraken.Labels.label! "lazy_delta_proj")) :
    (ConLecheX86.F2.Prove.F7.Loop.pairUC (KV M L) K UW n).Meets 0 (Kraken.Labels.label! "defeq_proj_pair") :=
  ConLecheX86.F2.Prove.F7.ProjPair.defeq_proj_pair_meets (KV M L) K UW hk hproj

theorem defeqArmsOut_of_fieldsM (M : LMap) {L2 : Lim2} (L : WholeLaws L2) {code ro : Program}
    (f_si : ∀ [ConLecheX86.Compose.HostOf code ro] {k : Nat} (n : Nat),
      XInfixAt ConLecheX86.Text.Version37.fn.stuck_irrel k →
      KnotBelow (KV M L) K (n + 1) →
      (armC (KV M L) K ConLecheX86.Model.M3c.stuckIrrelHF2 n).Meets 0
        (Kraken.Labels.label! "stuck_irrel"))
    (f_ec : ∀ [ConLecheX86.Compose.HostOf code ro] {k : Nat} (n : Nat),
      XInfixAt ConLecheX86.Text.Version37.fn.eta_cert k → KnotMeets (KV M L) K n →
      (etaCertC (KV M L) K n).Meets 0 (Kraken.Labels.label! "eta_cert"))
    (f_lv : ∀ [ConLecheX86.Compose.HostOf code ro] {k : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.lvl_equiv k →
      ∀ m : Nat, (lvlEquivC (KV M L) m).Meets 0 (Kraken.Labels.label! "lvl_equiv"))
    (f_ll : ∀ [ConLecheX86.Compose.HostOf code ro] {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.lvl_equiv_list k →
      ∀ m : Nat, (F2.Prove.Lvl.Equiv.equivListK (KV M L) m).Meets 0
        (Kraken.Labels.label! "lvl_equiv_list"))
    [ConLecheX86.Compose.HostOf code ro]
    {kq kl kp kb kst ks klp ko kds ksi kec kle klv klo kdl : Nat}
    (hkq : XInfixAt ConLecheX86.Text.Version37.fn.quick_defeq kq)
    (hkl : XInfixAt ConLecheX86.Text.Version37.fn.lazy_delta kl)
    (hkp : XInfixAt ConLecheX86.Text.Version37.fn.defeq_proj_pair kp)
    (hkb : XInfixAt ConLecheX86.Text.Version37.fn.defeq_binders kb)
    (hkst : XInfixAt ConLecheX86.Text.Version37.fn.lazy_delta_step kst)
    (hks : XInfixAt ConLecheX86.Text.Version37.fn.defeq_spine ks)
    (hklp : XInfixAt ConLecheX86.Text.F2.fn.lazy_delta_proj klp)
    (hko : XInfixAt ConLecheX86.Text.Version37.fn.defeq_offset ko)
    (hkdl : XInfixAt ConLecheX86.Text.Version37.fn.defeq_list kdl)
    (hkds : XInfixAt ConLecheX86.Text.Version37.fn.defeq_stuck kds)
    (hksi : XInfixAt ConLecheX86.Text.Version37.fn.stuck_irrel ksi)
    (hkec : XInfixAt ConLecheX86.Text.Version37.fn.eta_cert kec)
    (hkle : XInfixAt ConLecheX86.Text.F2.fn.lvl_equiv_list kle)
    (hklv : XInfixAt ConLecheX86.Text.Version37.fn.lvl_equiv klv)
    (hklo : XInfixAt ConLecheX86.Text.Version37.fn.lit_ok klo)
    (oB : (F2.Prove.F7.instRevRangeCK (KV M L) Binders.calleeNeed).Meets 0
        (Kraken.Labels.label! "inst_rev_range_c") ∧
      (ConLecheX86.F2.Prove.F7.ctxOpenC (KV M L) Binders.calleeNeed).Meets 0 (Kraken.Labels.label! "ctx_open") ∧
      ConLecheX86.F2.Prove.F7.CtxFree (KV M L))
    (oO : ConLecheX86.F2.Prove.F7.Arm.HSlots (KV M L) ∧
      ∃ nd : Nat, nd + 32 ≤ cStackSlack ∧
        (Offset.natPredC (KV M L) nd).Meets 0 (Kraken.Labels.label! "nat_pred"))
    (oS : (F2.Prove.Lvl.Equiv.equivListK (KV M L) fuelTop).Meets 0 (Kraken.Labels.label! "lvl_equiv_list"))
    (sh : F7Shared)
    (hfd : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (n : Nat) (hKB : KnotBelow (KV M L) K (n + 1))
    (hrn : (ConLecheX86.F2.Prove.F7.Whnf.rnC (KV M L) K 0 n).Meets 0 (Kraken.Labels.label! "reduce_nat"))
    (huwl : (ConLecheX86.F2.Prove.F7.Loop.uwlC (KV M L) K UW n 4096).Meets 0
      (Kraken.Labels.label! "unfold_whnf_c"))
    (hrp : (ConLecheX86.F2.Prove.F7.rpC (KV M L) K n).Meets 0 (Kraken.Labels.label! "reduce_proj"))
    (hsx : (ConLecheX86.F2.Prove.F7.strExpK (KV M L) 65536).Meets 0 (Kraken.Labels.label! "str_of_list_expand"))
    (hfield : (ConLecheX86.F2.Prove.F7.ProjField.fieldC (KV M L) K n).Meets 0 (Kraken.Labels.label! "proj_field"))
    (hrefl : ∀ fe f e d a σ, (K fe (f + 1) e).defeq d a a σ = .ok (true, σ))
    (hlast : (ConLecheX86.F2.Prove.F7.DqLast.lastC (KV M L) K n).Meets 0 (Kraken.Labels.label! "dq_last"))
    (defeq_binders_meets : ∀ (V : ConLecheX86.F2.Prove.F7.KView) (K' : EnvV → Nat → Bool → KnotH) {k : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.defeq_binders k → ∀ {n : Nat}, ConLecheX86.F2.Prove.F7.Binders.Callees V K' n →
      (ConLecheX86.F2.Prove.F7.Arm.bindersC V K' n).Meets 0 (Kraken.Labels.label! "defeq_binders"))
    (defeq_stuck_meets_final : ∀ (V : ConLecheX86.F2.Prove.F7.KView) (K' : EnvV → Nat → Bool → KnotH) {k : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.defeq_stuck k → ∀ (n : Nat), KnotMeets V K' n →
      (ConLecheX86.F2.Prove.F7.DqLast.lastC V K' n).Meets 0 (Kraken.Labels.label! "dq_last") →
      (armC V K' M3c.stuckIrrelHF2 n).Meets 0 (Kraken.Labels.label! "stuck_irrel") →
      (etaCertC V K' n).Meets 0 (Kraken.Labels.label! "eta_cert") →
      (∀ fe f e d a σ, (K' fe (f + 1) e).defeq d a a σ = .ok (true, σ)) →
      (F2.Prove.Lvl.Equiv.equivListK V n).Meets 0 (Kraken.Labels.label! "lvl_equiv_list") →
      F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len") →
      (armC V K' M3c.defeqStuckHF2 n).Meets 0 (Kraken.Labels.label! "defeq_stuck")) :
    DefeqArmsAt K UW M L n := by
  have hK : KnotMeets (KV M L) K n := hKB n (Nat.lt_succ_self n)
  have hlvl := ConLecheX86.F2.Compose.Bridge.equivK_of_lvlEquivC (f_lv hklv fuelTop)
  have hbd := defeq_binders_fieldM K M L defeq_binders_meets hkb oB n hK
  have hq := quick_defeq_fieldM K M L hkq hlvl n hbd
  have hstep := lazy_delta_step_fieldM K UW M L hkst hfd 4096 n
    (by simp only [cStackSlack]; lia) hK.whnfCore (defeq_spine_fieldM K M L hks oS hrefl n hK) hq huwl hsx
  exact ⟨hq,
    lazy_delta_ofM K UW M L hkl n hK.defeq (defeq_offset_fieldM K M L hko oO n hK) hrn hfd 4096
      (by simp only [cStackSlack]; lia) hK.whnfCore (defeq_spine_fieldM K M L hks oS hrefl n hK) hq huwl hsx hfield oO.1,
    defeq_proj_pair_ofM K UW M L hkp n (lazy_delta_proj_ofM K UW M L hklp n hK.defeq hstep hrp),
    defeq_stuck_meets_final (KV M L) K hkds n hK hlast
      (f_si n hksi hKB) (f_ec n hkec hK)
      hrefl
      (f_ll hkle n)
      sh.spineLen,
    quick_defeq_ne_fieldM K M L hkq hlvl n hbd, f_si n hksi hKB, hrefl⟩

theorem reduceNat_atM (M : LMap) {L2 : Lim2} (L : WholeLaws L2) {kr : Nat}
    (reduce_nat_meets : ∀ (V : ConLecheX86.F2.Prove.F7.KView) (K' : EnvV → Nat → Bool → KnotH),
      ConLecheX86.F2.Prove.F7.ReduceNat.Statement V K')
    (hkr : XInfixAt ConLecheX86.Text.Version37.fn.reduce_nat kr)
    (oR : ConLecheX86.F2.Prove.F7.ReduceNat.RnView (KV M L) ∧
      ∃ nd : Nat, nd ≤ 65536 ∧
        (ConLecheX86.F2.Prove.F7.ReduceNat.litNatK (KV M L) nd).Meets 0 (Kraken.Labels.label! "lit_ok") ∧
        (ConLecheX86.F2.Prove.F7.ReduceNat.succK (KV M L) nd).Meets 0 (Kraken.Labels.label! "nat_succ") ∧
        (ConLecheX86.F2.Prove.F7.ReduceNat.binopK (KV M L) nd).Meets 0 (Kraken.Labels.label! "nat_binop") ∧
        (mkNatLitK (KV M L) nd).Meets 0 (Kraken.Labels.label! "st_mk_natlit"))
    (n : Nat) (hKB : KnotBelow (KV M L) K (n + 1))
    (hrb : (ConLecheX86.F2.Prove.F7.reduceByteC (KV M L) K n).Meets 0 (Kraken.Labels.label! "reduce_byte")) :
    (ConLecheX86.F2.Prove.F7.Whnf.rnC (KV M L) K 0 n).Meets 0 (Kraken.Labels.label! "reduce_nat") := by
  obtain ⟨hV, nd, hnd, hLit, hSucc, hBin, hMk⟩ := oR
  exact reduce_nat_meets (KV M L) K (ConLecheX86.F2.Prove.F7.ReduceNat.code_eq_text ▸ hkr) hV nd hnd
    hLit hSucc hBin hMk n hKB hrb

/-- **`DefeqArmsAt K UW M L n` with `reduce_nat` closed.** `_hku`, `_oU` and `hkdl` (the inputs of `unfold_def` and the placement of `defeq_list`) are not
used by the chain. -/
theorem defeqArmsOut_of_below_fieldsM (M : LMap) {L2 : Lim2} (L : WholeLaws L2) {code ro : Program}
    (f_si : ∀ [ConLecheX86.Compose.HostOf code ro] {k : Nat} (n : Nat),
      XInfixAt ConLecheX86.Text.Version37.fn.stuck_irrel k →
      KnotBelow (KV M L) K (n + 1) →
      (armC (KV M L) K ConLecheX86.Model.M3c.stuckIrrelHF2 n).Meets 0
        (Kraken.Labels.label! "stuck_irrel"))
    (f_ec : ∀ [ConLecheX86.Compose.HostOf code ro] {k : Nat} (n : Nat),
      XInfixAt ConLecheX86.Text.Version37.fn.eta_cert k → KnotMeets (KV M L) K n →
      (etaCertC (KV M L) K n).Meets 0 (Kraken.Labels.label! "eta_cert"))
    (f_lv : ∀ [ConLecheX86.Compose.HostOf code ro] {k : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.lvl_equiv k →
      ∀ m : Nat, (lvlEquivC (KV M L) m).Meets 0 (Kraken.Labels.label! "lvl_equiv"))
    (f_ll : ∀ [ConLecheX86.Compose.HostOf code ro] {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.lvl_equiv_list k →
      ∀ m : Nat, (F2.Prove.Lvl.Equiv.equivListK (KV M L) m).Meets 0
        (Kraken.Labels.label! "lvl_equiv_list"))
    [ConLecheX86.Compose.HostOf code ro]
    {kq kl kp kb kst ks klp ko kds ksi kec kle klv klo kdl kr ku : Nat}
    (hkq : XInfixAt ConLecheX86.Text.Version37.fn.quick_defeq kq)
    (hkl : XInfixAt ConLecheX86.Text.Version37.fn.lazy_delta kl)
    (hkp : XInfixAt ConLecheX86.Text.Version37.fn.defeq_proj_pair kp)
    (hkb : XInfixAt ConLecheX86.Text.Version37.fn.defeq_binders kb)
    (hkst : XInfixAt ConLecheX86.Text.Version37.fn.lazy_delta_step kst)
    (hks : XInfixAt ConLecheX86.Text.Version37.fn.defeq_spine ks)
    (hklp : XInfixAt ConLecheX86.Text.F2.fn.lazy_delta_proj klp)
    (hko : XInfixAt ConLecheX86.Text.Version37.fn.defeq_offset ko)
    (hkdl : XInfixAt ConLecheX86.Text.Version37.fn.defeq_list kdl)
    (hkds : XInfixAt ConLecheX86.Text.Version37.fn.defeq_stuck kds)
    (hksi : XInfixAt ConLecheX86.Text.Version37.fn.stuck_irrel ksi)
    (hkec : XInfixAt ConLecheX86.Text.Version37.fn.eta_cert kec)
    (hkle : XInfixAt ConLecheX86.Text.F2.fn.lvl_equiv_list kle)
    (hklv : XInfixAt ConLecheX86.Text.Version37.fn.lvl_equiv klv)
    (hklo : XInfixAt ConLecheX86.Text.Version37.fn.lit_ok klo)
    (hkr : XInfixAt ConLecheX86.Text.Version37.fn.reduce_nat kr)
    (_hku : XInfixAt ConLecheX86.Text.Version37.fn.unfold_def ku)
    (oB : (F2.Prove.F7.instRevRangeCK (KV M L) Binders.calleeNeed).Meets 0
        (Kraken.Labels.label! "inst_rev_range_c") ∧
      (ConLecheX86.F2.Prove.F7.ctxOpenC (KV M L) Binders.calleeNeed).Meets 0 (Kraken.Labels.label! "ctx_open") ∧
      ConLecheX86.F2.Prove.F7.CtxFree (KV M L))
    (oO : ConLecheX86.F2.Prove.F7.Arm.HSlots (KV M L) ∧
      ∃ nd : Nat, nd + 32 ≤ cStackSlack ∧
        (Offset.natPredC (KV M L) nd).Meets 0 (Kraken.Labels.label! "nat_pred"))
    (oS : (F2.Prove.Lvl.Equiv.equivListK (KV M L) fuelTop).Meets 0 (Kraken.Labels.label! "lvl_equiv_list"))
    (oR : ConLecheX86.F2.Prove.F7.ReduceNat.RnView (KV M L) ∧
      ∃ nd : Nat, nd ≤ 65536 ∧
        (ConLecheX86.F2.Prove.F7.ReduceNat.litNatK (KV M L) nd).Meets 0 (Kraken.Labels.label! "lit_ok") ∧
        (ConLecheX86.F2.Prove.F7.ReduceNat.succK (KV M L) nd).Meets 0 (Kraken.Labels.label! "nat_succ") ∧
        (ConLecheX86.F2.Prove.F7.ReduceNat.binopK (KV M L) nd).Meets 0 (Kraken.Labels.label! "nat_binop") ∧
        (mkNatLitK (KV M L) nd).Meets 0 (Kraken.Labels.label! "st_mk_natlit"))
    (_oU : ∃ nd : Nat, nd ≤ 65536 ∧
      (F2.Prove.F5c.constValAtK (KV M L)).Meets 0 (Kraken.Labels.label! "const_val_at") ∧
        (ConLecheX86.F2.Prove.F7.UnfoldDef.mkAppNK (KV M L) nd).Meets 0 (Kraken.Labels.label! "mk_app_n"))
    (sh : F7Shared)
    (hfd : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (n : Nat) (hKB : KnotBelow (KV M L) K (n + 1))
    (hrp : (ConLecheX86.F2.Prove.F7.rpC (KV M L) K n).Meets 0 (Kraken.Labels.label! "reduce_proj"))
    (hsx : (ConLecheX86.F2.Prove.F7.strExpK (KV M L) 65536).Meets 0 (Kraken.Labels.label! "str_of_list_expand"))
    (hfield : (ConLecheX86.F2.Prove.F7.ProjField.fieldC (KV M L) K n).Meets 0 (Kraken.Labels.label! "proj_field"))
    (hrefl : ∀ fe f e d a σ, (K fe (f + 1) e).defeq d a a σ = .ok (true, σ))
    (hlast : (ConLecheX86.F2.Prove.F7.DqLast.lastC (KV M L) K n).Meets 0 (Kraken.Labels.label! "dq_last"))
    (huwl : (ConLecheX86.F2.Prove.F7.Loop.uwlC (KV M L) K UW n 4096).Meets 0
      (Kraken.Labels.label! "unfold_whnf_c"))
    (hrb : (ConLecheX86.F2.Prove.F7.reduceByteC (KV M L) K n).Meets 0 (Kraken.Labels.label! "reduce_byte"))
    (defeq_binders_meets : ∀ (V : ConLecheX86.F2.Prove.F7.KView) (K' : EnvV → Nat → Bool → KnotH) {k : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.defeq_binders k → ∀ {n : Nat}, ConLecheX86.F2.Prove.F7.Binders.Callees V K' n →
      (ConLecheX86.F2.Prove.F7.Arm.bindersC V K' n).Meets 0 (Kraken.Labels.label! "defeq_binders"))
    (defeq_stuck_meets_final : ∀ (V : ConLecheX86.F2.Prove.F7.KView) (K' : EnvV → Nat → Bool → KnotH) {k : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.defeq_stuck k → ∀ (n : Nat), KnotMeets V K' n →
      (ConLecheX86.F2.Prove.F7.DqLast.lastC V K' n).Meets 0 (Kraken.Labels.label! "dq_last") →
      (armC V K' M3c.stuckIrrelHF2 n).Meets 0 (Kraken.Labels.label! "stuck_irrel") →
      (etaCertC V K' n).Meets 0 (Kraken.Labels.label! "eta_cert") →
      (∀ fe f e d a σ, (K' fe (f + 1) e).defeq d a a σ = .ok (true, σ)) →
      (F2.Prove.Lvl.Equiv.equivListK V n).Meets 0 (Kraken.Labels.label! "lvl_equiv_list") →
      F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len") →
      (armC V K' M3c.defeqStuckHF2 n).Meets 0 (Kraken.Labels.label! "defeq_stuck"))
    (reduce_nat_meets : ∀ (V : ConLecheX86.F2.Prove.F7.KView) (K' : EnvV → Nat → Bool → KnotH),
      ConLecheX86.F2.Prove.F7.ReduceNat.Statement V K') :
    DefeqArmsAt K UW M L n :=
  defeqArmsOut_of_fieldsM K UW M L (code := code) (ro := ro) f_si f_ec f_lv f_ll hkq hkl hkp hkb hkst hks hklp hko
    hkdl hkds hksi hkec hkle hklv hklo oB oO oS sh hfd n hKB
    (reduceNat_atM K M L reduce_nat_meets hkr oR n hKB hrb) huwl hrp hsx hfield hrefl hlast
    defeq_binders_meets defeq_stuck_meets_final

end ConLecheX86.F2.Compose.Supply.DefeqArmsM

/-! Axiom prints, guarded, one per theorem of this file. -/
