import ConLecheX86.F2.Compose.Supply.ZeroWords
import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.Compose.Supply.TailSupply
import ConLecheX86.Compose.Bridge.OutVW
import ConLecheX86.Prove.F11.Iota.LeavesC
import ConLecheX86.Prove.F11.Iota.FlagsAtForms
import ConLecheX86.Prove.F11.Drv.PassRecG
import ConLecheX86.Prove.F11.Drv.TailLocal
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F5.InstLiftKWholeM
import ConLecheX86.F2.Prove.F5.InstLiftC
import ConLecheX86.F2.Prove.Walk.GoC
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Compose.Bridge.WalkWk
import ConLecheX86.F2.Compose.Bridge.MkProjKM
import ConLecheX86.F2.Compose.Bridge.PartB21M
import ConLecheX86.F2.Compose.Bridge.B21
import ConLecheX86.F2.Compose.Bridge.B17K
import ConLecheX86.F2.Compose.Bridge.Alloc
import ConLecheX86.F2.Compose.Bridge.KWofRm
import ConLecheX86.F2.Compose.Closed.ib_alloc
import ConLecheX86.F2.Compose.Closed.ib_strip_pis_body
import ConLecheX86.F2.Compose.Closed.st_mk_bvar
import ConLecheX86.F2.Compose.Closed.st_mk_lam
import ConLecheX86.F2.Compose.Closed.st_mk_pi
import ConLecheX86.F2.Compose.Closed.st_mk_let
import ConLecheX86.F2.Compose.Closed.st_mk_proj
import ConLecheX86.F2.Compose.Closed.walk_wrap
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Prove.Store.MkApp2Text

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Drv
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Supply.CbProdM

section EdgeInstLift

variable [XHost]

/-- **`ib_struct_proj_bodies → inst_lift` at the map**. -/
theorem edge_ib_struct_proj_bodies__inst_liftM
    (f_inst_lift_tab : ∀ {T : ConLecheX86.Prove.Store.Tables2} {dm k kl : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.inst_lift k → XInfixAt ConLecheX86.Text.Version37.fn.lift_loose kl →
      ConLecheX86.F2.Prove.Walk.Callees T dm → 32 ≤ dm → ∀ dd,
      (ConLecheX86.F2.Prove.F5.InstLift.instLiftC T dm dd).Meets (dd + 16) (Kraken.Labels.label! "inst_lift"))
    (f_st_mk_app : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app k →
      ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (f_st_mk_lam : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam k →
      ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (f_st_mk_pi : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi k →
      ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (f_st_mk_bvar : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar k →
      ConLecheX86.F2.Prove.Store.MkBVar.mkBVarC.Meets 0 (Kraken.Labels.label! "st_mk_bvar"))
    (f_st_mk_let : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let k →
      ConLecheX86.F2.Prove.Store.MkLet.mkLetC.Meets 0 (Kraken.Labels.label! "st_mk_let"))
    (f_st_mk_proj : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj k →
      ConLecheX86.F2.Prove.Store.MkProj.mkProjC.Meets 0 (Kraken.Labels.label! "st_mk_proj"))
    (f_walk_wrap : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k →
      ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (nd : Nat) (hnd : 80 ≤ nd)
    {k_il k_ll k_app k_lam k_pi k_bvar k_let k_proj k_wrap : Nat}
    (p_inst_lift : XInfixAt ConLecheX86.Text.Version37.fn.inst_lift k_il)
    (p_lift_loose : XInfixAt ConLecheX86.Text.Version37.fn.lift_loose k_ll)
    (p_st_mk_app : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app k_app)
    (p_st_mk_lam : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam k_lam)
    (p_st_mk_pi : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi k_pi)
    (p_st_mk_bvar : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar k_bvar)
    (p_st_mk_let : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let k_let)
    (p_st_mk_proj : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj k_proj)
    (p_walk_wrap : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k_wrap) :
    (ConLecheX86.F2.Prove.F11.Tbl.instLiftK T nd).Meets 0 (Kraken.Labels.label! "inst_lift") :=
  ConLecheX86.F2.Prove.F5.InstLiftK.tblInstLiftK_whole_of_native_dwM M L T hV (mk := 32) hnd
    (by simp only [ConLecheX86.Prove.F7.cStackSlack]; lia)
    (fun st0 tv0 dd => f_inst_lift_tab p_inst_lift p_lift_loose
      (ConLecheX86.F2.Compose.Bridge.walkCallees_wk tv0 st0 (f_st_mk_app p_st_mk_app) (f_st_mk_lam p_st_mk_lam)
        (f_st_mk_pi p_st_mk_pi) (f_st_mk_bvar p_st_mk_bvar) (f_st_mk_let p_st_mk_let) (f_st_mk_proj p_st_mk_proj)
        (f_walk_wrap p_walk_wrap) (by decide)) (Nat.le_refl 32) dd)

end EdgeInstLift

section EdgeMkProj

variable [XHost]

/-- **`ib_struct_proj_bodies → st_mk_proj` at the map**. -/
theorem edge_ib_struct_proj_bodies__st_mk_projM
    (f_st_mk_proj : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj k →
      ConLecheX86.F2.Prove.Store.MkProj.mkProjC.Meets 0 (Kraken.Labels.label! "st_mk_proj"))
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
    {k_pj : Nat} (h_pj : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj k_pj) (nd : Nat) :
    (ConLecheX86.F2.Prove.F11.Tbl.mkProjK T nd).Meets 0 (Kraken.Labels.label! "st_mk_proj") := by
  have h := ConLecheX86.F2.Compose.Bridge.L10M.mkProjK_wholeM M L (f_st_mk_proj h_pj) nd
  have hint : ∀ v : NodeE, (@ConLecheX86.Model.Ind.internEF2 RState T.I v)
      = ConLecheX86.Model.Red.mkEF2 v := fun v => ConLecheX86.F2.Prove.F11.tier_internE T v
  obtain ⟨V, K, I, I_eq, cn⟩ := T
  subst hV
  unfold ConLecheX86.F2.Prove.F7.mkProjK at h
  unfold ConLecheX86.F2.Prove.F11.Tbl.mkProjK
  refine ConLecheX86.F2.Compose.Bridge.B70.rmC_reindex _ _ _ _
    (fun x : ConLecheX86.Prove.F11.Tbl.ProjA => (⟨x.T, x.i, x.e⟩ : ConLecheX86.Prove.F7.HNH))
    ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro _ _ _ hr
    exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1⟩
  · intro _ _ _ hs
    exact hs
  · intro _
    rfl
  · intro _ hx
    exact hx
  · exact Nat.le_refl _
  · intro _ _ _
    rw [hint]
    rfl

end EdgeMkProj

section FlSpb

/-- **`h_fl` at the map**, relative to the named hypothesis
`flags_proj_g_of_field`. -/
theorem cb_flM {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {code ro : Program}
    {V : ConLecheX86.F2.Compose.Views}
    (flags_proj_g_of_field : ∀ [XHost] (T : ConLecheX86.F2.Prove.F11.TierI) (nd : Nat) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_flags_at k →
      (ConLecheX86.F2.Prove.F11.Tbl.flagsProjG T ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView nd).Meets 0
        (Kraken.Labels.label! "ib_flags_at"))
    (t_fl : ConLecheX86.Text.F2.fn.ib_flags_at <:+: code) :
    ∀ [XHost] [HostOf code ro] (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH)
      (I : IndCtx RState)
      (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
      (hN : ∀ S B x, NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
      (_hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (_hK : K = (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K)
      (_hIt : I = (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I), ∀ ntb : Nat, 608 ≤ ntb →
      (ConLecheX86.F2.Prove.F11.Tbl.flagsProjG (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN)
        ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView ntb).Meets 0
        (Kraken.Labels.label! "ib_flags_at") := by
  intro _ _ W K I hI hN _ _ _ ntb _
  obtain ⟨_, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) t_fl
  exact flags_proj_g_of_field (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN) ntb hk

/-- **`ib_struct_proj_bodies` at the KEEP form, at a map-view tier**, relative to the named hypotheses `ib_struct_proj_bodies_meets` and
`instLift_of_callees`. -/
theorem spbKC_closedM [XHost] {code ro : Program} [HostOf code ro] [ConLecheX86.F2.Prove.Store.MkApp.FarOK]
    [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK]
    (ib_struct_proj_bodies_meets : ∀ [XHost] (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_struct_proj_bodies k → ∀ (nd : Nat),
      (ConLecheX86.F2.Prove.F11.Tbl.stripPisBodyKW T nd).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body") →
      (ConLecheX86.F2.Prove.F11.G2.allocIC T nd).Meets 0 (Kraken.Labels.label! "ib_alloc") →
      (ConLecheX86.F2.Prove.F11.mkBVarK T nd).Meets 0 (Kraken.Labels.label! "st_mk_bvar") →
      (ConLecheX86.F2.Prove.F11.Tbl.instLiftK T nd).Meets 0 (Kraken.Labels.label! "inst_lift") →
      (ConLecheX86.F2.Prove.F11.Tbl.mkProjK T nd).Meets 0 (Kraken.Labels.label! "st_mk_proj") →
      (ConLecheX86.F2.Prove.F11.Tbl.spbKC T nd).Meets 0 (Kraken.Labels.label! "ib_struct_proj_bodies"))
    (instLift_of_callees : ∀ [XHost] [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK]
      {T : ConLecheX86.Prove.Store.Tables2} {dm : Nat},
      ConLecheX86.F2.Prove.Walk.Callees T dm → ∀ {k kl : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.inst_lift k → XInfixAt ConLecheX86.Text.Version37.fn.lift_loose kl → 32 ≤ dm → ∀ (dd : Nat),
      (ConLecheX86.F2.Prove.F5.InstLift.instLiftC T dm dd).Meets (dd + 16) (Kraken.Labels.label! "inst_lift"))
    (P_ib_alloc : ConLecheX86.Text.F2.fn.ib_alloc <:+: code)
    (P_ib_strip_pis : ConLecheX86.Text.F2.fn.ib_strip_pis <:+: code)
    (P_st_mk_bvar : ConLecheX86.Text.Version37.fn.st_mk_bvar <:+: code)
    (P_st_mk_proj : ConLecheX86.Text.Version37.fn.st_mk_proj <:+: code)
    (P_inst_lift : ConLecheX86.Text.Version37.fn.inst_lift <:+: code)
    (P_lift_loose : ConLecheX86.Text.Version37.fn.lift_loose <:+: code)
    (P_st_mk_app : ConLecheX86.Text.Version37.fn.st_mk_app <:+: code)
    (P_st_mk_lam : ConLecheX86.Text.Version37.fn.st_mk_lam <:+: code)
    (P_st_mk_pi : ConLecheX86.Text.Version37.fn.st_mk_pi <:+: code)
    (P_st_mk_let : ConLecheX86.Text.Version37.fn.st_mk_let <:+: code)
    (P_walk_wrap : ConLecheX86.Text.F2.fn.walk_wrap <:+: code)
    {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {V : ConLecheX86.F2.Compose.Views}
    (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
    {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_struct_proj_bodies k) (nd : Nat) (hnd : 80 ≤ nd) :
    (ConLecheX86.F2.Prove.F11.Tbl.spbKC T nd).Meets 0 (Kraken.Labels.label! "ib_struct_proj_bodies") := by
  obtain ⟨k_al, h_al⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_ib_alloc
  obtain ⟨k_bv, h_bv⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_bvar
  obtain ⟨k_pj, h_pj⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_proj
  obtain ⟨k_il, h_il⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_inst_lift
  obtain ⟨k_ll, h_ll⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_lift_loose
  obtain ⟨k_ap, h_ap⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_app
  obtain ⟨k_lm, h_lm⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_lam
  obtain ⟨k_pi, h_pi⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_pi
  obtain ⟨k_lt, h_lt⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_let
  obtain ⟨k_ww, h_ww⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_walk_wrap
  exact ib_struct_proj_bodies_meets T hk nd
    (ConLecheX86.F2.Compose.Bridge.B17.stripPisBodyKW_of_stripPisBodyC (T := T) (Nat.zero_le nd)
      (@ConLecheX86.F2.Compose.Closed.ib_strip_pis_body_closed _ code ro _ P_ib_strip_pis RState T.I))
    (ConLecheX86.F2.Compose.Bridge.allocIC_of_ibAllocC T nd (ConLecheX86.F2.Compose.Closed.ib_alloc_closed h_al))
    (ConLecheX86.F2.Compose.Bridge.B21.mkBVarK_of_mkBVarC
      (hV ▸ ConLecheX86.F2.Compose.Bridge.B21M.bvarLawsWholeM M V.WL :
        ConLecheX86.F2.Compose.Bridge.B21.BvarLaws T.V)
      (ConLecheX86.F2.Compose.Closed.st_mk_bvar_closed (hk := h_bv)))
    (edge_ib_struct_proj_bodies__inst_liftM
      (fun h1 h2 h3 h4 dd => instLift_of_callees h3 h1 h2 h4 dd)
      (fun h => ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 h)
      (fun h => ConLecheX86.F2.Compose.Closed.st_mk_lam_closed (hk := h))
      (fun h => ConLecheX86.F2.Compose.Closed.st_mk_pi_closed (hk := h))
      (fun h => ConLecheX86.F2.Compose.Closed.st_mk_bvar_closed (hk := h))
      (fun h => ConLecheX86.F2.Compose.Closed.st_mk_let_closed (hk := h))
      (fun h => ConLecheX86.F2.Compose.Closed.st_mk_proj_closed (hk := h))
      (fun h => ConLecheX86.F2.Compose.Closed.walk_wrap_closed (hk := h))
      M V.WL T hV nd hnd h_il h_ll h_ap h_lm h_pi h_bv h_lt h_pj h_ww)
    (edge_ib_struct_proj_bodies__st_mk_projM
      (fun h => ConLecheX86.F2.Compose.Closed.st_mk_proj_closed (hk := h)) M V.WL T hV h_pj nd)

/-- **`h_spb` at the map**, relative to the named hypotheses
`ib_struct_proj_bodies_meets` and `instLift_of_callees` (those of `spbKC_closedM`). -/
theorem cb_spbM {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {code ro : Program}
    {V : ConLecheX86.F2.Compose.Views}
    (ib_struct_proj_bodies_meets : ∀ [XHost] (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_struct_proj_bodies k → ∀ (nd : Nat),
      (ConLecheX86.F2.Prove.F11.Tbl.stripPisBodyKW T nd).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body") →
      (ConLecheX86.F2.Prove.F11.G2.allocIC T nd).Meets 0 (Kraken.Labels.label! "ib_alloc") →
      (ConLecheX86.F2.Prove.F11.mkBVarK T nd).Meets 0 (Kraken.Labels.label! "st_mk_bvar") →
      (ConLecheX86.F2.Prove.F11.Tbl.instLiftK T nd).Meets 0 (Kraken.Labels.label! "inst_lift") →
      (ConLecheX86.F2.Prove.F11.Tbl.mkProjK T nd).Meets 0 (Kraken.Labels.label! "st_mk_proj") →
      (ConLecheX86.F2.Prove.F11.Tbl.spbKC T nd).Meets 0 (Kraken.Labels.label! "ib_struct_proj_bodies"))
    (instLift_of_callees : ∀ [XHost] [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK]
      {T : ConLecheX86.Prove.Store.Tables2} {dm : Nat},
      ConLecheX86.F2.Prove.Walk.Callees T dm → ∀ {k kl : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.inst_lift k → XInfixAt ConLecheX86.Text.Version37.fn.lift_loose kl → 32 ≤ dm → ∀ (dd : Nat),
      (ConLecheX86.F2.Prove.F5.InstLift.instLiftC T dm dd).Meets (dd + 16) (Kraken.Labels.label! "inst_lift"))
    (P_ib_alloc : ConLecheX86.Text.F2.fn.ib_alloc <:+: code)
    (P_ib_strip_pis : ConLecheX86.Text.F2.fn.ib_strip_pis <:+: code)
    (P_st_mk_bvar : ConLecheX86.Text.Version37.fn.st_mk_bvar <:+: code)
    (P_st_mk_proj : ConLecheX86.Text.Version37.fn.st_mk_proj <:+: code)
    (P_inst_lift : ConLecheX86.Text.Version37.fn.inst_lift <:+: code)
    (P_lift_loose : ConLecheX86.Text.Version37.fn.lift_loose <:+: code)
    (P_st_mk_app : ConLecheX86.Text.Version37.fn.st_mk_app <:+: code)
    (P_st_mk_lam : ConLecheX86.Text.Version37.fn.st_mk_lam <:+: code)
    (P_st_mk_pi : ConLecheX86.Text.Version37.fn.st_mk_pi <:+: code)
    (P_st_mk_let : ConLecheX86.Text.Version37.fn.st_mk_let <:+: code)
    (P_walk_wrap : ConLecheX86.Text.F2.fn.walk_wrap <:+: code)
    (t_spb : ConLecheX86.Text.F2.fn.ib_struct_proj_bodies <:+: code) :
    ∀ [XHost] [HostOf code ro] [ConLecheX86.F2.Prove.Store.MkApp.FarOK] [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK]
      (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH)
      (I : IndCtx RState)
      (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
      (hN : ∀ S B x, NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
      (_hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (_hK : K = (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K)
      (_hIt : I = (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I), ∀ ntb : Nat, 608 ≤ ntb →
      (ConLecheX86.F2.Prove.F11.Tbl.spbKC (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN) ntb).Meets 0
        (Kraken.Labels.label! "ib_struct_proj_bodies") := by
  intro _ _ _ _ W K I hI hN hW _ _ ntb hntb
  obtain ⟨_, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) t_spb
  subst hW
  exact spbKC_closedM (ro := ro) ib_struct_proj_bodies_meets instLift_of_callees P_ib_alloc P_ib_strip_pis
    P_st_mk_bvar P_st_mk_proj P_inst_lift P_lift_loose P_st_mk_app P_st_mk_lam P_st_mk_pi P_st_mk_let P_walk_wrap
    (M := M) (V := V) (ConLecheX86.F2.Prove.F11.Drv.tierE _ K I hI hN) rfl hk ntb (by lia)

end FlSpb

section Tl

theorem cb_tlM [XHost] {code ro : Program} [HostOf code ro] {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap}
    {V : ConLecheX86.F2.Compose.Views}
    (t_tl : ConLecheX86.Text.F2.fn.ib_check_block_tail <:+: code)
    (f_ib_check_block_tail : ∀ (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH)
      (I : IndCtx RState)
      (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
      (hN : ∀ S B x, SepProp.NoRO
        (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
      (hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (hK : K = (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K)
      (hIt : I = (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_check_block_tail k → ∀ (BK : BlockRel) (FA : FlagsView)
        (Vs : RecK.ShapeV) (FR : Store → RO → BitVec 64 → TargetMajor → Nat → Prop) (OV : OutAll.OutV)
        (nd nB nI nC nG nR nS nO nT : Nat),
      (∀ R b a p, ShapeRd R b a p → FA R a p) →
      (∀ R b a p, ShapeRd R b a p → Vs.ok p a ∧ (ROAcc R → StreamKCheck.VIn Vs R p a ∧ Vs.acc p a)) →
      (∀ R0 b pa p block, BK R0 b pa p block → G2.ShapeIn R0 b pa p ∧ Tbl.NamesAgree p) →
      (∀ R R32 b o gs, ROCoh R → Dgen.GOut R R32 b o gs → ∃ ows tas tms, InRO R o ows ∧
        tas.length = tms.length ∧ (∀ i, i < tas.length → InRO R (tas.getD i 0#64) (tms.getD i [])) ∧
        OutAll.OutRep OV gs ows tas tms) →
      (∀ (σ : RState) fe x R R32 m M rP,
        ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN).V fe x σ →
        Dgen.TmLiveG σ.store M →
        (∃ tm, InRO R m tm ∧ TmOK M tm ∧ Dgen.U32In R32 (tmDs tm) M.ds) → FR σ.store R m M rP) →
      (ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nB ∧ 128 ≤ nI ∧ 192 ≤ nS ∧
        ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 32 ≤ nG ∧ 96 ≤ nT) →
      (32 ≤ nd ∧ 96 ≤ nd ∧ 64 + (96 + nB) ≤ nd ∧ 48 + nI ≤ nd ∧ 48 + nC ≤ nd ∧ nG + 128 ≤ nd ∧
        64 + Vs.need ≤ nd ∧ 48 + nR ≤ nd ∧ nS ≤ nd ∧ nO ≤ nd ∧ 64 + nT ≤ nd) →
      ∀ (FAp : FlagsView),
      (ConLecheX86.F2.Prove.F11.Drv.tailEC W K I hI hN (PassRecG FAp) TailPL TabsQV BK nd).Meets 0
        (Kraken.Labels.label! "ib_check_block_tail")) :
    ∀ (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
      (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
      (hN : ∀ S B x, SepProp.NoRO
        (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)),
      W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL →
      K = (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K → I = (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I →
      ∀ (BK : BlockRel), (∀ R0 b pa p block, BK R0 b pa p block → G2.ShapeIn R0 b pa p ∧ Tbl.NamesAgree p) →
      ∀ (nl : Nat), ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 160 ≤ nl →
      (ConLecheX86.F2.Prove.F11.Drv.tailEC W K I hI hN (PassRecG Iota.FlagsAt.Forms.faView) TailPL TabsQV BK
        nl).Meets 0 (Kraken.Labels.label! "ib_check_block_tail") := by
  intro W K I hI hN hW hK hIt BK hBK nl hnl
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) t_tl
  have hcv : ConLecheX86.F2.Prove.F9.Arms.ccvNeed = 2096 := rfl
  exact f_ib_check_block_tail W K I hI hN hW hK hIt hk BK (fun _ _ _ => True) shapeV
    (fun _ _ _ _ _ => True) ConLecheX86.Compose.Bridge.OutVW.outVW
    nl ConLecheX86.F2.Prove.F9.Arms.ccvNeed 128 0 (ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 32) 0 192 0 96
    (fun _ _ _ _ _ => trivial)
    ConLecheX86.Compose.Supply.TailSupply.hV_shapeV
    hBK
    (fun _ _ _ _ _ hc h => ConLecheX86.Compose.Bridge.OutVW.outRep_of_gout hc h)
    (fun _ _ _ _ _ _ _ _ _ _ _ => trivial)
    ⟨Nat.le_refl _, by lia, by lia, Nat.le_refl _, Nat.le_refl _⟩
    (by
      have h0 : shapeV.need = 0 := rfl
      rw [h0]
      lia)
    Iota.FlagsAt.Forms.faView

end Tl

end ConLecheX86.F2.Compose.Supply.CbProdM
