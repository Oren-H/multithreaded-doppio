import ConLecheX86.F2.Compose.Supply.ZeroWords
import ConLecheX86.F2.Prove.Lvl.SplitAll
import ConLecheX86Text.Version37
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.FieldsF8
import ConLecheX86.F2.Compose.Bridge.KnotTieM
import ConLecheX86.F2.Compose.Values.DefeqTierM
import ConLecheX86.F2.Compose.BridgeF4
import ConLecheX86.F2.Compose.Bridge.LvlEquivK
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.Lvl.EquivC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkLam
import ConLecheX86.F2.Prove.Store.MkPi
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Prove.Store.MkLet2
import ConLecheX86.F2.Prove.Store.MkProj2
import ConLecheX86.F2.Prove.Store.GenMkFull2
import ConLecheX86.F2.Prove.Store.MakersFull2
import ConLecheX86.F2.Prove.Store.GenMk0Full2
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.F5.InstListText
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Prove.Store.MkLamText
import ConLecheX86.F2.Prove.Store.MkProj2Text
import ConLecheX86.F2.Prove.Store.MkBVar2Text
import ConLecheX86.F2.Prove.Store.MkApp2Text

open Kraken.X64

set_option autoImplicit false

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Supply.AgreeM

/-- **`ib_check_agree` at `TierM.tierOfM M V`, in `h_agree`'s shape**, relative to the four named hypotheses. -/
theorem ib_check_agree_tierOfM {code ro : Program} {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap}
    {V : ConLecheX86.F2.Compose.Views}
    (ib_check_agree_meets : ∀ [XHost] (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_check_agree k → ∀ (nd : Nat),
      (ConLecheX86.F2.Prove.F11.openPisIC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis") →
      (ConLecheX86.F2.Prove.F11.Leaf.structDomsG T nd).Meets 0 (Kraken.Labels.label! "ib_check_struct_doms") →
      (ConLecheX86.F2.Prove.F11.lvlEquivK T nd).Meets 0 (Kraken.Labels.label! "lvl_equiv") →
      (ConLecheX86.F2.Prove.F11.G2.agreeC T nd).Meets 0 (Kraken.Labels.label! "ib_check_agree"))
    (openPisIC_whole_fM : ∀ [XHost]
      (_f_st_mk_app : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app k →
        ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
      (_f_st_mk_lam : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam k →
        ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam"))
      (_f_st_mk_pi : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi k →
        ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi"))
      (_f_st_mk_bvar : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar k →
        ConLecheX86.F2.Prove.Store.MkBVar.mkBVarC.Meets 0 (Kraken.Labels.label! "st_mk_bvar"))
      (_f_st_mk_let : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let k →
        ConLecheX86.F2.Prove.Store.MkLet.mkLetC.Meets 0 (Kraken.Labels.label! "st_mk_let"))
      (_f_st_mk_proj : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj k →
        ConLecheX86.F2.Prove.Store.MkProj.mkProjC.Meets 0 (Kraken.Labels.label! "st_mk_proj"))
      (_f_walk_wrap : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k →
        ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
      (_f_inst_list : ∀ {T : ConLecheX86.Prove.Store.Tables2} {dm : Nat} {k k' : Nat},
        XInfixAt ConLecheX86.Text.F2.fn.inst_list k →
        XInfixAt ConLecheX86.Text.Version37.fn.inst_rev_m k' →
        ConLecheX86.F2.Prove.Walk.CalleesM T dm →
        (∀ dd', (ConLecheX86.F2.Prove.Walk.goMC T dm true dd').Meets dd'
            (Kraken.Labels.label! "inst_rev_go_m") ∧
          (ConLecheX86.F2.Prove.Walk.GoP.goPC T dm dd').Meets dd'
            (Kraken.Labels.label! "inst_rev_go_p")) →
        ∀ (g : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (dd : Nat), (ConLecheX86.F2.Prove.Walk.Range.rangeC (ConLecheX86.F2.Prove.Kept.MemoTable.imT T g) dm dd).Meets dd
          (Kraken.Labels.label! "inst_list"))
      (_f_st_mk_fvar : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_fvar k →
        ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
      [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] [ConLecheX86.F2.Prove.Store.MkApp.FarOK]
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
      (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
      (_hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
      {nd : Nat} (_hnd : 80 ≤ nd)
      {k_op k_mf k_il k_rm k_app k_lam k_pi k_bv k_let k_pj k_ww : Nat}
      (_h_op : XInfixAt ConLecheX86.Text.F2.fn.ib_open_pis k_op)
      (_h_mf : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_fvar k_mf)
      (_h_il : XInfixAt ConLecheX86.Text.F2.fn.inst_list k_il)
      (_h_rm : XInfixAt ConLecheX86.Text.Version37.fn.inst_rev_m k_rm)
      (_h_app : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app k_app)
      (_h_lam : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam k_lam)
      (_h_pi : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi k_pi)
      (_h_bv : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar k_bv)
      (_h_let : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let k_let)
      (_h_pj : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj k_pj)
      (_h_ww : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k_ww),
      (ConLecheX86.F2.Prove.F11.openPisIC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (ib_check_struct_doms_closed : ∀ [XHost] (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_check_struct_doms k → ∀ (nd : Nat), 48 ≤ nd →
      (ConLecheX86.F2.Prove.F7.defeqC T.V T.K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "defeq") →
      (ConLecheX86.F2.Prove.F11.Leaf.structDomsG T nd).Meets 0 (Kraken.Labels.label! "ib_check_struct_doms"))
    (lvl_equiv_whole_of_placements_allM : ∀ [XHost] {code' ro' : Program} {V' : ConLecheX86.F2.Compose.Views}
      (_f_st_mk_lsucc : ∀ [XHost] [HostOf code' ro'] {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lsucc k →
        ConLecheX86.F2.Prove.Store.MkLSucc.mkLSuccC.Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
      (_f_st_mk_lmax : ∀ [XHost] [HostOf code' ro'] {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lmax k →
        ConLecheX86.F2.Prove.Store.MkLMax.mkLMaxC.Meets 0 (Kraken.Labels.label! "st_mk_lmax"))
      (_f_st_mk_limax : ∀ [XHost] [HostOf code' ro'] {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_limax k →
        ConLecheX86.F2.Prove.Store.MkLIMax.mkLIMaxC.Meets 0 (Kraken.Labels.label! "st_mk_limax"))
      (_f_st_mk_lzero : ∀ [XHost] [HostOf code' ro'] {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lzero k →
        ConLecheX86.F2.Prove.F10.Mk0.mkLZeroC.Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
      [HostOf code' ro'] (_F8 : ConLecheX86.F2.Compose.AllF8 code' ro' V')
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
      (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
      {k_eqv k_simp k_leq k_succ k_max k_imax k_zero k_get k_put k_subst : Nat}
      (_h_eqv : XInfixAt ConLecheX86.Text.Version37.fn.lvl_equiv k_eqv)
      (_h_simp : XInfixAt ConLecheX86.Text.F2.fn.lvl_simplify k_simp)
      (_h_leq : XInfixAt ConLecheX86.F2.Prove.Lvl.Leq.leqText k_leq)
      (_h_succ : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lsucc k_succ)
      (_h_max : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lmax k_max)
      (_h_imax : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_limax k_imax)
      (_h_zero : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lzero k_zero)
      (_h_get : XInfixAt ConLecheX86.Text.F2.fn.leqv_get k_get)
      (_h_put : XInfixAt ConLecheX86.Text.F2.fn.leqv_put k_put)
      (_h_subst : XInfixAt ConLecheX86.Text.Version37.fn.lvl_subst_m k_subst)
      (n : Nat),
      (ConLecheX86.F2.Prove.F7.lvlEquivC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) n).Meets 0
        (Kraken.Labels.label! "lvl_equiv"))
    (F8 : ConLecheX86.F2.Compose.AllF8 code ro V)
    (F : ∀ [XHost] [HostOf code ro], ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL)
    (inf_op : ConLecheX86.Text.F2.fn.ib_open_pis <:+: code)
    (inf_mf : ConLecheX86.Text.Version37.fn.st_mk_fvar <:+: code)
    (inf_gf : ConLecheX86.Text.Version37.fn.st_gen_fix <:+: code)
    (inf_il : ConLecheX86.Text.F2.fn.inst_list <:+: code)
    (inf_rm : ConLecheX86.Text.Version37.fn.inst_rev_m <:+: code)
    (inf_app : ConLecheX86.Text.Version37.fn.st_mk_app <:+: code)
    (inf_lam : ConLecheX86.Text.Version37.fn.st_mk_lam <:+: code)
    (inf_pi : ConLecheX86.Text.Version37.fn.st_mk_pi <:+: code)
    (inf_bv : ConLecheX86.Text.Version37.fn.st_mk_bvar <:+: code)
    (inf_let : ConLecheX86.Text.Version37.fn.st_mk_let <:+: code)
    (inf_pj : ConLecheX86.Text.Version37.fn.st_mk_proj <:+: code)
    (inf_ww : ConLecheX86.Text.F2.fn.walk_wrap <:+: code)
    (inf_sd : ConLecheX86.Text.F2.fn.ib_check_struct_doms <:+: code)
    (inf_eqv : ConLecheX86.Text.Version37.fn.lvl_equiv <:+: code)
    (inf_simp : ConLecheX86.Text.F2.fn.lvl_simplify <:+: code)
    (inf_leq : ConLecheX86.F2.Prove.Lvl.Leq.leqText <:+: code)
    (inf_subst : ConLecheX86.Text.Version37.fn.lvl_subst_m <:+: code)
    (inf_succ : ConLecheX86.Text.Version37.fn.st_mk_lsucc <:+: code)
    (inf_max : ConLecheX86.Text.Version37.fn.st_mk_lmax <:+: code)
    (inf_imax : ConLecheX86.Text.Version37.fn.st_mk_limax <:+: code)
    (inf_zero : ConLecheX86.Text.Version37.fn.st_mk_lzero <:+: code)
    (inf_get : ConLecheX86.Text.F2.fn.leqv_get <:+: code)
    (inf_put : ConLecheX86.Text.F2.fn.leqv_put <:+: code) :
    ∀ [XHost] [HostOf code ro] [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] [ConLecheX86.F2.Prove.Store.MkApp.FarOK] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_check_agree k →
      ∀ nd : Nat, 80 ≤ nd →
        (ConLecheX86.F2.Prove.F11.G2.agreeC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
          (Kraken.Labels.label! "ib_check_agree") := by
  intro _ _ _ _ k hk nd hnd
  have h48 : 48 ≤ nd := by lia
  obtain ⟨_, h_op⟩ := HostOf.placed (ro := ro) inf_op
  obtain ⟨_, h_mf⟩ := HostOf.placed (ro := ro) inf_mf
  obtain ⟨_, h_gf⟩ := HostOf.placed (ro := ro) inf_gf
  obtain ⟨_, h_il⟩ := HostOf.placed (ro := ro) inf_il
  obtain ⟨_, h_rm⟩ := HostOf.placed (ro := ro) inf_rm
  obtain ⟨_, h_app⟩ := HostOf.placed (ro := ro) inf_app
  obtain ⟨_, h_lam⟩ := HostOf.placed (ro := ro) inf_lam
  obtain ⟨_, h_pi⟩ := HostOf.placed (ro := ro) inf_pi
  obtain ⟨_, h_bv⟩ := HostOf.placed (ro := ro) inf_bv
  obtain ⟨_, h_let⟩ := HostOf.placed (ro := ro) inf_let
  obtain ⟨_, h_pj⟩ := HostOf.placed (ro := ro) inf_pj
  obtain ⟨_, h_ww⟩ := HostOf.placed (ro := ro) inf_ww
  have hop : (ConLecheX86.F2.Prove.F11.openPisIC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
      (Kraken.Labels.label! "ib_open_pis") :=
    openPisIC_whole_fM
      (fun hk => ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 hk)
      (fun hk => ConLecheX86.F2.Prove.Store.MkLam.st_mk_lam_meets hk)
      (fun hk => ConLecheX86.F2.Prove.Store.MkPi.st_mk_pi_meets hk)
      (fun hk => ConLecheX86.F2.Prove.Store.MkBVar.st_mk_bvar_meets_f2 hk)
      (fun hk => ConLecheX86.F2.Prove.Store.MkLet.st_mk_let_meets_f2 hk)
      (fun hk => ConLecheX86.F2.Prove.Store.MkProj.st_mk_proj_meets_f2 hk)
      (fun hk => ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_fn hk)
      (fun hk hr cal hgo g dd => ConLecheX86.F2.Prove.F5.InstList.inst_list_meets_text hk hr cal hgo g dd)
      (fun hk => ConLecheX86.F2.Prove.Store.GenMk.st_mk_fvar_meets_d10 hk h_gf)
      M V.WL (ConLecheX86.F2.Compose.TierM.tierOfMR M V) (ConLecheX86.F2.Compose.TierM.theTierM_V_wholeR M V.WL)
      hnd h_op h_mf h_il h_rm h_app h_lam h_pi h_bv h_let h_pj h_ww
  obtain ⟨_, h_sd⟩ := HostOf.placed (ro := ro) inf_sd
  have hsd : (ConLecheX86.F2.Prove.F11.Leaf.structDomsG (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
      (Kraken.Labels.label! "ib_check_struct_doms") :=
    ib_check_struct_doms_closed (ConLecheX86.F2.Compose.TierM.tierOfMR M V) h_sd nd h48
      (ConLecheX86.F2.Compose.Values.DefeqTierM.defeq_tierM M V F _)
  obtain ⟨_, h_eqv⟩ := HostOf.placed (ro := ro) inf_eqv
  obtain ⟨_, h_simp⟩ := HostOf.placed (ro := ro) inf_simp
  obtain ⟨_, h_leq⟩ := HostOf.placed (ro := ro) inf_leq
  obtain ⟨_, h_subst⟩ := HostOf.placed (ro := ro) inf_subst
  obtain ⟨_, h_succ⟩ := HostOf.placed (ro := ro) inf_succ
  obtain ⟨_, h_max⟩ := HostOf.placed (ro := ro) inf_max
  obtain ⟨_, h_imax⟩ := HostOf.placed (ro := ro) inf_imax
  obtain ⟨_, h_zero⟩ := HostOf.placed (ro := ro) inf_zero
  obtain ⟨_, h_get⟩ := HostOf.placed (ro := ro) inf_get
  obtain ⟨_, h_put⟩ := HostOf.placed (ro := ro) inf_put
  have heq : (ConLecheX86.F2.Prove.Lvl.Equiv.equivK (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
      ConLecheX86.Prove.F7.fuelTop).Meets 0 (Kraken.Labels.label! "lvl_equiv") :=
    ConLecheX86.F2.Compose.Bridge.equivK_of_lvlEquivC
      (lvl_equiv_whole_of_placements_allM (code' := code) (ro' := ro) (V' := V)
        (fun hk => (HostOf.placed (ro := ro) inf_gf).elim
          fun _ hkf => ConLecheX86.F2.Prove.Store.MkLSucc.st_mk_lsucc_meets_full hk hkf)
        (fun hk => (HostOf.placed (ro := ro) inf_gf).elim
          fun _ hkf => ConLecheX86.F2.Prove.Store.MkLMax.st_mk_lmax_meets_full hk hkf)
        (fun hk => (HostOf.placed (ro := ro) inf_gf).elim
          fun _ hkf => ConLecheX86.F2.Prove.Store.MkLIMax.st_mk_limax_meets_full hk hkf)
        (fun hk => (HostOf.placed (ro := ro) inf_gf).elim
          fun _ hkf => ConLecheX86.F2.Prove.F10.Mk0.st_mk_lzero_meets_full_f2 hk hkf)
        F8 M V.WL h_eqv h_simp h_leq h_succ h_max h_imax h_zero h_get h_put h_subst
        ConLecheX86.Prove.F7.fuelTop)
  have hle : (ConLecheX86.F2.Prove.F11.lvlEquivK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
      (Kraken.Labels.label! "lvl_equiv") :=
    ConLecheX86.F2.Compose.Bridge.lvlEquivK_of_equivK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) h48 heq
  exact ib_check_agree_meets (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hk nd hop hsd hle

end ConLecheX86.F2.Compose.Supply.AgreeM
