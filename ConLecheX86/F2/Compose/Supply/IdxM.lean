import ConLecheX86.F2.Compose.Supply.ZeroWords
import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.Bridge.OpenPisEC
import ConLecheX86.F2.Compose.Bridge.OpenPisI
import ConLecheX86.F2.Prove.F11.G2.IdxSortsE
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkLam
import ConLecheX86.F2.Prove.Store.MkPi
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Prove.Store.MkLet2
import ConLecheX86.F2.Prove.Store.MkProj2
import ConLecheX86.F2.Prove.Store.GenMkFull2
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.F5.InstListText
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Prove.F11.G2.IdxSortsEText
import ConLecheX86.F2.Compose.Supply.ZeroWordsText
import ConLecheX86.F2.Prove.Store.MkLamText
import ConLecheX86.F2.Prove.Store.MkProj2Text
import ConLecheX86.F2.Prove.Store.MkBVar2Text
import ConLecheX86.F2.Prove.Store.MkApp2Text

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Supply.IdxM

abbrev OpenPisCWkEFM : Prop :=
  ∀ [XHost],
    (∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app k →
      ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app")) →
    (∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam k →
      ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam")) →
    (∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi k →
      ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi")) →
    (∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar k →
      ConLecheX86.F2.Prove.Store.MkBVar.mkBVarC.Meets 0 (Kraken.Labels.label! "st_mk_bvar")) →
    (∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let k →
      ConLecheX86.F2.Prove.Store.MkLet.mkLetC.Meets 0 (Kraken.Labels.label! "st_mk_let")) →
    (∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj k →
      ConLecheX86.F2.Prove.Store.MkProj.mkProjC.Meets 0 (Kraken.Labels.label! "st_mk_proj")) →
    (∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k →
      ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) →
    (∀ {V : ConLecheX86.Prove.Store.Tables2} {dm : Nat} {k k' : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.inst_list k →
      XInfixAt ConLecheX86.Text.Version37.fn.inst_rev_m k' →
      ConLecheX86.F2.Prove.Walk.CalleesM V dm →
      (∀ dd', (ConLecheX86.F2.Prove.Walk.goMC V dm true dd').Meets dd' (Kraken.Labels.label! "inst_rev_go_m") ∧
        (ConLecheX86.F2.Prove.Walk.GoP.goPC V dm dd').Meets dd' (Kraken.Labels.label! "inst_rev_go_p")) →
      ∀ (g : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (dd : Nat), (ConLecheX86.F2.Prove.Walk.Range.rangeC (ConLecheX86.F2.Prove.Kept.MemoTable.imT V g) dm dd).Meets dd (Kraken.Labels.label! "inst_list")) →
    (∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_fvar k →
      ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 (Kraken.Labels.label! "st_mk_fvar")) →
    ∀ [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] [ConLecheX86.F2.Prove.Store.MkApp.FarOK] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
      (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L →
    ∀ {k_op k_mf k_il k_rm k_app k_lam k_pi k_bv k_let k_pj k_ww : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_open_pis k_op →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_fvar k_mf →
      XInfixAt ConLecheX86.Text.F2.fn.inst_list k_il →
      XInfixAt ConLecheX86.Text.Version37.fn.inst_rev_m k_rm →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app k_app →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam k_lam →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi k_pi →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar k_bv →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let k_let →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj k_pj →
      XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k_ww →
    ∀ (fe : ConLecheX86.Model.EnvV) (σ0 : ConLecheX86.Model.RState) (x0 : ConLecheX86.F2.Prove.F7.KImg T.V)
      (φ0 : Nat) (lim : BitVec 64),
      (@ConLecheX86.F2.Prove.F11.G0.openPisC _ ConLecheX86.Model.RState T.I
        (ConLecheX86.F2.Compose.Bridge.WkE T fe σ0 x0 φ0 lim 32)).Meets 0 (Kraken.Labels.label! "ib_open_pis")

variable [XHost]

theorem openPisEC_tierOfM {ro : Program} [HostOf ConLecheX86.Text.Version37.code ro]
    (openPisC_wkE_fM : OpenPisCWkEFM)
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) (nd : Nat) (hnd : 80 ≤ nd) :
    (ConLecheX86.F2.Prove.F11.openPisEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
      (Kraken.Labels.label! "ib_open_pis") := by
  haveI : ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK := ConLecheX86.F2.Compose.Supply.ZeroWords.zeroOK_of ro
  haveI : ConLecheX86.F2.Prove.Store.MkApp.FarOK := ConLecheX86.F2.Prove.Store.MkApp.farOK_of ro
  obtain ⟨_, h_op⟩ := HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F11G0_1_ib_open_pis
  obtain ⟨_, h_mf⟩ := HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_mk_fvar
  obtain ⟨_, h_gf⟩ := HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_gen_fix
  obtain ⟨_, h_il⟩ := HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F5B1_inst_list
  obtain ⟨_, h_rm⟩ := HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F5B1_inst_rev_m
  obtain ⟨_, h_app⟩ := HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_app
  obtain ⟨_, h_lam⟩ := HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_lam
  obtain ⟨_, h_pi⟩ := HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_pi
  obtain ⟨_, h_bv⟩ := HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_bvar
  obtain ⟨_, h_let⟩ := HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_let
  obtain ⟨_, h_pj⟩ := HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_proj
  obtain ⟨_, h_ww⟩ := HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_walk_wrap
  exact ConLecheX86.F2.Compose.Bridge.openPisEC_of_openPisC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
    (nw := 32) (by lia)
    (openPisC_wkE_fM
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
      h_op h_mf h_il h_rm h_app h_lam h_pi h_bv h_let h_pj h_ww)

/-- **The tail's `h_idx` at the map**: `ib_check_idx_sorts` meets `idxEC` at the map's tier and the map's
environment link, at every room `128 ≤ nI`, from `ib_field_sorts` at the map's tier (`hfs`). `ib_open_pis` is
`openPisEC_tierOfM` (relative to the same named hypothesis). -/
theorem idxEC_tierOfM {ro : Program} [HostOf ConLecheX86.Text.Version37.code ro]
    (openPisC_wkE_fM : OpenPisCWkEFM)
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    (hfs : ∀ nI : Nat, 128 ≤ nI →
      (ConLecheX86.F2.Prove.F11.Leaf.fieldSortsG (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nI).Meets 0
        (Kraken.Labels.label! "ib_field_sorts")) :
    ∀ nI : Nat, 128 ≤ nI →
      (ConLecheX86.F2.Prove.F11.G2.IdxSorts.idxEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
        (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) nI).Meets 0
        (Kraken.Labels.label! "ib_check_idx_sorts") := by
  intro nI hnI
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F11G2_1_ib_check_idx_sorts
  exact ConLecheX86.F2.Prove.F11.G2.IdxSorts.ib_check_idx_sorts_meetsE (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hk
    (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) nI
    (openPisEC_tierOfM (ro := ro) openPisC_wkE_fM M V nI (by lia)) (hfs nI hnI)

end ConLecheX86.F2.Compose.Supply.IdxM
