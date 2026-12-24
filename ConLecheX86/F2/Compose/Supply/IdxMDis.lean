import ConLecheX86.F2.Compose.Supply.ZeroWords
import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.Supply.IdxM
import ConLecheX86.F2.Compose.Supply.OpenPisM
import ConLecheX86.F2.Prove.F11.G0.OpenPis
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Prove.F11.G0.OpenPisText

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Supply.IdxMDis

abbrev InstListDwF : Prop :=
  ∀ [XHost]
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
    [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] [ConLecheX86.F2.Prove.Store.MkApp.FarOK]
    {k_il k_rm k_app k_lam k_pi k_bv k_let k_pj k_ww : Nat},
    XInfixAt ConLecheX86.Text.F2.fn.inst_list k_il →
    XInfixAt ConLecheX86.Text.Version37.fn.inst_rev_m k_rm →
    XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app k_app →
    XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam k_lam →
    XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi k_pi →
    XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar k_bv →
    XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let k_let →
    XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj k_pj →
    XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k_ww →
    ∀ {dm : Nat}, 16 ≤ dm ∧ dm < 2 ^ 32 → ∀ (st0 : ConLecheX86.Model.Store)
      (i0 : ConLecheX86.Prove.Store.StoreTImg) (g : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (dd : Nat),
    (ConLecheX86.F2.Prove.Walk.Range.rangeC (ConLecheX86.F2.Prove.Kept.MemoTable.imT
        (ConLecheX86.F2.Compose.Bridge.freshT
          (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)) st0) g) dm dd).Meets dd
      (Kraken.Labels.label! "inst_list")

abbrev InstListWCOfRangeCEM : Prop :=
  ∀ [XHost] (T : ConLecheX86.F2.Prove.F11.TierI)
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (_hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
    (fe : EnvV) (σ0 : RState) (x0 : ConLecheX86.F2.Prove.F7.KImg T.V) (φ0 : Nat) (lim : BitVec 64)
    {nw dm : Nat}, 32 ≤ nw → 4816 + dm ≤ ConLecheX86.Prove.F7.cStackSlack →
    (∀ (fe : EnvV) (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
        (σ : RState),
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
        ConLecheX86.Prove.Store.DeclWordOK2 σ.store x.img.us) →
    (∀ (st0 : ConLecheX86.Model.Store) (i0 : ConLecheX86.Prove.Store.StoreTImg) (g : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg)
        (dd : Nat),
      (ConLecheX86.F2.Prove.Walk.Range.rangeC (ConLecheX86.F2.Prove.Kept.MemoTable.imT
          (ConLecheX86.F2.Compose.Bridge.freshT
            (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)) st0) g) dm dd).Meets dd
        (Kraken.Labels.label! "inst_list")) →
    (@ConLecheX86.F2.Prove.F11.G0.instListWC _ RState T.I
      (ConLecheX86.F2.Compose.Bridge.WkE T fe σ0 x0 φ0 lim nw)).Meets 0 (Kraken.Labels.label! "inst_list")

theorem openPisC_wkE_fM_dis (instList_dw_f : InstListDwF) (instListWC_of_rangeC_EM : InstListWCOfRangeCEM) :
    ConLecheX86.F2.Compose.Supply.IdxM.OpenPisCWkEFM := by
  intro X
  exact @ConLecheX86.F2.Compose.Supply.OpenPisM.openPisC_wkE_fM X
    (by
      intro Y σ _ _ W k hk hil hfv
      exact @ConLecheX86.F2.Prove.F11.G0.OpenPis.ib_open_pis_meets Y σ _ _ W k hk hil hfv)
    instList_dw_f
    instListWC_of_rangeC_EM

variable [XHost]

theorem idxEC_tierOfM {ro : Program} [HostOf ConLecheX86.Text.Version37.code ro]
    (instList_dw_f : InstListDwF) (instListWC_of_rangeC_EM : InstListWCOfRangeCEM)
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    (hfs : ∀ nI : Nat, 128 ≤ nI →
      (ConLecheX86.F2.Prove.F11.Leaf.fieldSortsG (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nI).Meets 0
        (Kraken.Labels.label! "ib_field_sorts")) :
    ∀ nI : Nat, 128 ≤ nI →
      (ConLecheX86.F2.Prove.F11.G2.IdxSorts.idxEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
        (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) nI).Meets 0
        (Kraken.Labels.label! "ib_check_idx_sorts") :=
  ConLecheX86.F2.Compose.Supply.IdxM.idxEC_tierOfM (ro := ro)
    (openPisC_wkE_fM_dis instList_dw_f instListWC_of_rangeC_EM) M V hfs

end ConLecheX86.F2.Compose.Supply.IdxMDis
