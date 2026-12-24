import ConLecheX86.F2.Compose.Supply.ZeroWords
import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.F2.Compose.Bridge.OpenPisI
import ConLecheX86.F2.Compose.Bridge.WkGenM
import ConLecheX86.F2.Compose.Bridge.DeclHDM
import ConLecheX86.F2.Compose.Bridge.MakerKM
import ConLecheX86.F2.Compose.Bridge.DropVars
import ConLecheX86.F2.Compose.Bridge.FreshT
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F11.G0.OpenCallees
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.Walk.RangeM
import ConLecheX86.F2.Prove.Walk.GoC
import ConLecheX86.F2.Prove.Walk.GoPBase
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Prove.Store.MkApp2Far
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.FixMakers2
import ConLecheX86.F2.Prove.Store.MkProjC2
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Store.GenView2

open Kraken.X64

namespace ConLecheX86.F2.Compose.Supply.OpenPisM

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind

section Fields

variable [XHost]

/-! ## The three named hypotheses -/

variable
  (ib_open_pis_clauses : ∀ [XHost] (σ : Type) [IndCtx σ] [ConLecheX86.Link.Ind.IndLaw σ]
    (W : ConLecheX86.F2.Prove.F11.G0.SView) {k : Nat},
    XInfixAt ConLecheX86.Text.F2.fn.ib_open_pis k →
    (ConLecheX86.F2.Prove.F11.G0.instListWC σ W).Meets 0 (Kraken.Labels.label! "inst_list") →
    (ConLecheX86.F2.Prove.F11.G0.mkFVarWC σ W).Meets 0 (Kraken.Labels.label! "st_mk_fvar") →
    (ConLecheX86.F2.Prove.F11.G0.openPisC σ W).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
  (instList_dw_f : ∀ [XHost]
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
      (Kraken.Labels.label! "inst_list"))
  (instListWC_of_rangeC_EM : ∀ [XHost] (T : ConLecheX86.F2.Prove.F11.TierI)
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
      (ConLecheX86.F2.Compose.Bridge.WkE T fe σ0 x0 φ0 lim nw)).Meets 0 (Kraken.Labels.label! "inst_list"))

/-! ## The nine field facts -/

variable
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
  (f_inst_list : ∀ {T : ConLecheX86.Prove.Store.Tables2} {dm : Nat} {k k' : Nat},
    XInfixAt ConLecheX86.Text.F2.fn.inst_list k →
    XInfixAt ConLecheX86.Text.Version37.fn.inst_rev_m k' →
    ConLecheX86.F2.Prove.Walk.CalleesM T dm →
    (∀ dd', (ConLecheX86.F2.Prove.Walk.goMC T dm true dd').Meets dd'
        (Kraken.Labels.label! "inst_rev_go_m") ∧
      (ConLecheX86.F2.Prove.Walk.GoP.goPC T dm dd').Meets dd'
        (Kraken.Labels.label! "inst_rev_go_p")) →
    ∀ (g : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (dd : Nat), (ConLecheX86.F2.Prove.Walk.Range.rangeC (ConLecheX86.F2.Prove.Kept.MemoTable.imT T g) dm dd).Meets dd
      (Kraken.Labels.label! "inst_list"))
  (f_st_mk_fvar : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_fvar k →
    ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 (Kraken.Labels.label! "st_mk_fvar"))

include ib_open_pis_clauses instList_dw_f instListWC_of_rangeC_EM
  f_st_mk_app f_st_mk_lam f_st_mk_pi f_st_mk_bvar f_st_mk_let f_st_mk_proj f_walk_wrap f_inst_list
  f_st_mk_fvar in
/-- **`openPisC` at every env-pinned knot view `WkE … 32` over the small map**, from field facts, relative to the three named hypotheses. -/
theorem openPisC_wkE_fM [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] [ConLecheX86.F2.Prove.Store.MkApp.FarOK]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
    {k_op k_mf k_il k_rm k_app k_lam k_pi k_bv k_let k_pj k_ww : Nat}
    (h_op : XInfixAt ConLecheX86.Text.F2.fn.ib_open_pis k_op)
    (h_mf : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_fvar k_mf)
    (h_il : XInfixAt ConLecheX86.Text.F2.fn.inst_list k_il)
    (h_rm : XInfixAt ConLecheX86.Text.Version37.fn.inst_rev_m k_rm)
    (h_app : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app k_app)
    (h_lam : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam k_lam)
    (h_pi : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi k_pi)
    (h_bv : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar k_bv)
    (h_let : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let k_let)
    (h_pj : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj k_pj)
    (h_ww : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k_ww)
    (fe : EnvV) (σ0 : RState) (x0 : ConLecheX86.F2.Prove.F7.KImg T.V) (φ0 : Nat) (lim : BitVec 64) :
    (@ConLecheX86.F2.Prove.F11.G0.openPisC _ RState T.I
      (ConLecheX86.F2.Compose.Bridge.WkE T fe σ0 x0 φ0 lim 32)).Meets 0
      (Kraken.Labels.label! "ib_open_pis") := by
  letI : IndCtx RState := T.I
  letI : ConLecheX86.Link.Ind.IndLaw RState := ConLecheX86.F2.Compose.Bridge.dvLaw T
  have G : ConLecheX86.F2.Compose.Bridge.TGen T.V := hV ▸ ConLecheX86.F2.Compose.Bridge.WkGenM.tgenWholeM M L
  exact ib_open_pis_clauses RState (ConLecheX86.F2.Compose.Bridge.WkE T fe σ0 x0 φ0 lim 32) h_op
    (instListWC_of_rangeC_EM T M L hV fe σ0 x0 φ0 lim (dm := 16) (Nat.le_refl 32) (by decide)
      (ConLecheX86.F2.Compose.Bridge.DeclHDM.declWordOK_wholeM M L)
      (fun st0 i0 g dd => instList_dw_f f_st_mk_app f_st_mk_lam f_st_mk_pi
        f_st_mk_bvar f_st_mk_let f_st_mk_proj f_walk_wrap f_inst_list h_il h_rm h_app h_lam h_pi h_bv h_let
        h_pj h_ww (by decide) st0 i0 g dd))
    (ConLecheX86.F2.Compose.Bridge.mkFVarWC_of_mkFVarC_E T G fe σ0 x0 φ0 lim 32 (f_st_mk_fvar h_mf))

include ib_open_pis_clauses instList_dw_f instListWC_of_rangeC_EM
  f_st_mk_app f_st_mk_lam f_st_mk_pi f_st_mk_bvar f_st_mk_let f_st_mk_proj f_walk_wrap f_inst_list
  f_st_mk_fvar in
theorem openPisIC_whole_fM [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] [ConLecheX86.F2.Prove.Store.MkApp.FarOK]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
    {nd : Nat} (hnd : 80 ≤ nd)
    {k_op k_mf k_il k_rm k_app k_lam k_pi k_bv k_let k_pj k_ww : Nat}
    (h_op : XInfixAt ConLecheX86.Text.F2.fn.ib_open_pis k_op)
    (h_mf : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_fvar k_mf)
    (h_il : XInfixAt ConLecheX86.Text.F2.fn.inst_list k_il)
    (h_rm : XInfixAt ConLecheX86.Text.Version37.fn.inst_rev_m k_rm)
    (h_app : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app k_app)
    (h_lam : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam k_lam)
    (h_pi : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi k_pi)
    (h_bv : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar k_bv)
    (h_let : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let k_let)
    (h_pj : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj k_pj)
    (h_ww : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k_ww) :
    (ConLecheX86.F2.Prove.F11.openPisIC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis") :=
  ConLecheX86.F2.Compose.Bridge.openPisIC_of_openPisC T (nw := 32) (by lia)
    (openPisC_wkE_fM ib_open_pis_clauses instList_dw_f instListWC_of_rangeC_EM
      f_st_mk_app f_st_mk_lam f_st_mk_pi f_st_mk_bvar f_st_mk_let f_st_mk_proj f_walk_wrap
      f_inst_list f_st_mk_fvar M L T hV h_op h_mf h_il h_rm h_app h_lam h_pi h_bv h_let h_pj h_ww)

end Fields

end ConLecheX86.F2.Compose.Supply.OpenPisM
