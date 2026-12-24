import ConLecheX86Text.Version37
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Supply.CbPsPortsM
import ConLecheX86.F2.Compose.Supply.OpenPisM
import ConLecheX86.F2.Compose.Supply.Part117
import ConLecheX86.F2.Compose.Supply.PartF
import ConLecheX86.F2.Compose.Bridge.InstListWEM
import ConLecheX86.F2.Compose.Closed.IpwMDis
import ConLecheX86.F2.Prove.F11.NestN.Nctx
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkLam
import ConLecheX86.F2.Prove.Store.MkPi
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Prove.Store.MkLet2
import ConLecheX86.F2.Prove.Store.MkProj2
import ConLecheX86.F2.Prove.Store.GenMkFull2
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.F5.InstListText

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Model (Lim2)
open ConLecheX86.F2.Prove.F11 (TierI)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.F7 (cStackSlack)

namespace ConLecheX86.F2.Compose.Supply.CtxDis

theorem ib_block_nest_ctx_meets_room_paid : ∀ [XHost] (T : TierI) {k : Nat},
    XInfixAt ConLecheX86.Text.F2.fn.ib_block_nest_ctx k →
    ∀ (FA : ConLecheX86.Prove.F11.RO → BitVec 64 → ConLecheX86.Model.Ind.BlockShape → Prop)
      (nd n0 n1 n2 n3 n4 : Nat),
    max n0 (max n1 (max n2 (max n3 n4))) ≤ nd → n2 + 64 ≤ cStackSlack → n3 + 64 ≤ cStackSlack →
    (ConLecheX86.F2.Prove.F11.G2.allocIC T n0).Meets 0 (Kraken.Labels.label! "ib_alloc") →
    (ConLecheX86.F2.Prove.F11.openPisIC T n1).Meets 0 (Kraken.Labels.label! "ib_open_pis") →
    (ConLecheX86.F2.Prove.F11.Leaf.paramLevelsG T n2).Meets 0 (Kraken.Labels.label! "ib_param_levels") →
    (ConLecheX86.F2.Prove.F11.G2.flagsAtG T FA n3).Meets 0 (Kraken.Labels.label! "ib_flags_at") →
    (ConLecheX86.F2.Prove.F11.Nest.holesC T n4).Meets 0 (Kraken.Labels.label! "ib_nest_holes") →
    (ConLecheX86.F2.Prove.F11.NestN.Nctx.ctxC T FA nd).Meets 0 (Kraken.Labels.label! "ib_block_nest_ctx") := by
  intro X T k hk FA nd n0 n1 n2 n3 n4 hj h2 h3 hal hop hpl hfl hho
  exact @ConLecheX86.F2.Prove.F11.NestN.Nctx.ib_block_nest_ctx_meets_room X T k hk FA nd n0 n1 n2 n3 n4 hj h2 h3
    hal hop hpl hfl hho

theorem openPisIC_whole_fM_paid : ∀ [XHost]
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
      XInfixAt ConLecheX86.Text.F2.fn.inst_list k → XInfixAt ConLecheX86.Text.Version37.fn.inst_rev_m k' →
      ConLecheX86.F2.Prove.Walk.CalleesM T dm →
      (∀ dd', (ConLecheX86.F2.Prove.Walk.goMC T dm true dd').Meets dd' (Kraken.Labels.label! "inst_rev_go_m") ∧
        (ConLecheX86.F2.Prove.Walk.GoP.goPC T dm dd').Meets dd' (Kraken.Labels.label! "inst_rev_go_p")) →
      ∀ (g : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (dd : Nat), (ConLecheX86.F2.Prove.Walk.Range.rangeC (ConLecheX86.F2.Prove.Kept.MemoTable.imT T g) dm dd).Meets dd (Kraken.Labels.label! "inst_list"))
    (_f_st_mk_fvar : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_fvar k →
      ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] [ConLecheX86.F2.Prove.Store.MkApp.FarOK]
    (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : TierI),
    T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L → ∀ {nd : Nat}, 80 ≤ nd →
    ∀ {k_op k_mf k_il k_rm k_app k_lam k_pi k_bv k_let k_pj k_ww : Nat},
    XInfixAt ConLecheX86.Text.F2.fn.ib_open_pis k_op → XInfixAt ConLecheX86.Text.Version37.fn.st_mk_fvar k_mf →
    XInfixAt ConLecheX86.Text.F2.fn.inst_list k_il → XInfixAt ConLecheX86.Text.Version37.fn.inst_rev_m k_rm →
    XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app k_app → XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam k_lam →
    XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi k_pi → XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar k_bv →
    XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let k_let → XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj k_pj →
    XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k_ww →
    (ConLecheX86.F2.Prove.F11.openPisIC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis") := by
  intro X
  exact @ConLecheX86.F2.Compose.Supply.OpenPisM.openPisIC_whole_fM X
    (by
      intro Y
      exact @ConLecheX86.F2.Compose.Supply.Part117.ib_open_pis_clauses Y)
    (by
      intro Y
      exact @ConLecheX86.F2.Compose.Supply.Part117.instList_dw_f Y)
    (by
      intro Y
      exact @ConLecheX86.F2.Compose.Bridge.instListWC_of_rangeC_EM Y)

theorem ib_inst_pis_with_c3M_paid : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
    (M : LMap) {Lb : Nat}, M.Is Lb → ∀ {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : TierI),
    T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L → ∀ (nd : Nat), 32 ≤ nd →
    (ConLecheX86.F2.Prove.F11.InstPis.ipwC T nd).Meets 0 (Kraken.Labels.label! "ib_inst_pis_with") := by
  intro X H M Lb hM L2 L T hV nd h
  exact @ConLecheX86.F2.Compose.Closed.IpwMDis.ib_inst_pis_with_c3M_closed X H M Lb hM L2 L T hV nd h

theorem ctxC_c3M_closed_dis :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (_hM : M.Is Lb) (V : ConLecheX86.F2.Compose.Views)
      (T : ConLecheX86.F2.Prove.F11.TierI), T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL →
      ∀ (nd : Nat), 128 ≤ nd →
      (ConLecheX86.F2.Prove.F11.NestN.Nctx.ctxC T ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView nd).Meets 0
        (Kraken.Labels.label! "ib_block_nest_ctx") := by
  intro X H M Lb hM V T hV nd h
  exact ConLecheX86.F2.Compose.Supply.CbPsPortsM.ctxC_c3M_closed
    (ib_block_nest_ctx_meets_room := @ib_block_nest_ctx_meets_room_paid)
    (openPisIC_whole_fM := @openPisIC_whole_fM_paid)
    (ib_inst_pis_with_c3M := @ib_inst_pis_with_c3M_paid)
    M hM V T hV nd h

end ConLecheX86.F2.Compose.Supply.CtxDis
