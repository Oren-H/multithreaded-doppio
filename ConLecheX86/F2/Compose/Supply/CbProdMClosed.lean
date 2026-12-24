import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Supply.CbProdM
import ConLecheX86.F2.Compose.Supply.CbProdMPs
import ConLecheX86.F2.Prove.F11.Tbl.SpbProof
import ConLecheX86.F2.Compose.PartExtTop.TheTier
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Compose.F5WalkText

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Drv
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Supply.CbProdMClosed

theorem cb_spbM {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {code ro : Program}
    {V : ConLecheX86.F2.Compose.Views}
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
        (Kraken.Labels.label! "ib_struct_proj_bodies") :=
  ConLecheX86.F2.Compose.Supply.CbProdM.cb_spbM (code := code) (ro := ro)
    (ib_struct_proj_bodies_meets := @ConLecheX86.F2.Prove.F11.Tbl.Spb.ib_struct_proj_bodies_meets) (instLift_of_callees := @ConLecheX86.F2.Compose.F5Walk.instLift_of_callees)
    (P_ib_alloc := P_ib_alloc) (P_ib_strip_pis := P_ib_strip_pis) (P_st_mk_bvar := P_st_mk_bvar) (P_st_mk_proj := P_st_mk_proj) (P_inst_lift := P_inst_lift) (P_lift_loose := P_lift_loose) (P_st_mk_app := P_st_mk_app) (P_st_mk_lam := P_st_mk_lam) (P_st_mk_pi := P_st_mk_pi) (P_st_mk_let := P_st_mk_let) (P_walk_wrap := P_walk_wrap) (t_spb := t_spb)

end ConLecheX86.F2.Compose.Supply.CbProdMClosed
