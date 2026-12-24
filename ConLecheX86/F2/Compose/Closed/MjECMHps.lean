import ConLecheX86.F2.Compose.Bridge.RfvDoor
import ConLecheX86.F2.Compose.Bridge.FvarDoor
import ConLecheX86.F2.Prove.Lvl.SplitAll
import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Compose.Bridge.LvlM
import ConLecheX86.F2.Compose.Bridge.B11Lvl
import ConLecheX86.F2.Compose.Bridge.B11Zero
import ConLecheX86.F2.Compose.Bridge.WTgParts
import ConLecheX86.F2.Compose.Values.F2C3
import ConLecheX86.F2.Prove.Lvl.Subst
import ConLecheX86.F2.Prove.Lvl.SubstM
import ConLecheX86.F2.Prove.Lvl.SimpFn
import ConLecheX86.F2.Prove.Lvl.LeqAll
import ConLecheX86.F2.Prove.Lvl.EquivTop
import ConLecheX86.F2.Prove.Lvl.Equiv
import ConLecheX86.F2.Prove.Kept.LeqvGet
import ConLecheX86.F2.Prove.Kept.LeqvPut
import ConLecheX86.F2.Prove.F10.Mk0
import ConLecheX86.F2.Prove.View.Laws.LKeep
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Compose.Bridge.CbcXM
import ConLecheX86.F2.Compose.Closed.MjECM
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq
import ConLecheX86.F2.Prove.Lvl.SubstMText

open Kraken.X64

set_option autoImplicit false

open Kraken.X64.Parser
open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose (Views)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.F2.Compose.Closed.MjECMHps

theorem lvlEquiv_c3 {ro : Program} :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (M : LMap) {L2 : ConLecheX86.Model.Lim2}
      (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
      {k_eqv k_simp k_leq k_succ k_max k_imax k_zero k_get k_put k_subst : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.lvl_equiv k_eqv → XInfixAt ConLecheX86.Text.F2.fn.lvl_simplify k_simp →
      XInfixAt ConLecheX86.F2.Prove.Lvl.Leq.leqText k_leq → XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lsucc k_succ →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lmax k_max → XInfixAt ConLecheX86.Text.Version37.fn.st_mk_limax k_imax →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lzero k_zero → XInfixAt ConLecheX86.Text.F2.fn.leqv_get k_get →
      XInfixAt ConLecheX86.Text.F2.fn.leqv_put k_put → XInfixAt ConLecheX86.Text.Version37.fn.lvl_subst_m k_subst →
      ∀ (n : Nat), (ConLecheX86.F2.Prove.F7.lvlEquivC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) n).Meets 0
        (Kraken.Labels.label! "lvl_equiv") := by
  intro _ _ M L2 L k_eqv k_simp k_leq k_succ k_max k_imax k_zero k_get k_put k_subst
    h_eqv h_simp h_leq h_succ h_max h_imax h_zero h_get h_put h_subst n
  have nsucc := ConLecheX86.F2.Compose.Values.F2C3.st_mk_lsucc_c3 (ro := ro) h_succ
  have nmax := ConLecheX86.F2.Compose.Values.F2C3.st_mk_lmax_c3 (ro := ro) h_max
  have nimax := ConLecheX86.F2.Compose.Values.F2C3.st_mk_limax_c3 (ro := ro) h_imax
  have nzero := ConLecheX86.F2.Compose.Values.F2C3.st_mk_lzero_c3 (ro := ro) h_zero
  refine ConLecheX86.F2.Compose.Bridge.LvlM.lvl_equiv_meetsK_closedM M L (fun vi0 => ?_) n
  have G := ConLecheX86.F2.Compose.Bridge.genPartG vi0
  have hsucc := ConLecheX86.F2.Compose.Bridge.B11.mkLSuccVC_of_native G nsucc (d := 0)
  have hmax := ConLecheX86.F2.Compose.Bridge.B11.mkLMaxVC_of_native G nmax (d := 0)
  have himax := ConLecheX86.F2.Compose.Bridge.B11.mkLIMaxVC_of_native G nimax (d := 0)
  have hzero := ConLecheX86.F2.Compose.Bridge.B11.mkLZeroVC2_of_native G nzero (d := 0)
  have hsubst := ConLecheX86.F2.Prove.Lvl.SubstM.lvl_subst_m_meets h_subst _ hsucc hmax himax
  have hkeep : ConLecheX86.F2.Prove.Lvl.LvlC.LKeep (ConLecheX86.F2.Compose.Bridge.wTg vi0) :=
    ConLecheX86.F2.Compose.Bridge.LvlM.lkeep_wTg ConLecheX86.F2.Prove.View.lkeep_storeT vi0
  have hsimp := ConLecheX86.F2.Prove.Lvl.Simp.lvl_simplify_meets h_simp hsucc hmax himax hkeep
  have hcore := ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq.split_llq h_leq hsimp hsubst hzero hsucc hmax himax
  exact ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq.equiv_llq h_leq h_eqv
    (ConLecheX86.F2.Prove.Kept.LeqvGet.leqv_get_meets_f2 h_get)
    (ConLecheX86.F2.Prove.Kept.LeqvPut.leqv_put_meets_f2 h_put) hsimp hcore

theorem left_c3
    (h_ipw : ∀ [XHost] {ro : Program} [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro]
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (_hM : M.Is Lb) (V : ConLecheX86.F2.Compose.Views)
      (T : ConLecheX86.F2.Prove.F11.TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL → ∀ (nd : Nat), 32 ≤ nd →
      (ConLecheX86.F2.Prove.F11.InstPis.ipwEC T nd).Meets 0 (Kraken.Labels.label! "ib_inst_pis_with"))
    {ro : Program} : ConLecheX86.F2.Compose.Closed.MjECM.Left ro where
  ipw := by
    intro _ _ M Lb hM V T hV nd h16
    exact h_ipw (ro := ro) M hM V T hV nd h16
  lvlEquiv := lvlEquiv_c3 (ro := ro)
  replaceFVarsIC_wholeM := @ConLecheX86.F2.Compose.Bridge.RfvTwo.replaceFVarsIC_of_door
  fvarRangeIC_wholeM := @ConLecheX86.F2.Compose.Bridge.FvarTwo.fvarRangeIC_of_door

/-- **`hps_at`'s binder `cbcX_c3M`, word for word**,
relative only to `h_ipw`; the knot enters as the binder's own premise `_F`. -/
theorem cbcX_c3M_hps
    (h_ipw : ∀ [XHost] {ro : Program} [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro]
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (_hM : M.Is Lb) (V : ConLecheX86.F2.Compose.Views)
      (T : ConLecheX86.F2.Prove.F11.TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL → ∀ (nd : Nat), 32 ≤ nd →
      (ConLecheX86.F2.Prove.F11.InstPis.ipwEC T nd).Meets 0 (Kraken.Labels.label! "ib_inst_pis_with")) :
    ∀ {ro : Program} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (_hM : M.Is Lb)
      (V : ConLecheX86.F2.Compose.Views) [XHost] [HostOf ConLecheX86.Text.Version37.code ro]
      (_F : ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL),
      ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V) (nd : Nat),
        432 ≤ nd →
        (ConLecheX86.F2.Prove.F11.G4.P4.cbcXC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) L (nd + 96)).Meets 0
          (Kraken.Labels.label! "ib_check_block_classes") := by
  intro ro M Lb hM V _ _ F
  exact ConLecheX86.F2.Compose.Closed.MjECM.cbcX_c3M_left (ro := ro) M hM V (left_c3 @h_ipw) F

end ConLecheX86.F2.Compose.Closed.MjECMHps
