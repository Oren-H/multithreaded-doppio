import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.TierF11
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.CutTieC3
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F11.G4.P3SpecSF
import ConLecheX86.F2.Prove.F11.G4.PartFeR
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Compose.Bridge.Ovl
import ConLecheX86.F2.Compose.Bridge.OvlM
import ConLecheX86.F2.Prove.Env.OvlPush
import ConLecheX86.F2.Prove.F11.G0.Alloc
import ConLecheX86.F2.Prove.F11.TpdE
import ConLecheX86.F2.Prove.F11.Tpd3Hlb
import ConLecheX86.F2.Prove.F11.DmatchTcmEC
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarLimit
import ConLecheX86.F2.Compose.Bridge.SatWalk
import ConLecheX86.F2.Prove.F11.G4.P3NfsE
import ConLecheX86.F2.Prove.Lvl.EquivC
import ConLecheX86.F2.Prove.Lvl.EquivN
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Prove.F5c.CalleesC
import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Leaf.FamTele
import ConLecheX86.F2.Compose.Closed.ib_pi_result
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.FormerTyOut
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Compose.Bridge.FoundLiveW
import ConLecheX86.F2.Compose.Bridge.B21
import ConLecheX86.F2.Compose.Bridge.PartB21M
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Prove.F11.G4T.ClassesCtorsFinal
import ConLecheX86.F2.Prove.F11.G4T.ClassesCtorsOpenEnv
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Compose.Bridge.OpenPisEC
import ConLecheX86.F2.Prove.F11.InstPisWithEnv
import ConLecheX86.F2.Compose.Closed.PartCallees
import ConLecheX86.F2.Prove.F11.G4T.MinorSlot
import ConLecheX86.F2.Prove.F11.G0.PiBinders
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.Hand.F2.Compose.TierF11R
import ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq
import ConLecheX86.F2.Prove.F11.G4T.FormerTyOutText
import ConLecheX86.F2.Prove.F11.Leaf.FamTeleText
import ConLecheX86.F2.Prove.F11.G0.PiBindersText
import ConLecheX86.F2.Compose.Bridge.B21Text
import ConLecheX86.F2.Prove.F11.G4.FeRText
import ConLecheX86.F2.Prove.Env.OvlPushText
import ConLecheX86.F2.Prove.Env.EnvFindText

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose (Views)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full)

namespace ConLecheX86.F2.Compose.Supply.G4ClassesM

/-! ## `ib_class_fe_r` (premise `hfe`) -/

theorem feRC_tierOfM [XHost] {ro : Program} [HostOf ConLecheX86.Text.Version37.code ro]
    (M : LMap) (V : Views) (nd : Nat)
    (crecMake_meets_any : ∀ (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH)
      (I : IndCtx RState) (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
      (hN : ∀ S B x, SepProp.NoRO
        (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
      (CR : ConLecheX86.Prove.Env.EnvImg → BitVec 64 → CInfoH → Prop)
      (_hCR : ∀ e r c, ConLecheX86.Prove.F11.Blk.CR0 e r c → CR e r c) (nd : Nat) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_crec_make k →
      (ConLecheX86.F2.Prove.F11.G2.crecMakeIC (ConLecheX86.F2.Prove.F11.Blk.envTier W K I hI hN) CR nd).Meets 0
        (Kraken.Labels.label! "ib_crec_make")) :
    (ConLecheX86.F2.Prove.F11.G4.P3.ClassFeR.feRC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
      (Kraken.Labels.label! "ib_class_fe_r") := by
  obtain ⟨k, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_class_fe_r
  obtain ⟨k_al, h_al⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_alloc
  obtain ⟨k_cm, h_cm⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_crec_make
  obtain ⟨k_op, h_op⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ovl_push
  obtain ⟨_, h_xe⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_x2_ends
  exact ConLecheX86.F2.Prove.F11.G4.P3.FeR.ib_class_fe_r_meets (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hk nd
    ConLecheX86.Prove.F11.Blk.CR0
    (ConLecheX86.F2.Prove.F11.G0.Alloc.ib_alloc_meets_f2 h_al)
    (crecMake_meets_any (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M V).cells_noRO
      ConLecheX86.Prove.F11.Blk.CR0 (fun _ _ _ h => h) nd h_cm)
    (ConLecheX86.F2.Compose.Bridge.ovlPushIC_of_ovlPushC V.L2 (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M V).cells_noRO
      (ConLecheX86.F2.Compose.Bridge.OvlM.ovlLaws_wholeM M V.WL) ConLecheX86.Prove.F11.Blk.CR0
      (fun _ _ _ h => h) nd
      (ConLecheX86.F2.Prove.Env.OvlPush.ovl_push_meets h_op h_xe))

/-! ## `ib_target_params_defeq` and `ib_classes_nfs` (premise `hnfs`) -/

theorem tpdEC_tierOfM [XHost] {ro : Program} [HostOf ConLecheX86.Text.Version37.code ro]
    (M : LMap) (V : Views)
    (hhlb : (ConLecheX86.F2.Prove.F11.hlbInK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 0).Meets 0
      (Kraken.Labels.label! "has_loose_bvar_in"))
    (hfr : (ConLecheX86.F2.Prove.F11.fvarRangeK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 112).Meets 0
      (Kraken.Labels.label! "ib_fvar_range"))
    (hrc : (ConLecheX86.F2.Prove.F11.replaceCanonK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 80).Meets 0
      (Kraken.Labels.label! "ib_replace_fvars"))
    (habs : (ConLecheX86.F2.Prove.F11.TargetAbs.targetAbsK (ConLecheX86.F2.Compose.TierM.tierOfMR M V)).Meets 0
      (Kraken.Labels.label! "ib_target_abs"))
    (hinf : (ConLecheX86.F2.Prove.F7.inferC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Prove.F7.fuelTop).Meets 0
      (Kraken.Labels.label! "infer"))
    (hdq : (ConLecheX86.F2.Prove.F7.defeqC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Prove.F7.fuelTop).Meets 0
      (Kraken.Labels.label! "defeq")) :
    (ConLecheX86.F2.Prove.F11.Dmatch.TcmEC.tpdEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 320).Meets 0
      (Kraken.Labels.label! "ib_target_params_defeq") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_IbTpd1_ib_target_params_defeq
  have hta : 128 + ConLecheX86.Prove.F11.TargetAbs.taNeed ≤ 320 := by
    unfold ConLecheX86.Prove.F11.TargetAbs.taNeed; lia
  exact ConLecheX86.F2.Prove.F11.PartTpd.ib_target_params_defeq_meets_env
    (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hk 320 0 112 80
    (by lia) (by lia) (by lia) hta hhlb hfr hrc habs hinf hdq
    (by
      intro st img tv hok hwf h E hd
      exact ConLecheX86.Prove.Store.storeT2_decode_bvarBound hwf.toWF hok hd)
    (ConLecheX86.F2.Compose.Bridge.SatWalk.bvarB_sat_ok _)

theorem nfsEC_tierOfM [XHost] {ro : Program} [HostOf ConLecheX86.Text.Version37.code ro]
    (M : LMap) (V : Views) (n : Nat) (hn : 464 ≤ n)
    (nfs_supply_c3 : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) (n : Nat), 464 ≤ n →
      (ConLecheX86.F2.Prove.F11.lvlEqListK T 96).Meets 0 (Kraken.Labels.label! "lvl_equiv_list") →
      (ConLecheX86.F2.Prove.F7.mkFVarK T.V 0).Meets 0 (Kraken.Labels.label! "st_mk_fvar") →
      (ConLecheX86.F2.Prove.F11.Dmatch.TcmEC.tpdEC T 320).Meets 0
        (Kraken.Labels.label! "ib_target_params_defeq") →
      (ConLecheX86.F2.Prove.F11.G4.P3.ClassesNfsE.nfsEC T n).Meets 0 (Kraken.Labels.label! "ib_classes_nfs"))
    (lvlEqListK_of_equivListK : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) {nd d : Nat} {e : Int64}, 96 ≤ nd →
      (ConLecheX86.F2.Prove.Lvl.Equiv.equivListK T.V ConLecheX86.Prove.F7.fuelTop).Meets d e →
      (ConLecheX86.F2.Prove.F11.lvlEqListK T nd).Meets d e)
    (equivListNC_wTg_c3 : ∀ (vi0 : ConLecheX86.Prove.Store.StoreTImg),
      (ConLecheX86.F2.Prove.Lvl.EquivN.equivListNC (ConLecheX86.Hand.Prove.Lvl.LlqT.llqT (ConLecheX86.F2.Compose.Bridge.wTg vi0))).Meets 0
        (Kraken.Labels.label! "lvl_equiv_list"))
    (lvl_equiv_list_meetsK_closedM : ∀ (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2),
      (∀ vi0 : ConLecheX86.Prove.Store.StoreTImg,
        (ConLecheX86.F2.Prove.Lvl.EquivN.equivListNC (ConLecheX86.Hand.Prove.Lvl.LlqT.llqT (ConLecheX86.F2.Compose.Bridge.wTg vi0))).Meets 0
          (Kraken.Labels.label! "lvl_equiv_list")) →
      ∀ (n : Nat),
      (ConLecheX86.F2.Prove.Lvl.Equiv.equivListK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) n).Meets 0
        (Kraken.Labels.label! "lvl_equiv_list"))
    (hfv : (ConLecheX86.F2.Prove.F7.mkFVarK (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V 0).Meets 0
      (Kraken.Labels.label! "st_mk_fvar"))
    (hhlb : (ConLecheX86.F2.Prove.F11.hlbInK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 0).Meets 0
      (Kraken.Labels.label! "has_loose_bvar_in"))
    (hfr : (ConLecheX86.F2.Prove.F11.fvarRangeK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 112).Meets 0
      (Kraken.Labels.label! "ib_fvar_range"))
    (hrc : (ConLecheX86.F2.Prove.F11.replaceCanonK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 80).Meets 0
      (Kraken.Labels.label! "ib_replace_fvars"))
    (habs : (ConLecheX86.F2.Prove.F11.TargetAbs.targetAbsK (ConLecheX86.F2.Compose.TierM.tierOfMR M V)).Meets 0
      (Kraken.Labels.label! "ib_target_abs"))
    (hinf : (ConLecheX86.F2.Prove.F7.inferC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Prove.F7.fuelTop).Meets 0
      (Kraken.Labels.label! "infer"))
    (hdq : (ConLecheX86.F2.Prove.F7.defeqC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Prove.F7.fuelTop).Meets 0
      (Kraken.Labels.label! "defeq")) :
    (ConLecheX86.F2.Prove.F11.G4.P3.ClassesNfsE.nfsEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) n).Meets 0
      (Kraken.Labels.label! "ib_classes_nfs") :=
  nfs_supply_c3 (ConLecheX86.F2.Compose.TierM.tierOfMR M V) n hn
    (lvlEqListK_of_equivListK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) (Nat.le_refl 96)
      (lvl_equiv_list_meetsK_closedM M V.WL
        (fun vi0 => equivListNC_wTg_c3 vi0) ConLecheX86.Prove.F7.fuelTop))
    hfv (tpdEC_tierOfM (ro := ro) M V hhlb hfr hrc habs hinf hdq)

/-! ## `ib_class_former_ty` (premise `hft`) -/

theorem ilpCallees [XHost] {ro : Program} [HostOf ConLecheX86.Text.Version37.code ro]
    (V : Views)
    (f5c_callees_wTg_dw_supplied : ∀ {dm : Nat}
      {k_app k_lam k_pi k_sort k_const k_fvar k_let k_proj k_llist k_wrap : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app k_app →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam k_lam →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi k_pi →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_sort k_sort →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_const k_const →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_fvar k_fvar →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let k_let →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj k_proj →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_llist k_llist →
      XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k_wrap →
      ∀ {k_subst k_ls k_lm k_li : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.lvl_subst k_subst →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lsucc k_ls →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lmax k_lm →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_limax k_li →
      dm + 128 ≤ ConLecheX86.Prove.F7.cStackSlack →
      ∀ i0 : ConLecheX86.Prove.Store.StoreTImg,
        ConLecheX86.F2.Prove.F5c.Callees
          (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)) dm) :
    ∀ i0, ConLecheX86.F2.Prove.F5c.Callees
      (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)) 0 := by
  obtain ⟨_, h_app⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_app
  obtain ⟨_, h_lam⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_lam
  obtain ⟨_, h_pi⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_pi
  obtain ⟨_, h_sort⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_mk_sort
  obtain ⟨_, h_const⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_mk_const
  obtain ⟨_, h_fvar⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_mk_fvar
  obtain ⟨_, h_let⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_let
  obtain ⟨_, h_proj⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_proj
  obtain ⟨_, h_llist⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F1Fast1_st_mk_llist
  obtain ⟨_, h_wrap⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_walk_wrap
  obtain ⟨_, h_subst⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_Lvl1_lvl_subst
  obtain ⟨_, h_ls⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_mk_lsucc
  obtain ⟨_, h_lm⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_mk_lmax
  obtain ⟨_, h_li⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_mk_limax
  exact f5c_callees_wTg_dw_supplied (dm := 0)
    h_app h_lam h_pi h_sort h_const h_fvar h_let h_proj h_llist h_wrap h_subst h_ls h_lm h_li
    (by unfold ConLecheX86.Prove.F7.cStackSlack; lia)

/-- **`inst_lparams` in the tier's knot form at the map**, every link, every `nI ≥ 32`: `ilpXK_of_fieldM`
(named hypothesis) at the map's tier,
its field by `inst_lparams_meets` (named hypothesis), its callees by `ilpCallees`. -/
theorem instLPXK_tierOfM [XHost] {ro : Program} [HostOf ConLecheX86.Text.Version37.code ro]
    (M : LMap) (V : Views)
    (f5c_callees_wTg_dw_supplied : ∀ {dm : Nat}
      {k_app k_lam k_pi k_sort k_const k_fvar k_let k_proj k_llist k_wrap : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app k_app →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam k_lam →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi k_pi →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_sort k_sort →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_const k_const →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_fvar k_fvar →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let k_let →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj k_proj →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_llist k_llist →
      XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k_wrap →
      ∀ {k_subst k_ls k_lm k_li : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.lvl_subst k_subst →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lsucc k_ls →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lmax k_lm →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_limax k_li →
      dm + 128 ≤ ConLecheX86.Prove.F7.cStackSlack →
      ∀ i0 : ConLecheX86.Prove.Store.StoreTImg,
        ConLecheX86.F2.Prove.F5c.Callees
          (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)) dm)
    (inst_lparams_meets : ∀ {T : ConLecheX86.Prove.Store.Tables2} {dm k : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.inst_lparams k → ConLecheX86.F2.Prove.F5c.Callees T dm →
      (ConLecheX86.F2.Prove.F5c.ilpC T).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (ilpXK_of_fieldM : (∀ {T : ConLecheX86.Prove.Store.Tables2} {dm k : Nat},
        XInfixAt ConLecheX86.Text.Version37.fn.inst_lparams k → ConLecheX86.F2.Prove.F5c.Callees T dm →
        (ConLecheX86.F2.Prove.F5c.ilpC T).Meets 0 (Kraken.Labels.label! "inst_lparams")) →
      ∀ {k_ilp dm : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.inst_lparams k_ilp →
      (∀ i0, ConLecheX86.F2.Prove.F5c.Callees
        (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)) dm) →
      ∀ (M : LMap) {L2 : Lim2} (Lw : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw →
      ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) {n : Nat}, 32 ≤ n →
      (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T L n).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V) (nI : Nat)
    (hnI : 32 ≤ nI) :
    (ConLecheX86.F2.Prove.F11.Leaf.instLPXK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) L nI).Meets 0
      (Kraken.Labels.label! "inst_lparams") := by
  obtain ⟨_, p_ilp⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_G5c1_inst_lparams
  exact ilpXK_of_fieldM (fun hk c => inst_lparams_meets hk c) p_ilp
    (ilpCallees (ro := ro) V f5c_callees_wTg_dw_supplied)
    M V.WL (ConLecheX86.F2.Compose.TierM.tierOfMR M V) (ConLecheX86.F2.Compose.TierM.theTierM_V_wholeR M V.WL) L hnI

theorem famTeleXK_tierOfM [XHost] {ro : Program} [HostOf ConLecheX86.Text.Version37.code ro]
    (M : LMap) (V : Views) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V)
    (nd : Nat) (hnd : 112 ≤ nd)
    (ib_whnf_tele_closed : ∀ {code ro : Program} [ConLecheX86.Compose.HostOf code ro]
      (_P_ib_alloc : ConLecheX86.Text.F2.fn.ib_alloc <:+: code) (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat}
      (_hk : XInfixAt ConLecheX86.Text.Version37.fn.ib_whnf_tele k) (c nd : Nat) (_hnd : 48 + c ≤ nd)
      (_hwh : (ConLecheX86.F2.Prove.F7.whnfC T.V T.K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "whnf"))
      (_hfv : (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK T c).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
      (_hi1 : (ConLecheX86.F2.Prove.F11.Leaf.inst1IK T c).Meets 0 (Kraken.Labels.label! "inst1_m")),
      (ConLecheX86.F2.Prove.F11.Leaf.whnfTeleK T nd).Meets 0 (Kraken.Labels.label! "ib_whnf_tele"))
    (ib_close_tele_closed : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat}
      (_hk : XInfixAt ConLecheX86.Text.F2.fn.ib_close_tele k) (c nd : Nat) (_hnd : 40 ≤ nd)
      (_hc : c + 64 ≤ ConLecheX86.Prove.F7.cStackSlack)
      (_har : (ConLecheX86.F2.Prove.F11.Leaf.absRangeK T c).Meets 0 (Kraken.Labels.label! "abs_range"))
      (_hpi : (ConLecheX86.F2.Prove.F11.Leaf.mkPiK T c).Meets 0 (Kraken.Labels.label! "st_mk_pi")),
      (ConLecheX86.F2.Prove.F11.Leaf.closeTeleG T nd).Meets 0 (Kraken.Labels.label! "ib_close_tele"))
    (hwh : (ConLecheX86.F2.Prove.F7.whnfC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
      (Kraken.Labels.label! "whnf"))
    (hfvI : (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 32).Meets 0
      (Kraken.Labels.label! "st_mk_fvar"))
    (hi1 : (ConLecheX86.F2.Prove.F11.Leaf.inst1IK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 32).Meets 0
      (Kraken.Labels.label! "inst1_m"))
    (hms : (ConLecheX86.F2.Prove.F11.Leaf.mkSortK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 80).Meets 0
      (Kraken.Labels.label! "st_mk_sort"))
    (har : (ConLecheX86.F2.Prove.F11.Leaf.absRangeK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 112).Meets 0
      (Kraken.Labels.label! "abs_range"))
    (hpi : (ConLecheX86.F2.Prove.F11.Leaf.mkPiK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 112).Meets 0
      (Kraken.Labels.label! "st_mk_pi")) :
    ∀ mode : ConLeche.CheckMode,
      (ConLecheX86.F2.Prove.F11.Leaf.famTeleXK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) mode L nd).Meets 0
        (Kraken.Labels.label! "ib_family_telescope") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11Fam1_ib_family_telescope
  obtain ⟨_, h_wt⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11Leaf1_ib_whnf_tele
  obtain ⟨_, h_cl⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11Leaf1_ib_close_tele
  exact ConLecheX86.F2.Prove.F11.Leaf.FamTele.ib_family_telescope_meets (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
    L hk 80 nd (by lia)
    (@ConLecheX86.F2.Compose.Closed.ib_pi_result_closed _ ConLecheX86.Text.Version37.code ro _
      ConLecheX86.F2.Compose.Placed3.inf3t_F11G0_1_ib_strip_pis RState (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I)
    (ib_whnf_tele_closed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11G0_1_ib_alloc
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V) h_wt 32 80 (by lia) hwh hfvI hi1)
    hms
    (ib_close_tele_closed (ConLecheX86.F2.Compose.TierM.tierOfMR M V) h_cl 112 80 (by lia)
      (by simp only [ConLecheX86.Prove.F7.cStackSlack]; lia) har hpi)

theorem formerTyC_tierOfM [XHost] {ro : Program} [HostOf ConLecheX86.Text.Version37.code ro]
    (M : LMap) (V : Views) (nB nF nI : Nat) (hnF : 112 ≤ nF) (hnI : 32 ≤ nI)
    (f5c_callees_wTg_dw_supplied : ∀ {dm : Nat}
      {k_app k_lam k_pi k_sort k_const k_fvar k_let k_proj k_llist k_wrap : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app k_app →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam k_lam →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi k_pi →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_sort k_sort →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_const k_const →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_fvar k_fvar →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let k_let →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj k_proj →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_llist k_llist →
      XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k_wrap →
      ∀ {k_subst k_ls k_lm k_li : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.lvl_subst k_subst →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lsucc k_ls →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lmax k_lm →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_limax k_li →
      dm + 128 ≤ ConLecheX86.Prove.F7.cStackSlack →
      ∀ i0 : ConLecheX86.Prove.Store.StoreTImg,
        ConLecheX86.F2.Prove.F5c.Callees
          (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)) dm)
    (inst_lparams_meets : ∀ {T : ConLecheX86.Prove.Store.Tables2} {dm k : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.inst_lparams k → ConLecheX86.F2.Prove.F5c.Callees T dm →
      (ConLecheX86.F2.Prove.F5c.ilpC T).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (ilpXK_of_fieldM : (∀ {T : ConLecheX86.Prove.Store.Tables2} {dm k : Nat},
        XInfixAt ConLecheX86.Text.Version37.fn.inst_lparams k → ConLecheX86.F2.Prove.F5c.Callees T dm →
        (ConLecheX86.F2.Prove.F5c.ilpC T).Meets 0 (Kraken.Labels.label! "inst_lparams")) →
      ∀ {k_ilp dm : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.inst_lparams k_ilp →
      (∀ i0, ConLecheX86.F2.Prove.F5c.Callees
        (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)) dm) →
      ∀ (M : LMap) {L2 : Lim2} (Lw : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw →
      ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) {n : Nat}, 32 ≤ n →
      (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T L n).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (ib_whnf_tele_closed : ∀ {code ro : Program} [ConLecheX86.Compose.HostOf code ro]
      (_P_ib_alloc : ConLecheX86.Text.F2.fn.ib_alloc <:+: code) (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat}
      (_hk : XInfixAt ConLecheX86.Text.Version37.fn.ib_whnf_tele k) (c nd : Nat) (_hnd : 48 + c ≤ nd)
      (_hwh : (ConLecheX86.F2.Prove.F7.whnfC T.V T.K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "whnf"))
      (_hfv : (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK T c).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
      (_hi1 : (ConLecheX86.F2.Prove.F11.Leaf.inst1IK T c).Meets 0 (Kraken.Labels.label! "inst1_m")),
      (ConLecheX86.F2.Prove.F11.Leaf.whnfTeleK T nd).Meets 0 (Kraken.Labels.label! "ib_whnf_tele"))
    (ib_close_tele_closed : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat}
      (_hk : XInfixAt ConLecheX86.Text.F2.fn.ib_close_tele k) (c nd : Nat) (_hnd : 40 ≤ nd)
      (_hc : c + 64 ≤ ConLecheX86.Prove.F7.cStackSlack)
      (_har : (ConLecheX86.F2.Prove.F11.Leaf.absRangeK T c).Meets 0 (Kraken.Labels.label! "abs_range"))
      (_hpi : (ConLecheX86.F2.Prove.F11.Leaf.mkPiK T c).Meets 0 (Kraken.Labels.label! "st_mk_pi")),
      (ConLecheX86.F2.Prove.F11.Leaf.closeTeleG T nd).Meets 0 (Kraken.Labels.label! "ib_close_tele"))
    (hwh : (ConLecheX86.F2.Prove.F7.whnfC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
      (Kraken.Labels.label! "whnf"))
    (hfvI : (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 32).Meets 0
      (Kraken.Labels.label! "st_mk_fvar"))
    (hi1 : (ConLecheX86.F2.Prove.F11.Leaf.inst1IK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 32).Meets 0
      (Kraken.Labels.label! "inst1_m"))
    (hms : (ConLecheX86.F2.Prove.F11.Leaf.mkSortK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 80).Meets 0
      (Kraken.Labels.label! "st_mk_sort"))
    (har : (ConLecheX86.F2.Prove.F11.Leaf.absRangeK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 112).Meets 0
      (Kraken.Labels.label! "abs_range"))
    (hpi : (ConLecheX86.F2.Prove.F11.Leaf.mkPiK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 112).Meets 0
      (Kraken.Labels.label! "st_mk_pi")) :
    ∀ mode : ConLeche.CheckMode,
      (ConLecheX86.F2.Prove.F11.G4T.FSpec.formerTyC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) mode nB nF nI).Meets 0
        (Kraken.Labels.label! "ib_class_former_ty") := by
  intro mode
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11G4T1_ib_class_former_ty
  obtain ⟨_, hkb⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_bvar
  obtain ⟨_, hke⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_G6a1_env_find
  exact ConLecheX86.F2.Prove.F11.G4T.FormerTy.ib_class_former_ty_meets (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
    hk mode nB nF nI
    (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL))
    (ConLecheX86.F2.Compose.Bridge.FoundLiveW.foundLiveWithEnv
      (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL))
    (ConLecheX86.F2.Compose.Bridge.B21.st_mk_bvar_meetsK (T := ConLecheX86.F2.Compose.TierM.tierOfMR M V)
      (ConLecheX86.F2.Compose.Bridge.B21M.bvarLawsWholeM M V.WL) hkb)
    (ConLecheX86.F2.Prove.Env.EnvFind.env_find_meets hke)
    (famTeleXK_tierOfM (ro := ro) M V _ nF hnF @ib_whnf_tele_closed ib_close_tele_closed hwh hfvI hi1 hms har hpi
      mode)
    (instLPXK_tierOfM (ro := ro) M V f5c_callees_wTg_dw_supplied inst_lparams_meets
      ilpXK_of_fieldM _ nI hnI)

/-! ## `ib_classes_ctors` (premise `hct`) -/

theorem ctorAtC_tierOfM [XHost] {ro : Program} [HostOf ConLecheX86.Text.Version37.code ro]
    (M : LMap) (V : Views)
    (f5c_callees_wTg_dw_supplied : ∀ {dm : Nat}
      {k_app k_lam k_pi k_sort k_const k_fvar k_let k_proj k_llist k_wrap : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app k_app →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam k_lam →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi k_pi →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_sort k_sort →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_const k_const →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_fvar k_fvar →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let k_let →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj k_proj →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_llist k_llist →
      XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k_wrap →
      ∀ {k_subst k_ls k_lm k_li : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.lvl_subst k_subst →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lsucc k_ls →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lmax k_lm →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_limax k_li →
      dm + 128 ≤ ConLecheX86.Prove.F7.cStackSlack →
      ∀ i0 : ConLecheX86.Prove.Store.StoreTImg,
        ConLecheX86.F2.Prove.F5c.Callees
          (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)) dm)
    (inst_lparams_meets : ∀ {T : ConLecheX86.Prove.Store.Tables2} {dm k : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.inst_lparams k → ConLecheX86.F2.Prove.F5c.Callees T dm →
      (ConLecheX86.F2.Prove.F5c.ilpC T).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (ilpXK_of_fieldM : (∀ {T : ConLecheX86.Prove.Store.Tables2} {dm k : Nat},
        XInfixAt ConLecheX86.Text.Version37.fn.inst_lparams k → ConLecheX86.F2.Prove.F5c.Callees T dm →
        (ConLecheX86.F2.Prove.F5c.ilpC T).Meets 0 (Kraken.Labels.label! "inst_lparams")) →
      ∀ {k_ilp dm : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.inst_lparams k_ilp →
      (∀ i0, ConLecheX86.F2.Prove.F5c.Callees
        (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)) dm) →
      ∀ (M : LMap) {L2 : Lim2} (Lw : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw →
      ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) {n : Nat}, 32 ≤ n →
      (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T L n).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (ib_target_ctor_at_meets : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_target_k53 k → ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nI : Nat),
      (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T L nI).Meets 0 (Kraken.Labels.label! "inst_lparams") →
      (ConLecheX86.F2.Prove.F11.G4T.FSpec.ctorAtC T L nI).Meets 0 (Kraken.Labels.label! "ib_target_ctor_at"))
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V) (nI : Nat)
    (hnI : 32 ≤ nI) :
    (ConLecheX86.F2.Prove.F11.G4T.FSpec.ctorAtC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) L nI).Meets 0
      (Kraken.Labels.label! "ib_target_ctor_at") := by
  obtain ⟨_, h_k53⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11G4T1_ib_target_k53
  exact ib_target_ctor_at_meets (ConLecheX86.F2.Compose.TierM.tierOfMR M V) h_k53 L nI
    (instLPXK_tierOfM (ro := ro) M V f5c_callees_wTg_dw_supplied inst_lparams_meets
      ilpXK_of_fieldM L nI hnI)

theorem classesCtorsC_tierOfM [XHost] {ro : Program} [HostOf ConLecheX86.Text.Version37.code ro]
    (M : LMap) (V : Views) (nd : Nat) (hnd : 848 ≤ nd)
    (f5c_callees_wTg_dw_supplied : ∀ {dm : Nat}
      {k_app k_lam k_pi k_sort k_const k_fvar k_let k_proj k_llist k_wrap : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app k_app →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam k_lam →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi k_pi →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_sort k_sort →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_const k_const →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_fvar k_fvar →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let k_let →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj k_proj →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_llist k_llist →
      XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k_wrap →
      ∀ {k_subst k_ls k_lm k_li : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.lvl_subst k_subst →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lsucc k_ls →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lmax k_lm →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_limax k_li →
      dm + 128 ≤ ConLecheX86.Prove.F7.cStackSlack →
      ∀ i0 : ConLecheX86.Prove.Store.StoreTImg,
        ConLecheX86.F2.Prove.F5c.Callees
          (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)) dm)
    (inst_lparams_meets : ∀ {T : ConLecheX86.Prove.Store.Tables2} {dm k : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.inst_lparams k → ConLecheX86.F2.Prove.F5c.Callees T dm →
      (ConLecheX86.F2.Prove.F5c.ilpC T).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (ilpXK_of_fieldM : (∀ {T : ConLecheX86.Prove.Store.Tables2} {dm k : Nat},
        XInfixAt ConLecheX86.Text.Version37.fn.inst_lparams k → ConLecheX86.F2.Prove.F5c.Callees T dm →
        (ConLecheX86.F2.Prove.F5c.ilpC T).Meets 0 (Kraken.Labels.label! "inst_lparams")) →
      ∀ {k_ilp dm : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.inst_lparams k_ilp →
      (∀ i0, ConLecheX86.F2.Prove.F5c.Callees
        (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)) dm) →
      ∀ (M : LMap) {L2 : Lim2} (Lw : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw →
      ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) {n : Nat}, 32 ≤ n →
      (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T L n).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (ib_target_ctor_at_meets : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_target_k53 k → ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nI : Nat),
      (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T L nI).Meets 0 (Kraken.Labels.label! "inst_lparams") →
      (ConLecheX86.F2.Prove.F11.G4T.FSpec.ctorAtC T L nI).Meets 0 (Kraken.Labels.label! "ib_target_ctor_at"))
    (fieldsOfEC_placed3 : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) (nd ndN : Nat), 96 + ndN ≤ nd →
      ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc") →
      (ConLecheX86.F2.Prove.F11.nestOccROK T ndN).Meets 0 (Kraken.Labels.label! "ib_nest_occ") →
      (@ConLecheX86.F2.Prove.F11.G0.piBindersC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_pi_binders") →
      (ConLecheX86.F2.Prove.F11.G4T.FieldsOf.fieldsOfEC T nd).Meets 0 (Kraken.Labels.label! "ib_class_fields_of"))
    (hop : (ConLecheX86.F2.Prove.F11.openPisEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 80).Meets 0
      (Kraken.Labels.label! "ib_open_pis"))
    (hno : (ConLecheX86.F2.Prove.F11.nestOccROK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 96).Meets 0
      (Kraken.Labels.label! "ib_nest_occ"))
    (hfa : (ConLecheX86.F2.Prove.F11.G4T.FieldsAgree.fieldsAgreeEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
      688).Meets 0 (Kraken.Labels.label! "ib_class_fields_agree"))
    (hip : (ConLecheX86.F2.Prove.F11.InstPis.ipwEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 32).Meets 0
      (Kraken.Labels.label! "ib_inst_pis_with")) :
    ∀ L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V,
      (ConLecheX86.F2.Prove.F11.G4T.ClassesCtors.classesCtorsC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) L
        nd).Meets 0 (Kraken.Labels.label! "ib_classes_ctors") := by
  intro L
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11G4T1_ib_classes_ctors
  obtain ⟨_, hkms⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11G4T1_ib_class_minor_slot
  obtain ⟨_, hkpb⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11G0_1_ib_pi_binders
  have hal := ConLecheX86.F2.Compose.Closed.PartCallees.ib_alloc_closed_c3 (ro := ro)
  have hm : max 80 (max 192 (max 688 (max (32 + 32) (32 + 48)))) = 688 := by decide
  have hsplit : 160 + max 80 (max 192 (max 688 (max (32 + 32) (32 + 48)))) ≤ nd := by
    rw [hm]; lia
  exact ConLecheX86.F2.Prove.F11.G4T.ClassesCtors.classes_ctors_meets_final
    (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hk nd 80 192 688 32 32 hsplit
    hal (ConLecheX86.F2.Prove.F11.G4T.MinorSlot.minor_slot_meets hkms) hop
    (fieldsOfEC_placed3 (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 192 96 (by lia) hal hno
      (@ConLecheX86.F2.Prove.F11.G0.PiBinders.ib_pi_binders_meets RState
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I _ _ hkpb))
    hfa L
    (ctorAtC_tierOfM (ro := ro) M V f5c_callees_wTg_dw_supplied inst_lparams_meets
      ilpXK_of_fieldM ib_target_ctor_at_meets L 32 (Nat.le_refl 32)) hip

end ConLecheX86.F2.Compose.Supply.G4ClassesM

/-! Axiom prints. -/
