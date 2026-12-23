import ConLecheX86Text.Version14
import ConLecheX86.Hand.Compose.Placed3.GenVarLs
import ConLecheX86.F2.Compose.Supply.G4ClassesM
import ConLecheX86.F2.Compose.Supply.PartCrec
import ConLecheX86.F2.Compose.Supply.NfsEC
import ConLecheX86.F2.Compose.BridgeF4ListK
import ConLecheX86.F2.Compose.Supply.EquivList
import ConLecheX86.F2.Compose.Bridge.LvlM
import ConLecheX86.F2.Compose.F5bCallees
import ConLecheX86.F2.Compose.Supply.LvlSubstKSupply
import ConLecheX86.F2.Compose.Bridge.B11ChunkH2
import ConLecheX86.F2.Prove.Store.MkLSucc2
import ConLecheX86.F2.Prove.Store.MkLMax2
import ConLecheX86.F2.Prove.Store.MkLIMax2
import ConLecheX86.F2.Compose.Closed.st_gen_fix
import ConLecheX86.F2.Prove.F5c.ILPGoMeets
import ConLecheX86.F2.Compose.Closed.PartsAtM
import ConLecheX86.F2.Compose.Closed.ib_whnf_tele
import ConLecheX86.F2.Compose.Closed.ib_close_tele
import ConLecheX86.F2.Prove.F11.G4T.CtorAt
import ConLecheX86.F2.Prove.F11.G4T.FieldsOfMeetsROK
import ConLecheX86.F2.Compose.Supply.OfEdges
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.Hand.F2.Compose.TierF11R
import ConLecheX86.F2.Prove.Store.GenFix0Proof2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose (Views)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full)

namespace ConLecheX86.F2.Compose.Supply.G4ClassesMDis

theorem f5c_callees_wTg_dw_supplied_f2 [XHost] {ro : Program} [HostOf ConLecheX86.Text.Version14.code ro] :
    ∀ {dm : Nat}
      {k_app k_lam k_pi k_sort k_const k_fvar k_let k_proj k_llist k_wrap : Nat},
      XInfixAt ConLecheX86.Text.Version14.fn.st_mk_app k_app →
      XInfixAt ConLecheX86.Text.Version14.fn.st_mk_lam k_lam →
      XInfixAt ConLecheX86.Text.Version14.fn.st_mk_pi k_pi →
      XInfixAt ConLecheX86.Text.Version14.fn.st_mk_sort k_sort →
      XInfixAt ConLecheX86.Text.Version14.fn.st_mk_const k_const →
      XInfixAt ConLecheX86.Text.Version14.fn.st_mk_fvar k_fvar →
      XInfixAt ConLecheX86.Text.Version14.fn.st_mk_let k_let →
      XInfixAt ConLecheX86.Text.Version14.fn.st_mk_proj k_proj →
      XInfixAt ConLecheX86.Text.Version14.fn.st_mk_llist k_llist →
      XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k_wrap →
      ∀ {k_subst k_ls k_lm k_li : Nat},
      XInfixAt ConLecheX86.Text.Version14.fn.lvl_subst k_subst →
      XInfixAt ConLecheX86.Text.Version14.fn.st_mk_lsucc k_ls →
      XInfixAt ConLecheX86.Text.Version14.fn.st_mk_lmax k_lm →
      XInfixAt ConLecheX86.Text.Version14.fn.st_mk_limax k_li →
      dm + 128 ≤ ConLecheX86.Prove.F7.cStackSlack →
      ∀ i0 : ConLecheX86.Prove.Store.StoreTImg,
        ConLecheX86.F2.Prove.F5c.Callees
          (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)) dm := by
  intro dm k_app k_lam k_pi k_sort k_const k_fvar k_let k_proj k_llist k_wrap
    h_app h_lam h_pi h_sort h_const h_fvar h_let h_proj h_llist h_wrap k_subst k_ls k_lm k_li h_subst h_ls h_lm h_li hdm
  obtain ⟨_, h_gf⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
  obtain ⟨_, h_gv⟩ := HostOf.placed (ro := ro) ConLecheX86.Hand.Compose.Placed3.inf3_st_gen_var_ls
  exact ConLecheX86.F2.Compose.F5b.f5c_callees_wTg_dw h_app h_lam h_pi h_sort h_const h_fvar h_let h_proj h_llist
    h_wrap h_gf h_gv @ConLecheX86.F2.Compose.Bridge.B11.mkLListVC_of_native
    (ConLecheX86.F2.Compose.Supply.LvlSubstK.lvlSubstC_dw_wTg_supplied (code := ConLecheX86.Text.Version14.code) (ro := ro)
      (by
        intro H hh _ hk
        obtain ⟨_, hgf⟩ := @HostOf.placed _ ro _ H hh ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
        exact @ConLecheX86.F2.Prove.Store.MkLSucc.st_mk_lsucc_meets H _ hk
          (@ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_meets_f2 H _ hgf))
      (by
        intro H hh _ hk
        obtain ⟨_, hgf⟩ := @HostOf.placed _ ro _ H hh ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
        exact @ConLecheX86.F2.Prove.Store.MkLMax.st_mk_lmax_meets H _ hk
          (@ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_meets_f2 H _ hgf))
      (by
        intro H hh _ hk
        obtain ⟨_, hgf⟩ := @HostOf.placed _ ro _ H hh ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
        exact @ConLecheX86.F2.Prove.Store.MkLIMax.st_mk_limax_meets H _ hk
          (@ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_meets_f2 H _ hgf))
      h_subst h_ls h_lm h_li)
    hdm

theorem nfsEC_tierOfM [XHost] {ro : Program} [HostOf ConLecheX86.Text.Version14.code ro]
    (M : LMap) (V : Views) (n : Nat) (hn : 336 ≤ n)
    (hfv : (ConLecheX86.F2.Prove.F7.mkFVarK (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V 0).Meets 0
      (Kraken.Labels.label! "st_mk_fvar"))
    (hhlb : (ConLecheX86.F2.Prove.F11.hlbInK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 0).Meets 0
      (Kraken.Labels.label! "has_loose_bvar_in"))
    (hfr : (ConLecheX86.F2.Prove.F11.fvarRangeK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 16).Meets 0
      (Kraken.Labels.label! "ib_fvar_range"))
    (hrc : (ConLecheX86.F2.Prove.F11.replaceCanonK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 32).Meets 0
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
  ConLecheX86.F2.Compose.Supply.G4ClassesM.nfsEC_tierOfM (ro := ro)
    (M := M)
    (V := V)
    (n := n)
    (hn := hn)
    (nfs_supply_c3 := @ConLecheX86.F2.Compose.Supply.NfsEC.nfs_supply_c3 ro _ _)
    (lvlEqListK_of_equivListK := @ConLecheX86.F2.Compose.Bridge.lvlEqListK_of_equivListK _)
    (equivListNC_wTg_c3 := @ConLecheX86.F2.Compose.Supply.EquivList.equivListNC_wTg_c3 ro V _ _)
    (lvl_equiv_list_meetsK_closedM := @ConLecheX86.F2.Compose.Bridge.LvlM.lvl_equiv_list_meetsK_closedM _)
    (hfv := hfv)
    (hhlb := hhlb)
    (hfr := hfr)
    (hrc := hrc)
    (habs := habs)
    (hinf := hinf)
    (hdq := hdq)

theorem formerTyC_tierOfM [XHost] {ro : Program} [HostOf ConLecheX86.Text.Version14.code ro]
    (M : LMap) (V : Views) (nB nF nI : Nat) (hnF : 112 ≤ nF) (hnI : 32 ≤ nI)
    (hwh : (ConLecheX86.F2.Prove.F7.whnfC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
      (Kraken.Labels.label! "whnf"))
    (hfvI : (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 32).Meets 0
      (Kraken.Labels.label! "st_mk_fvar"))
    (hi1 : (ConLecheX86.F2.Prove.F11.Leaf.inst1IK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 32).Meets 0
      (Kraken.Labels.label! "inst1_m"))
    (hms : (ConLecheX86.F2.Prove.F11.Leaf.mkSortK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 80).Meets 0
      (Kraken.Labels.label! "st_mk_sort"))
    (har : (ConLecheX86.F2.Prove.F11.Leaf.absRangeK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 16).Meets 0
      (Kraken.Labels.label! "abs_range"))
    (hpi : (ConLecheX86.F2.Prove.F11.Leaf.mkPiK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 16).Meets 0
      (Kraken.Labels.label! "st_mk_pi")) :
    ∀ mode : ConLeche.CheckMode,
      (ConLecheX86.F2.Prove.F11.G4T.FSpec.formerTyC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) mode nB nF nI).Meets 0
        (Kraken.Labels.label! "ib_class_former_ty") :=
  ConLecheX86.F2.Compose.Supply.G4ClassesM.formerTyC_tierOfM (ro := ro)
    (M := M)
    (V := V)
    (nB := nB)
    (nF := nF)
    (nI := nI)
    (hnF := hnF)
    (hnI := hnI)
    (f5c_callees_wTg_dw_supplied := @f5c_callees_wTg_dw_supplied_f2 _ ro _)
    (inst_lparams_meets := @ConLecheX86.F2.Prove.F5c.ILPGo.inst_lparams_meets _)
    (ilpXK_of_fieldM := @ConLecheX86.F2.Compose.Closed.PartsAtM.ilpXK_of_fieldM _)
    (ib_whnf_tele_closed := @ConLecheX86.F2.Compose.Closed.ib_whnf_tele_closed _)
    (ib_close_tele_closed := @ConLecheX86.F2.Compose.Closed.ib_close_tele_closed _)
    (hwh := hwh)
    (hfvI := hfvI)
    (hi1 := hi1)
    (hms := hms)
    (har := har)
    (hpi := hpi)

theorem classesCtorsC_tierOfM [XHost] {ro : Program} [HostOf ConLecheX86.Text.Version14.code ro]
    (M : LMap) (V : Views) (nd : Nat) (hnd : 720 ≤ nd)
    (hop : (ConLecheX86.F2.Prove.F11.openPisEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 80).Meets 0
      (Kraken.Labels.label! "ib_open_pis"))
    (hno : (ConLecheX86.F2.Prove.F11.nestOccROK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 48).Meets 0
      (Kraken.Labels.label! "ib_nest_occ"))
    (hfa : (ConLecheX86.F2.Prove.F11.G4T.FieldsAgree.fieldsAgreeEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
      560).Meets 0 (Kraken.Labels.label! "ib_class_fields_agree"))
    (hip : (ConLecheX86.F2.Prove.F11.InstPis.ipwEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 32).Meets 0
      (Kraken.Labels.label! "ib_inst_pis_with")) :
    ∀ L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V,
      (ConLecheX86.F2.Prove.F11.G4T.ClassesCtors.classesCtorsC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) L
        nd).Meets 0 (Kraken.Labels.label! "ib_classes_ctors") :=
  ConLecheX86.F2.Compose.Supply.G4ClassesM.classesCtorsC_tierOfM (ro := ro)
    (M := M)
    (V := V)
    (nd := nd)
    (hnd := hnd)
    (f5c_callees_wTg_dw_supplied := @f5c_callees_wTg_dw_supplied_f2 _ ro _)
    (inst_lparams_meets := @ConLecheX86.F2.Prove.F5c.ILPGo.inst_lparams_meets _)
    (ilpXK_of_fieldM := @ConLecheX86.F2.Compose.Closed.PartsAtM.ilpXK_of_fieldM _)
    (ib_target_ctor_at_meets := @ConLecheX86.F2.Prove.F11.G4T.CtorAt.ib_target_ctor_at_meets _)
    (fieldsOfEC_placed3 := @ConLecheX86.F2.Compose.Supply.OfEdges.fieldsOfEC_placed3 ro _ _ (@ConLecheX86.F2.Prove.F11.G4T.FieldsOf.ib_class_fields_of_meets_rok_ec _))
    (hop := hop)
    (hno := hno)
    (hfa := hfa)
    (hip := hip)

end ConLecheX86.F2.Compose.Supply.G4ClassesMDis
