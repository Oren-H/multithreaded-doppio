import ConLecheX86Text.Version14
import ConLecheX86.Hand.Compose.Placed3.GenVarLs
import ConLecheX86.Hand.Prove.Store.GenVarLsProof
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.Bridge.KnotTieM
import ConLecheX86.F2.Compose.Bridge.KnotArmsM
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.StreamRecsEC
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F9.ResolveC
import ConLecheX86.F2.Prove.F9.F9ResolveM
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.Store.GenFix2
import ConLecheX86.F2.Prove.Store.GenVar2
import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.F2.Prove.Store.MkLParam2
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Compose.Bridge.StripBodyEC
import ConLecheX86.F2.Compose.Bridge.OpenPisEC
import ConLecheX86.F2.Compose.Bridge.MakerLeafM
import ConLecheX86.F2.Compose.Bridge.LeafMakersAM
import ConLecheX86.F2.Compose.Bridge.PartMakerLeafM
import ConLecheX86.F2.Compose.Bridge.B21
import ConLecheX86.F2.Compose.Bridge.PartB21M
import ConLecheX86.F2.Compose.Bridge.B13
import ConLecheX86.F2.Compose.Closed.PartESort
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Compose.Supply.LitFlagsAt

open Kraken.X64

open X86WP X86WP.Mech X86WP.Heap SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose (Views)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.F11 (TierI)

namespace ConLecheX86.F2.Compose.Closed.CtorsClosedM

/-- **`ib_check_ctors` at the map's tier, in the `f_ib_check_ctors` form, from `F`**, relative to the named
hypotheses. -/
theorem ctors_closedM {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version14.code ro]
    (M : LMap) (V : Views) (F : ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL)
    (ctors_atM : ∀ {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version14.code ro] (M : LMap) (V : Views),
      (∀ nd : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd →
        (ConLecheX86.F2.Prove.F11.StreamRecs.EC.ccvEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
          (Kraken.Labels.label! "check_constant_val")) →
      (∀ nd : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd →
        (ConLecheX86.F2.Prove.F11.stripPisBodyEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
          (Kraken.Labels.label! "ib_strip_pis_body")) →
      (ConLecheX86.F2.Prove.F7.defeqC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
          (Kraken.Labels.label! "defeq") →
      (ConLecheX86.F2.Prove.F11.Leaf.mkLParamK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 0).Meets 0
        (Kraken.Labels.label! "st_mk_lparam") →
      (ConLecheX86.F2.Prove.F11.Leaf.mkLListK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 0).Meets 0
        (Kraken.Labels.label! "st_mk_llist") →
      (ConLecheX86.F2.Prove.F11.mkConstK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 24).Meets 0
        (Kraken.Labels.label! "st_mk_const") →
      (ConLecheX86.F2.Prove.F11.mkBVarK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 24).Meets 0
        (Kraken.Labels.label! "st_mk_bvar") →
      (ConLecheX86.F2.Prove.F11.spineLenK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 24).Meets 0
        (Kraken.Labels.label! "spine_len") →
      (∀ nd : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd →
        (ConLecheX86.F2.Prove.F11.openPisEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
          (Kraken.Labels.label! "ib_open_pis")) →
      (∀ nd : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd →
        (ConLecheX86.F2.Prove.F11.Leaf.fieldSortsG (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
          (Kraken.Labels.label! "ib_field_sorts")) →
      (∀ nd : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd →
        (ConLecheX86.F2.Prove.F11.mkConstK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
          (Kraken.Labels.label! "st_mk_const")) →
      (∀ nd : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd →
        (ConLecheX86.F2.Prove.F11.spineLenK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
          (Kraken.Labels.label! "spine_len")) →
      (∀ nd : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd →
        (ConLecheX86.F2.Prove.F11.constsResolveK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
          (Kraken.Labels.label! "consts_resolve")) →
      ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_check_ctors k →
        ∀ nd : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd →
          (ConLecheX86.F2.Prove.F11.G2.ctorsC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
            (Kraken.Labels.label! "ib_check_ctors"))
    (ccv_at_tier : ∀ nd : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd →
      (ConLecheX86.F2.Prove.F11.StreamRecs.EC.ccvEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
        (Kraken.Labels.label! "check_constant_val"))
    (st_gen_fix_closed : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version14.fn.st_gen_fix k →
      ConLecheX86.F2.Prove.Store.GenFix.genFixC.Meets 0 (Kraken.Labels.label! "st_gen_fix"))
    (st_gen_var_ls_closed : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version14.fn.st_gen_var_ls k →
      ConLecheX86.Hand.Prove.Store.GenVarLs.genVarLsC.Meets 0 (Kraken.Labels.label! "st_gen_var_ls"))
    (st_mk_llist_meets : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version14.fn.st_mk_llist k →
      ConLecheX86.Hand.Prove.Store.GenVarLs.genVarLsC.Meets 0 (Kraken.Labels.label! "st_gen_var_ls") →
      ConLecheX86.F2.Prove.Store.MkLList.mkLListC.Meets 0 (Kraken.Labels.label! "st_mk_llist"))
    (st_mk_const : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version14.fn.st_mk_const k →
      ConLecheX86.F2.Prove.Store.MkConst.mkConstC.Meets 0 (Kraken.Labels.label! "st_mk_const"))
    (st_mk_bvar : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.st_mk_bvar k →
      ConLecheX86.F2.Prove.Store.MkBVar.mkBVarC.Meets 0 (Kraken.Labels.label! "st_mk_bvar"))
    (spine_len_nest_c3M : ∀ {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version14.code ro]
      (M : LMap) (V : Views) (nd : Nat),
      (ConLecheX86.F2.Prove.F11.spineLenK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
        (Kraken.Labels.label! "spine_len"))
    (openPisEC_tierOfM : ∀ {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version14.code ro]
      (M : LMap) (V : Views) (nd : Nat), 80 ≤ nd →
      (ConLecheX86.F2.Prove.F11.openPisEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
        (Kraken.Labels.label! "ib_open_pis"))
    (fieldSortsG_c3M_at_views : ∀ {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version14.code ro]
      (M : LMap) (V : Views) (T : TierI), T.V = ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL →
      ∀ (c nd : Nat), 80 + c ≤ nd → 48 ≤ c →
      (ConLecheX86.F2.Prove.F7.inferC T.V T.K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "infer") →
      (ConLecheX86.F2.Prove.F11.ensureSortKC T c).Meets 0 (Kraken.Labels.label! "ensure_sort") →
      (ConLecheX86.F2.Prove.F11.Leaf.fieldSortsG T nd).Meets 0 (Kraken.Labels.label! "ib_field_sorts"))
    (constsResolveK_atM : ∀ {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version14.code ro]
      (M : LMap) (V : Views),
      (∀ {k k' nd : Nat}, 32 ≤ nd →
        XInfixAt ConLecheX86.Text.Version14.fn.consts_resolve k →
        XInfixAt ConLecheX86.Text.F2.fn.env_find k' →
        ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap") →
        (ConLecheX86.F2.Prove.F9.Resolve.constsResolveDC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
          (Kraken.Labels.label! "consts_resolve")) →
      ∀ (nc : Nat), 32 ≤ nc →
      (ConLecheX86.F2.Prove.F11.constsResolveK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nc).Meets 0
        (Kraken.Labels.label! "consts_resolve")) :
    ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_check_ctors k →
      ∀ nd : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd →
        (ConLecheX86.F2.Prove.F11.G2.ctorsC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
          (Kraken.Labels.label! "ib_check_ctors") := by
  intro k
  have hcc : ConLecheX86.F2.Prove.F9.Arms.ccvNeed = 2096 := by
    unfold ConLecheX86.F2.Prove.F9.Arms.ccvNeed ConLecheX86.F2.Prove.F9.Arms.calleeNeed; rfl
  have hV : (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL :=
    ConLecheX86.F2.Compose.TierM.theTierM_V_wholeR M V.WL
  obtain ⟨_, h_sp⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11G0_1_ib_strip_pis
  obtain ⟨_, h_mc⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_mk_const
  obtain ⟨_, h_bv⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_bvar
  obtain ⟨_, hgf⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
  obtain ⟨_, hgv⟩ := HostOf.placed (ro := ro) ConLecheX86.Hand.Compose.Placed3.inf3_st_gen_var_ls
  obtain ⟨_, hlpm⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lparam
  obtain ⟨_, hllm⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_llist
  have hW := ConLecheX86.F2.Compose.KnotM.whnf_at_fuelTop M V.WL F
  have hin := ConLecheX86.F2.Compose.KnotM.inferMeetsM M V.WL F ConLecheX86.Model.knotFuel
  have hdq := ConLecheX86.F2.Compose.KnotM.defeqMeetsM M V.WL F ConLecheX86.Model.knotFuel
  exact ctors_atM (ro := ro) M V
    ccv_at_tier
    (fun nd _ => ConLecheX86.F2.Compose.Bridge.StripBodyEC.stripPisBodyEC_text
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd h_sp)
    hdq
    (ConLecheX86.F2.Compose.Bridge.MakerLeafM.leafMkLParamKM_of_mkLParamC M V.WL
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV
      (ConLecheX86.F2.Prove.Store.MkLParam.st_mk_lparam_meets hlpm (st_gen_fix_closed hgf)) 0)
    (ConLecheX86.F2.Compose.Bridge.LeafMakersAM.leafMkLListKM_of_mkLListC M V.WL
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV
      (st_mk_llist_meets hllm (st_gen_var_ls_closed hgv)) 0)
    (ConLecheX86.F2.Compose.Bridge.MakerKnot.MLM.mkConstK_wholeM M V.WL
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV (st_mk_const h_mc) 24)
    (ConLecheX86.F2.Compose.Bridge.B21.mkBVarK_of_mkBVarC (T := ConLecheX86.F2.Compose.TierM.tierOfMR M V)
      (hV ▸ ConLecheX86.F2.Compose.Bridge.B21M.bvarLawsWholeM M V.WL) (st_mk_bvar h_bv))
    (spine_len_nest_c3M (ro := ro) M V 24)
    (fun nd hnd => openPisEC_tierOfM (ro := ro) M V nd (by rw [hcc] at hnd; omega))
    (fun nd hnd => fieldSortsG_c3M_at_views (ro := ro) M V
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V) rfl 48 nd (by rw [hcc] at hnd; omega) (Nat.le_refl 48) hin
      (ConLecheX86.F2.Compose.Bridge.B13.ensureSortKC_of_ensureSortC (by omega)
        (ConLecheX86.F2.Compose.Closed.PartESort.ensure_sort_closed_c3 (ro := ro)
          (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K
          ConLecheX86.Prove.F7.fuelTop hW)))
    (fun nd _ => ConLecheX86.F2.Compose.Bridge.MakerKnot.MLM.mkConstK_wholeM M V.WL
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV (st_mk_const h_mc) nd)
    (fun nd _ => spine_len_nest_c3M (ro := ro) M V nd)
    (fun nd hnd => constsResolveK_atM (ro := ro) M V
      (fun hnd' hk hke hw => ConLecheX86.F2.Prove.F9.CrHrunM.consts_resolve_meets_resKM M
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
        (ConLecheX86.F2.Prove.F9.UcM.ucLinkOfWholeM M V.WL) hnd' V.WL hV hk hke
        (ConLecheX86.F2.Compose.Supply.LitFlagsAt.lit_stored_at (ro := ro)) hw) nd
      (by rw [hcc] at hnd; omega))

end ConLecheX86.F2.Compose.Closed.CtorsClosedM
