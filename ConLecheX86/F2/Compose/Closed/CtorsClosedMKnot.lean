import ConLecheX86.F2.Compose.Supply.UnresAt
import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.Closed.CtorsClosedMClosed
import ConLecheX86.F2.Compose.Supply.CtorsPortM
import ConLecheX86.F2.Compose.Supply.CcvEM
import ConLecheX86.F2.Compose.Closed.FieldSortsC3M
import ConLecheX86.F2.Compose.Closed.F4Levels
import ConLecheX86.F2.Compose.Closed.lvl_leq
import ConLecheX86.F2.Compose.Closed.has_loose_bvar_in
import ConLecheX86.F2.Compose.Bridge.KnotTieM
import ConLecheX86.Hand.Prove.Lpu2.TopMeets
import ConLecheX86.Hand.Compose.PlacedLpu
import ConLecheX86.Hand.Compose.PlacedLpu2
import ConLecheX86.F2.Prove.F9.F9ResolveM
import ConLecheX86.F2.Prove.F9.CrHrunR
import ConLecheX86.F2.Prove.View.HView
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Compose.Bridge.WTgParts
import ConLecheX86.F2.Compose.BridgeF4
import ConLecheX86.F2.Prove.View.Laws.LKeep
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.Hand.F2.Prove.F9.UcLinkWholeR
import ConLecheX86.Hand.F2.Prove.F9.UcCodeRText
import ConLecheX86.Hand.F2.Prove.Kept.ResMarkMeets
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq
import ConLecheX86.F2.Compose.Supply.LitFlagsAt
import ConLecheX86.Hand.Compose.NamesFirstClosed
import ConLecheX86.F2.Compose.Supply.ZeroWordsText
import ConLecheX86.F2.Compose.Supply.BlockWalks

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Mech X86WP.Heap SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose (Views)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.F11 (TierI)

namespace ConLecheX86.F2.Compose.Closed.CtorsClosedMKnot

theorem ctors_closedM
    (openPisC_wkE_fM : ConLecheX86.F2.Compose.Supply.IdxM.OpenPisCWkEFM) :
    ∀ {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version37.code ro]
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views),
      ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL →
      ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_check_ctors k →
        ∀ nd : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd →
          (ConLecheX86.F2.Prove.F11.G2.ctorsC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
            (Kraken.Labels.label! "ib_check_ctors") := by
  intro ro _ _ M V F
  have hV : (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V =
      ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL :=
    ConLecheX86.F2.Compose.TierM.theTierM_V_wholeR M V.WL
  haveI : ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK := ConLecheX86.F2.Compose.Supply.ZeroWords.zeroOK_of ro
  obtain ⟨_, h_hl⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_has_loose_bvar
  obtain ⟨_, h_lp⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_all_lparams_defined
  obtain ⟨_, h_ww⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap
  obtain ⟨_, h_lpu⟩ := HostOf.placed (ro := ro) ConLecheX86.Hand.Compose.PlacedLpu.inf3_lpu
  obtain ⟨_, h_lpu2⟩ := HostOf.placed (ro := ro) ConLecheX86.Hand.Compose.PlacedLpu2.inf3_lpu2
  obtain ⟨_, h_uc⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_unres_class
  obtain ⟨_, h_cr⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_consts_resolve
  obtain ⟨_, h_ef⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_env_find
  obtain ⟨_, h_rw⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_res_mark
  have hW := ConLecheX86.F2.Compose.KnotM.whnf_at_fuelTop M V.WL F
  have hI := ConLecheX86.F2.Compose.KnotM.infer_at_fuelTop M V.WL F
  have hcv : ∀ nd : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd →
      (ConLecheX86.F2.Prove.F11.StreamRecs.EC.ccvEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
        (Kraken.Labels.label! "check_constant_val") := fun nd hnd =>
    ConLecheX86.F2.Compose.Supply.CcvEM.ccvEC_atM_s (ro := ro) M V (nc := nd) hnd
      (fun hk => ConLecheX86.F2.Prove.Env.EnvFind.env_find_meets hk) hW hI
      (ConLecheX86.F2.Compose.Closed.has_loose_bvar_in_closed (ro := ro)
        ConLecheX86.F2.Compose.Placed3.inf3_has_loose_bvar)
      (ConLecheX86.Hand.Prove.Lpu2.Top.all_lparams_defined_meets_u2 h_lp h_lpu h_lpu2
        (ConLecheX86.Hand.Compose.NamesFirstClosed.names_first_at (ro := ro))
        (ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_fn h_ww))
      (nd := ConLecheX86.F2.Prove.F9.Arms.calleeNeed) (Nat.le_refl _)
      (fun _ _ _ h => ConLecheX86.F2.Prove.View.sorryLive_of_hOKW h.1 h.2.2.2.1)
      (let ⟨_, hb⟩ := ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK.walksB
      let ⟨_, _, _, _, _, _, _, _, _, _, q⟩ := ConLecheX86.F2.Prove.Walk.WalksBCode.placed hb
      ConLecheX86.F2.Prove.F9.CrHrunM.cv_resolve_meets_viewMR M (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
        (by decide) V.WL hV
        (by rw [ConLecheX86.F2.Prove.F9.UcCodeR.code_eq_text]; exact h_uc) h_cr q.cr h_ef
        (ConLecheX86.F2.Compose.Supply.LitFlagsAt.lit_stored_at (ro := ro))
        (ConLecheX86.F2.Compose.Supply.UnresAt.unres_at (ro := ro))
        (ConLecheX86.F2.Prove.Kept.Fresh.X.resMarkX_meets_text h_rw)
        (ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_fn h_ww)
        ConLecheX86.F2.Compose.Supply.ZeroWords.look_ok ConLecheX86.F2.Compose.Supply.ZeroWords.clear_ok ConLecheX86.F2.Compose.Supply.ZeroWords.leaf_ok)
  have hleq : ∀ {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version37.code ro]
      (vi0 : ConLecheX86.Prove.Store.StoreTImg),
      (ConLecheX86.F2.Prove.Lvl.LvlC.leqC (ConLecheX86.Hand.Prove.Lvl.LlqT.llqT (ConLecheX86.F2.Compose.Bridge.wTg vi0))).Meets 0
        (Kraken.Labels.label! "lvl_leq") := by
    intro ro' _ _ vi0
    obtain ⟨_, hk⟩ := HostOf.placed (ro := ro') ConLecheX86.F2.Compose.Placed3.inf3_lvl_leq
    exact ConLecheX86.F2.Compose.Closed.lvl_leq_closed (ro := ro')
      ConLecheX86.F2.Compose.Placed3.inf3_lvl_simplify
      ConLecheX86.F2.Compose.Placed3.inf3_lvl_subst_m
      ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lzero
      ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lsucc
      ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lmax
      ConLecheX86.F2.Compose.Placed3.inf3_st_mk_limax
      ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
      (ConLecheX86.F2.Compose.Bridge.genPartG vi0)
      (ConLecheX86.F2.Compose.Bridge.lkeep_wTg ConLecheX86.F2.Prove.View.lkeep_storeT vi0)
      hk
  intro k
  exact ConLecheX86.F2.Compose.Closed.CtorsClosedMClosed.ctors_closedM (ro := ro) M V F
    (by
      intro ro' _ _ M' V'
      exact ConLecheX86.F2.Compose.Supply.CtorsPortM.ctors_atM (ro := ro') M' V')
    hcv
    openPisC_wkE_fM
    (by
      intro ro' _ _ M' V' T hTV c nd hnd h48 hin hes
      exact ConLecheX86.F2.Compose.Closed.FieldSortsC3M.fieldSortsG_c3M_at_views (ro := ro')
        M' V' T hTV c nd hnd h48 hin hes)

end ConLecheX86.F2.Compose.Closed.CtorsClosedMKnot
