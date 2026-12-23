import ConLecheX86Text.Version14
import ConLecheX86.Hand.Prove.Store.GenVarLsProof
import ConLecheX86.F2.Compose.Closed.CtorsClosedM
import ConLecheX86.F2.Compose.Closed.st_gen_fix
import ConLecheX86.F2.Prove.Store.MkLListMeets2
import ConLecheX86.F2.Prove.Store.GenMk2
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Compose.Supply.NestSpineC3M
import ConLecheX86.F2.Compose.Supply.IdxM
import ConLecheX86.F2.Compose.Supply.G2LeafishM
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Prove.Store.GenFix0Proof2

open Kraken.X64

open X86WP X86WP.Mech X86WP.Heap SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose (Views)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.F11 (TierI)

namespace ConLecheX86.F2.Compose.Closed.CtorsClosedMClosed

/-- **`ib_check_ctors` at the map's tier, from `F`**, relative only to the hypotheses whose providers are not in
front2. -/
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
    (openPisC_wkE_fM : ConLecheX86.F2.Compose.Supply.IdxM.OpenPisCWkEFM)
    (fieldSortsG_c3M_at_views : ∀ {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version14.code ro]
      (M : LMap) (V : Views) (T : TierI), T.V = ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL →
      ∀ (c nd : Nat), 80 + c ≤ nd → 48 ≤ c →
      (ConLecheX86.F2.Prove.F7.inferC T.V T.K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "infer") →
      (ConLecheX86.F2.Prove.F11.ensureSortKC T c).Meets 0 (Kraken.Labels.label! "ensure_sort") →
      (ConLecheX86.F2.Prove.F11.Leaf.fieldSortsG T nd).Meets 0 (Kraken.Labels.label! "ib_field_sorts")) :
    ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_check_ctors k →
      ∀ nd : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd →
        (ConLecheX86.F2.Prove.F11.G2.ctorsC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
          (Kraken.Labels.label! "ib_check_ctors") := by
  intro k
  obtain ⟨_, hgf⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
  exact ConLecheX86.F2.Compose.Closed.CtorsClosedM.ctors_closedM (ro := ro) M V F
    @ctors_atM ccv_at_tier
    (by intro k' hk'; exact ConLecheX86.F2.Compose.Closed.st_gen_fix_closed hk')
    (by intro k' hk'; exact ConLecheX86.Hand.Prove.Store.GenVarLs.st_gen_var_ls_meets hk')
    (by intro k' hk' hv; exact ConLecheX86.F2.Prove.Store.MkLList.st_mk_llist_meets_f2 hk' hv)
    (by
      intro k' hk'
      exact ConLecheX86.F2.Prove.Store.GenMk.st_mk_const_meets_f2 hk'
        (ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_meets_f2 hgf))
    (by intro k' hk'; exact ConLecheX86.F2.Prove.Store.MkBVar.st_mk_bvar_meets_f2 hk')
    (by
      intro ro' _ _ M' V' nd
      exact ConLecheX86.F2.Compose.Supply.NestSpineC3M.spine_len_nest_c3M (ro := ro') M' V' nd)
    (by
      intro ro' _ _ M' V' nd hnd
      exact ConLecheX86.F2.Compose.Supply.IdxM.openPisEC_tierOfM (ro := ro') openPisC_wkE_fM M' V' nd hnd)
    @fieldSortsG_c3M_at_views
    (by
      intro ro' _ _ M' V' hcrb nc hnc
      exact ConLecheX86.F2.Compose.Supply.G2M.constsResolveK_atM (ro := ro') M' V' hcrb nc hnc)

end ConLecheX86.F2.Compose.Closed.CtorsClosedMClosed
