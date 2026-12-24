import ConLecheX86.F2.Compose.Bridge.RfvDoor
import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Closed.NckC3M
import ConLecheX86.F2.Compose.Closed.TblSeedsM
import ConLecheX86.F2.Compose.Closed.FamTeleMDis
import ConLecheX86.F2.Compose.Closed.ClassReadM
import ConLecheX86.F2.Compose.Closed.NestShareM
import ConLecheX86.F2.Compose.Supply.PartSlots
import ConLecheX86.F2.Compose.Closed.Part277f
import ConLecheX86.F2.Compose.Closed.OpenPisC3M
import ConLecheX86.F2.Compose.Supply.NestOccM
import ConLecheX86.F2.Compose.Bridge.NestOccKRM
import ConLecheX86.F2.Compose.Closed.Part293
import ConLecheX86.F2.Compose.Closed.NestC3M
import ConLecheX86.F2.Compose.Supply.NestSpineC3M
import ConLecheX86.F2.Compose.Closed.NestHctM
import ConLecheX86.F2.Compose.Closed.Leg3UpperM
import ConLecheX86.F2.Compose.Closed.G4TPremsC3
import ConLecheX86.F2.Compose.Closed.NestHwsM
import ConLecheX86.F2.Compose.Closed.NestHggC3M
import ConLecheX86.F2.Prove.F11.Nest.GrowGroupK
import ConLecheX86.F2.Prove.F11.NestState.CtorNfK
import ConLecheX86.F2.Compose.Closed.NestC3PlacedMClosed
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Compose.Closed.NestC3MText
import ConLecheX86.F2.Prove.F11.Nest.GrowGroupKText

open Kraken.X64

set_option autoImplicit false

open Kraken.X64.Parser
open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose (Views)
open ConLecheX86.Model (Lim2)

namespace ConLecheX86.F2.Compose.Closed.NckC3MPaid

theorem seeds_c3M :
    ∀ (M : LMap) (V : Views),
      ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata] (nK : Nat), nK ≤ 1024 →
      (∀ mode, (ConLecheX86.F2.Prove.F11.Nest.instTypeKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) mode
        1024).Meets 0 (Kraken.Labels.label! "ib_nest_inst_type")) →
      (ConLecheX86.F2.Prove.F11.Nest.nckC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nK).Meets 0
        (Kraken.Labels.label! "ib_nest_cont_key") →
      (ConLecheX86.F2.Prove.F11.Nest.seedsKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)).Meets 0
        (Kraken.Labels.label! "ib_nest_seeds") := by
  intro M V _ _ nK hnK hit hnk
  exact ConLecheX86.F2.Compose.Closed.TblSeedsM.seeds_c3M M V nK hnK hit hnk

theorem famTele_c3M_closed :
    ∀ [XHost] {ro : Program} {M : LMap} {Lb : Nat} (_hM : M.Is Lb) {L2 : Lim2}
      (Lw : ConLecheX86.F2.Prove.View.WholeLaws L2) [HostOf ConLecheX86.Text.Version37.code ro]
      (T : ConLecheX86.F2.Prove.F11.TierI), T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw →
      ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat), 112 ≤ nd →
      (ConLecheX86.F2.Prove.F7.whnfC T.V T.K ConLecheX86.Model.knotFuel).Meets 0 (Kraken.Labels.label! "whnf") →
      ∀ mode : ConLeche.CheckMode,
        (ConLecheX86.F2.Prove.F11.Leaf.famTeleXK T mode L nd).Meets 0 (Kraken.Labels.label! "ib_family_telescope") := by
  intro _ ro M Lb hM L2 Lw _ T
  exact ConLecheX86.F2.Compose.Closed.FamTeleMDis.famTele_c3M_closed (ro := ro) hM Lw
    (by
      intro _ L2 M L T hV entry h nd
      exact ConLecheX86.F2.Compose.Bridge.MakerKnot.PartRM.leafMkFVarIK_of_mkFVarCM M L T hV h nd)
    T

theorem quotSlot_tierOfM :
    ∀ (M : LMap) [XHost] (V : Views),
      ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf.QuotSlot (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V := by
  intro M _ V
  exact ConLecheX86.F2.Compose.Closed.NestShareM.quotSlot_tierOfM M V ConLecheX86.F2.Compose.Supply.PartSlots.quotSlot_of_pins

theorem ib_replace_fvars_closed_placed :
    ∀ [XHost] [ConLecheX86.F2.Prove.Store.MkApp.FarOK] [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] {k : Nat} (_hk : XInfixAt ConLecheX86.Text.Version37.fn.ib_replace_fvars k)
      {k_app k_lam k_pi k_let k_proj k_sort k_const k_fvar k_lzero k_gf k_appn k_wrap : Nat}
      (_p_st_mk_app : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app k_app)
      (_p_st_mk_lam : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam k_lam)
      (_p_st_mk_pi : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi k_pi)
      (_p_st_mk_let : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let k_let)
      (_p_st_mk_proj : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj k_proj)
      (_p_st_mk_sort : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_sort k_sort)
      (_p_st_mk_const : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_const k_const)
      (_p_st_mk_fvar : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_fvar k_fvar)
      (_p_st_mk_lzero : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lzero k_lzero)
      (_p_st_gen_fix : XInfixAt ConLecheX86.Text.Version37.fn.st_gen_fix k_gf)
      (_p_mk_app_n : XInfixAt ConLecheX86.Text.Version37.fn.mk_app_n k_appn)
      (_p_walk_wrap : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k_wrap)
      (i0 : ConLecheX86.Prove.Store.StoreTImg) (st0 : ConLecheX86.Model.Store) (dg : Nat)
      (_hdg64 : dg + 32 < 2 ^ 64) (_hdg32 : dg + 32 < 2 ^ 32) (dd : Nat),
      ConLecheX86.F2.Compose.Bridge.RfvTwo.RfvDoor (ConLecheX86.F2.Compose.Bridge.RfvK.rfvV i0 st0) (dg + 32) dd := by
  intro _ _ _ k hk k_app k_lam k_pi k_let k_proj k_sort k_const k_fvar k_lzero k_gf k_appn k_wrap
    p_app p_lam p_pi p_let p_proj p_sort p_const p_fvar p_lzero p_gf p_appn p_wrap i0 st0 dg h64 h32 dd
  exact ConLecheX86.F2.Compose.Closed.Part277f.ib_replace_fvars_closed_placed hk p_app p_lam p_pi p_let p_proj p_sort p_const p_fvar
    p_lzero p_gf p_appn p_wrap i0 st0 dg h64 h32 dd

theorem openPisEC_c3M :
    ∀ [XHost] {ro : Program} [HostOf ConLecheX86.Text.Version37.code ro] (M : LMap) {L2 : Lim2}
      (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
      (_hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {nd : Nat} (_hnd : 80 ≤ nd),
      (ConLecheX86.F2.Prove.F11.openPisEC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis") := by
  intro _ ro _ M L2 L T hV nd hnd
  exact ConLecheX86.F2.Compose.Closed.GenRecM.openPisEC_c3M (ro := ro) M L T hV hnd

theorem nest_occ_closed_wholeM :
    ∀ [XHost] {code ro : Program} [HostOf code ro] [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK]
      (_P_lps_has : ConLecheX86.Text.F2.fn.lps_has <:+: code) (_P_walk_wrap : ConLecheX86.Text.F2.fn.walk_wrap <:+: code)
      (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
      (_hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {k : Nat}
      (_hk : XInfixAt ConLecheX86.Text.Version37.fn.ib_nest_occ k) {n : Nat} (_hn : 96 ≤ n),
      (ConLecheX86.F2.Prove.F11.NestN.nestOccKR T n).Meets 0 (Kraken.Labels.label! "ib_nest_occ") := by
  intro _ code ro _ _ P1 P2 M L2 L T hV k hk n hn
  exact ConLecheX86.F2.Compose.Supply.NestOccM.nest_occ_closed_wholeM (ro := ro)
    ConLecheX86.F2.Compose.Bridge.NestOccKRM.nestOccKR_of_nestOccKM
    @ConLecheX86.F2.Compose.Closed.Part293.ib_nest_occ_closed P1 P2 M L T hV hk hn

theorem mkFVarIK_c3M :
    ∀ {ro : Program} {V : Views} [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (M : LMap) (nf : Nat),
      (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nf).Meets 0
        (Kraken.Labels.label! "st_mk_fvar") := by
  intro ro V _ _ M nf
  exact ConLecheX86.F2.Compose.Closed.NestC3M.mkFVarIK_c3M (ro := ro) (V := V)
    (by
      intro _ M L2 L T hV entry h nd
      exact ConLecheX86.F2.Compose.Bridge.MakerKnot.PartRM.leafMkFVarIK_of_mkFVarCM M L T hV h nd)
    M nf

theorem mkPiK_c3M :
    ∀ {ro : Program} {V : Views} [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (M : LMap) (nd : Nat),
      (ConLecheX86.F2.Prove.F11.G4.mkPiK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
        (Kraken.Labels.label! "st_mk_pi") := by
  intro ro V _ _ M nd
  exact ConLecheX86.F2.Compose.Closed.NestC3M.mkPiK_c3M (ro := ro) (V := V) M nd

theorem spine_len_nest_c3M :
    ∀ {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (M : LMap) (V : Views)
      (nd : Nat),
      (ConLecheX86.F2.Prove.F11.spineLenK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
        (Kraken.Labels.label! "spine_len") := by
  intro ro _ _ M V nd
  exact ConLecheX86.F2.Compose.Supply.NestSpineC3M.spine_len_nest_c3M (ro := ro) M V nd

theorem nest_hct_c3M :
    ∀ {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (M : LMap) (V : Views),
      (ConLecheX86.F2.Prove.F11.Leaf.closeTeleG (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 1024).Meets 0
        (Kraken.Labels.label! "ib_close_tele") := by
  intro ro _ _ M V
  exact ConLecheX86.F2.Compose.Closed.NestHctM.nest_hct_c3M (ro := ro) M V

theorem g4t_hno_c3M :
    ∀ {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (M : LMap) {L2 : Lim2}
      (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L → ∀ n : Nat, 96 ≤ n →
      (ConLecheX86.F2.Prove.F11.nestOccROK T n).Meets 0 (Kraken.Labels.label! "ib_nest_occ") := by
  intro ro _ _ M L2 L T hV n hn
  exact ConLecheX86.F2.Compose.Closed.Leg3UpperM.g4t_hno_c3M (ro := ro)
    (by
      intro _ _
      exact ConLecheX86.F2.Compose.Closed.G4TPremsC3.nativeNestOcc_c3 (ro := ro) @ConLecheX86.F2.Compose.Closed.Part293.ib_nest_occ_closed)
    M L T hV n hn

theorem hhlC_c3M :
    ∀ {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (M : LMap) {L2 : Lim2}
      (Lw : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
      (_hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw) (nd : Nat),
      (ConLecheX86.F2.Prove.F11.hasLooseBVarInK T nd).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in") := by
  intro ro _ _ M L2 Lw T hV nd
  exact ConLecheX86.F2.Compose.Closed.Leg3UpperM.hhlC_c3M (ro := ro) M Lw T hV nd

theorem nest_dsClosedK_c3M :
    ∀ {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (M : LMap) (V : Views),
      (ConLecheX86.F2.Prove.F11.NestSt.dsClosedKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)).Meets 0
        (Kraken.Labels.label! "ib_nest_ds_closed") := by
  intro ro _ _ M V
  exact ConLecheX86.F2.Compose.Closed.NestHwsM.nest_dsClosedK_c3M (ro := ro) M V

theorem nest_hws_c3M :
    ∀ {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (M : LMap) (V : Views),
      (ConLecheX86.F2.Prove.F11.NestSt.walkStackKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)).Meets 0
        (Kraken.Labels.label! "ib_nest_walk_stack") := by
  intro ro _ _ M V
  exact ConLecheX86.F2.Compose.Closed.NestHwsM.nest_hws_c3M (ro := ro) M V

theorem nest_hgg_c3M :
    ∀ {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (M : LMap) (V : Views)
      (nd dI : Nat) (_hnd : 112 + dI ≤ nd)
      (_hit : ∀ m : ConLeche.CheckMode,
        (ConLecheX86.F2.Prove.F11.Nest.instTypeKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) m dI).Meets 0
          (Kraken.Labels.label! "ib_nest_inst_type")),
      ∀ m : ConLeche.CheckMode,
        (ConLecheX86.F2.Prove.F11.Nest.growGroupKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) m nd).Meets 0
          (Kraken.Labels.label! "ib_nest_grow_group") := by
  intro ro _ _ M V nd dI hnd hit
  exact ConLecheX86.F2.Compose.Closed.NestHggC3M.nest_hgg_c3M (ro := ro)
    ConLecheX86.F2.Prove.F11.Nest.Proof.ib_nest_grow_group_meetsK M V nd dI hnd hit

theorem ib_nest_ctor_nf_meets_keep :
    ∀ [XHost] {k : Nat} (_hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_state k)
      (T : ConLecheX86.F2.Prove.F11.TierI) {nd ndr : Nat} (_hnd : 96 + ndr ≤ nd)
      (_ha : ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
      (_hr : (ConLecheX86.F2.Prove.F11.NestSt.CtorNf.rfvK T ndr).Meets 0 (Kraken.Labels.label! "ib_replace_fvars")),
      (ConLecheX86.F2.Prove.F11.NestSt.CtorNf.ctorNfKC T nd).Meets 0 (Kraken.Labels.label! "ib_nest_ctor_nf") := by
  intro _ k hk T nd ndr hnd ha hr
  exact ConLecheX86.F2.Prove.F11.NestSt.CtorNf.ib_nest_ctor_nf_meets_keep hk T hnd ha hr

theorem H259 :
    ConLecheX86.F2.Compose.Closed.NestC3PlacedM.Callees := ConLecheX86.F2.Compose.Closed.NestC3PlacedMClosed.callees_closed

end ConLecheX86.F2.Compose.Closed.NckC3MPaid
