import ConLecheX86Text.Version14
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4T.MajorOfModel
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.Nest.PosStated
import ConLecheX86.F2.Prove.F11.Nest.Keeps158
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.GrowGroupKC
import ConLecheX86.F2.Prove.F11.Nest.FrameMatesK
import ConLecheX86.F2.Prove.F11.Nest.FrameMatesAtF2
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.NestState.CtorNfC
import ConLecheX86.F2.Prove.F11.NestState.CtorNfKC
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Prove.F11.G0.Alloc
import ConLecheX86.F2.Prove.F11.G0.NameNodup
import ConLecheX86.F2.Prove.F9.LpsHas
import ConLecheX86.F2.Prove.F9.F9ResolveM
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86.F2.Compose.Bridge.KeptLbv
import ConLecheX86.F2.Compose.Bridge.KeptLbvM
import ConLecheX86.F2.Compose.Bridge.KnotArmsM
import ConLecheX86.F2.Compose.Bridge.OpenPisEC
import ConLecheX86.F2.Compose.Bridge.RfvK
import ConLecheX86.F2.Compose.Bridge.RfvCtorNf
import ConLecheX86.F2.Compose.Bridge.RfvTopKM
import ConLecheX86.F2.Compose.Bridge.WalkFitM
import ConLecheX86.F2.Compose.Bridge.DeclHDM
import ConLecheX86.F2.Compose.Bridge.FvarRangeKM
import ConLecheX86.F2.Compose.Closed.PartCallees
import ConLecheX86.F2.Compose.Closed.NestShareHwfM
import ConLecheX86.F2.Compose.Closed.NestC3PlacedM
import ConLecheX86.F2.Compose.Closed.ESortHesM
import ConLecheX86.F2.Compose.Closed.NestFsC3M
import ConLecheX86.F2.Compose.Closed.G0C3
import ConLecheX86.Hand.F2.Compose.TierF11MR

open Kraken.X64

set_option autoImplicit false

open Kraken.X64.Parser
open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose (Views)
open ConLecheX86.Model (Lim2)

namespace ConLecheX86.F2.Compose.Closed.NckC3M

theorem nest_seven_c3M
    (nest_cycle_c3M : ∀ [XHost] (M : LMap) (V : Views) (T : ConLecheX86.F2.Prove.F11.TierI)
      (_hT : T = ConLecheX86.F2.Compose.TierM.tierOfMR M V)
      {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_pos k)
      (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd nF nN nK cP cD cS ndW ndM ndG : Nat)
      (hnd : nd + 128 ≤ ConLecheX86.Prove.F7.cStackSlack) (hcP : 112 + cP ≤ nd)
      (hcP' : cP + 128 ≤ ConLecheX86.Prove.F7.cStackSlack)
      (hcD : cD + 128 ≤ ConLecheX86.Prove.F7.cStackSlack) (hcS : cS + 112 ≤ ConLecheX86.Prove.F7.cStackSlack)
      (hnK : 72 ≤ nK) (hnN : nN + 80 ≤ ConLecheX86.Prove.F7.cStackSlack)
      (hwh : (ConLecheX86.F2.Prove.F7.whnfC T.V T.K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "whnf"))
      (hnoP : (ConLecheX86.F2.Prove.F11.NestN.nestOccKR T cP).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
      (hfvP : (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK T cP).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
      (hi1P : (ConLecheX86.F2.Prove.F11.Leaf.inst1IK T cP).Meets 0 (Kraken.Labels.label! "inst1_m"))
      (habP : (ConLecheX86.F2.Prove.F11.Nest.Pos.abs1IK T cP).Meets 0 (Kraken.Labels.label! "abs1"))
      (hpiP : (ConLecheX86.F2.Prove.F11.G4.mkPiK T cP).Meets 0 (Kraken.Labels.label! "st_mk_pi"))
      (hslP : (ConLecheX86.F2.Prove.F11.spineLenK T cP).Meets 0 (Kraken.Labels.label! "spine_len"))
      (hsfP : (ConLecheX86.F2.Prove.F11.G2.spineFillG T cP).Meets 0 (Kraken.Labels.label! "spine_fill"))
      (hfvD : (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK T cD).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
      (hin1D : (ConLecheX86.F2.Prove.F11.Leaf.inst1IK T cD).Meets 0 (Kraken.Labels.label! "inst1_m"))
      (hnn : ConLecheX86.Prove.F11.G0.nameNodupC.Meets 0 (Kraken.Labels.label! "ib_name_nodup"))
      (hil : (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T EL cS).Meets 0 (Kraken.Labels.label! "inst_lparams"))
      (hcr : (ConLecheX86.F2.Prove.F11.Nest.ncrKC T cS).Meets 0 (Kraken.Labels.label! "ib_nest_crest"))
      (hin : (ConLecheX86.F2.Prove.F7.inferC T.V T.K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "infer"))
      (hes : (ConLecheX86.F2.Prove.F11.ensureSortKC T cS).Meets 0 (Kraken.Labels.label! "ensure_sort"))
      (hwf : (ConLecheX86.F2.Prove.F11.walkFuelK T cS).Meets 0 (Kraken.Labels.label! "ib_walk_fuel"))
      (hal : ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
      (hct : (ConLecheX86.F2.Prove.F11.Leaf.closeTeleG T cS).Meets 0 (Kraken.Labels.label! "ib_close_tele"))
      (hsu : (@ConLecheX86.F2.Prove.F11.G0.structUsedLaterC _ ConLecheX86.Model.RState T.I).Meets 0
        (Kraken.Labels.label! "ib_struct_used_later"))
      (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
      (hsf : (ConLecheX86.F2.Prove.F11.G2.spineFillG T cS).Meets 0 (Kraken.Labels.label! "spine_fill"))
      (hno : (ConLecheX86.F2.Prove.F11.nestOccROK T cS).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
      (hnf : (ConLecheX86.F2.Prove.F11.NestSt.CtorNf.ctorNfKC T cS).Meets 0
        (Kraken.Labels.label! "ib_nest_ctor_nf"))
      (hki : ConLecheX86.Prove.F11.NestSt.keyInC.Meets 0 (Kraken.Labels.label! "ib_key_in"))
      (hdc : (ConLecheX86.F2.Prove.F11.NestSt.dsClosedKC T).Meets 0 (Kraken.Labels.label! "ib_nest_ds_closed"))
      (hws : (ConLecheX86.F2.Prove.F11.NestSt.walkStackKC T).Meets 0
        (Kraken.Labels.label! "ib_nest_walk_stack"))
      (hfm : (ConLecheX86.F2.Prove.F11.Nest.frameMatesKC T ndM).Meets 0
        (Kraken.Labels.label! "ib_nest_frame_mates"))
      (hgg : ∀ m, (ConLecheX86.F2.Prove.F11.Nest.growGroupKC T m ndG).Meets 0
        (Kraken.Labels.label! "ib_nest_grow_group"))
      (hag : (ConLecheX86.F2.Prove.F11.NestSt.acceptKC T).Meets 0 (Kraken.Labels.label! "ib_nest_accept_group"))
      (hndM : ndM + 112 ≤ ConLecheX86.Prove.F7.cStackSlack) (hndG : ndG + 112 ≤ ConLecheX86.Prove.F7.cStackSlack)
      (hnF : nF + 112 ≤ ConLecheX86.Prove.F7.cStackSlack)
      (hc240 : nd + 240 ≤ ConLecheX86.Prove.F7.cStackSlack)
      (hfkc : (ConLecheX86.F2.Prove.F11.Leaf.fkcC T nd).Meets 0 (Kraken.Labels.label! "ib_family_key_checks"))
      (hpb : (@ConLecheX86.F2.Prove.F11.G0.piBindersC _ ConLecheX86.Model.RState T.I).Meets 0
        (Kraken.Labels.label! "ib_pi_binders"))
      (hgc : (ConLecheX86.F2.Prove.F11.Nest.groupCtorsC T EL nd).Meets 0
        (Kraken.Labels.label! "ib_nest_group_ctors"))
      (hfvF : (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK T nd).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
      (hfs : ∀ mode, (ConLecheX86.F2.Prove.F11.Nest.frameSortsKC T mode nd).Meets 0
        (Kraken.Labels.label! "ib_nest_frame_sorts"))
      (ndc ndo ndh ndf nda ndi : Nat) (hnC : 112 + (ndc + ndo + ndh + ndf + nda + ndi + nK) ≤ nd)
      (hq : ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf.QuotSlot T.V)
      (hctC : (ConLecheX86.F2.Prove.F11.Nest.nestContainerC T EL ndc).Meets 0
        (Kraken.Labels.label! "ib_nest_container"))
      (hnoC : (ConLecheX86.F2.Prove.F11.NestN.nestOccKR T ndo).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
      (hhlC : (ConLecheX86.F2.Prove.F11.hasLooseBVarInK T ndh).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
      (hfrC : (ConLecheX86.F2.Prove.F11.fvarRangeK T ndf).Meets 0 (Kraken.Labels.label! "ib_fvar_range"))
      (hit : ∀ mode, (ConLecheX86.F2.Prove.F11.Nest.instTypeKC T mode ndi).Meets 0
        (Kraken.Labels.label! "ib_nest_inst_type"))
      {L2 : Lim2} (K : ConLecheX86.F2.Compose.Bridge.Kept.KeptKRel L2 T.V)
      (L : ConLecheX86.F2.Compose.Bridge.Kept.KeptLbv L2 T.V K),
      (ConLecheX86.F2.Prove.F11.Nest.npC T nd).Meets 0 (Kraken.Labels.label! "ib_nest_pos") ∧
        (ConLecheX86.F2.Prove.F11.Nest.nfdC T nd).Meets 0 (Kraken.Labels.label! "ib_nest_fields") ∧
        (ConLecheX86.F2.Prove.F11.Nest.ncsC T EL nd).Meets 0 (Kraken.Labels.label! "ib_nest_ctors") ∧
        (ConLecheX86.F2.Prove.F11.Nest.nfC T nF).Meets 0 (Kraken.Labels.label! "ib_nest_frame") ∧
        (ConLecheX86.F2.Prove.F11.Nest.ncnC T nN).Meets 0 (Kraken.Labels.label! "ib_nest_cont_new") ∧
        (ConLecheX86.F2.Prove.F11.Nest.nckC T nK).Meets 0 (Kraken.Labels.label! "ib_nest_cont_key") ∧
        (ConLecheX86.F2.Prove.F11.Nest.ncC T nd).Meets 0 (Kraken.Labels.label! "ib_nest_cont"))
    (hit_c3M : ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata] {M : LMap} {Lb : Nat}
      (_hM : M.Is Lb) (V : Views)
      (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V)
      (_hft : ∀ mode : ConLeche.CheckMode,
        (ConLecheX86.F2.Prove.F11.Leaf.famTeleXK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) mode L 944).Meets 0
          (Kraken.Labels.label! "ib_family_telescope")),
      ∀ mode : ConLeche.CheckMode,
        (ConLecheX86.F2.Prove.F11.Nest.instTypeKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) mode 1024).Meets 0
          (Kraken.Labels.label! "ib_nest_inst_type"))
    (instLPXK_c3M : ∀ {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version14.code ro] (M : LMap) {L2 : Lim2}
      (Lw : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw →
      ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) {nd : Nat}, 32 ≤ nd →
      (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T L nd).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (famTele_c3M_closed : ∀ [XHost] {ro : Program} {M : LMap} {Lb : Nat} (_hM : M.Is Lb) {L2 : Lim2}
      (Lw : ConLecheX86.F2.Prove.View.WholeLaws L2) [HostOf ConLecheX86.Text.Version14.code ro]
      (T : ConLecheX86.F2.Prove.F11.TierI), T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw →
      ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat), 112 ≤ nd →
      (ConLecheX86.F2.Prove.F7.whnfC T.V T.K ConLecheX86.Model.knotFuel).Meets 0 (Kraken.Labels.label! "whnf") →
      ∀ mode : ConLeche.CheckMode,
        (ConLecheX86.F2.Prove.F11.Leaf.famTeleXK T mode L nd).Meets 0 (Kraken.Labels.label! "ib_family_telescope"))
    (nestContainerC_tierOfM : ∀ (M : LMap) {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version14.code ro] (V : Views)
      (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V),
      (ConLecheX86.F2.Prove.F11.Nest.nestContainerC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) EL 80).Meets 0
        (Kraken.Labels.label! "ib_nest_container"))
    (inst1IK_m_tierOfM : ∀ (M : LMap) {Lb : Nat} (_hM : M.Is Lb) {ro : Program} [XHost]
      [HostOf ConLecheX86.Text.Version14.code ro] (V : Views),
      (ConLecheX86.F2.Prove.F11.Leaf.inst1IK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 1024).Meets 0
        (Kraken.Labels.label! "inst1_m"))
    (abs1IK_tierOfM : ∀ (M : LMap) {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version14.code ro] (V : Views),
      (ConLecheX86.F2.Prove.F11.Nest.Pos.abs1IK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 1024).Meets 0
        (Kraken.Labels.label! "abs1"))
    (quotSlot_tierOfM : ∀ (M : LMap) [XHost] (V : Views),
      ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf.QuotSlot (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V)
    (ib_replace_fvars_closed_placed : ∀ [XHost] {k : Nat} (_hk : XInfixAt ConLecheX86.Text.F2.fn.ib_replace_fvars k)
      {k_app k_lam k_pi k_let k_proj k_sort k_const k_fvar k_lzero k_gf k_appn k_wrap : Nat}
      (_p_st_mk_app : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_app k_app)
      (_p_st_mk_lam : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_lam k_lam)
      (_p_st_mk_pi : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_pi k_pi)
      (_p_st_mk_let : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_let k_let)
      (_p_st_mk_proj : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_proj k_proj)
      (_p_st_mk_sort : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_sort k_sort)
      (_p_st_mk_const : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_const k_const)
      (_p_st_mk_fvar : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_fvar k_fvar)
      (_p_st_mk_lzero : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_lzero k_lzero)
      (_p_st_gen_fix : XInfixAt ConLecheX86.Text.Version14.fn.st_gen_fix k_gf)
      (_p_mk_app_n : XInfixAt ConLecheX86.Text.Version14.fn.mk_app_n k_appn)
      (_p_walk_wrap : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k_wrap)
      (i0 : ConLecheX86.Prove.Store.StoreTImg) (st0 : ConLecheX86.Model.Store) (dg : Nat)
      (_hdg64 : dg + 32 < 2 ^ 64) (_hdg32 : dg + 32 < 2 ^ 32) (dd : Nat),
      (ConLecheX86.F2.Prove.F11.Rfv.rfvTopC (ConLecheX86.F2.Compose.Bridge.RfvK.rfvV i0 st0) (dg + 32) dd).Meets
        (dd + 32) (Kraken.Labels.label! "ib_replace_fvars"))
    (openPisEC_c3M : ∀ [XHost] {ro : Program} [HostOf ConLecheX86.Text.Version14.code ro] (M : LMap) {L2 : Lim2}
      (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
      (_hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {nd : Nat} (_hnd : 80 ≤ nd),
      (ConLecheX86.F2.Prove.F11.openPisEC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (fieldSortsG_c3M : ∀ [XHost] {ro : Program} [HostOf ConLecheX86.Text.Version14.code ro] (M : LMap) (_V : Views)
      {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
      (_hTV : T.V = ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L) (c nd : Nat) (_hnd : 80 + c ≤ nd) (_h48 : 48 ≤ c)
      (_hin : (ConLecheX86.F2.Prove.F7.inferC T.V T.K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "infer"))
      (_hes : (ConLecheX86.F2.Prove.F11.ensureSortKC T c).Meets 0 (Kraken.Labels.label! "ensure_sort")),
      (ConLecheX86.F2.Prove.F11.Leaf.fieldSortsG T nd).Meets 0 (Kraken.Labels.label! "ib_field_sorts"))
    (nest_occ_closed_wholeM : ∀ [XHost] {code ro : Program} [HostOf code ro]
      (_P_lps_has : ConLecheX86.Text.F2.fn.lps_has <:+: code) (_P_walk_wrap : ConLecheX86.Text.F2.fn.walk_wrap <:+: code)
      (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
      (_hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {k : Nat}
      (_hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_occ k) {n : Nat} (_hn : 48 ≤ n),
      (ConLecheX86.F2.Prove.F11.NestN.nestOccKR T n).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (mkFVarIK_c3M : ∀ {ro : Program} {V : Views} [XHost] [HostOf ConLecheX86.Text.Version14.code ro] (M : LMap) (nf : Nat),
      (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nf).Meets 0
        (Kraken.Labels.label! "st_mk_fvar"))
    (mkPiK_c3M : ∀ {ro : Program} {V : Views} [XHost] [HostOf ConLecheX86.Text.Version14.code ro] (M : LMap) (nd : Nat),
      (ConLecheX86.F2.Prove.F11.G4.mkPiK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
        (Kraken.Labels.label! "st_mk_pi"))
    (spine_len_nest_c3M : ∀ {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version14.code ro] (M : LMap) (V : Views)
      (nd : Nat),
      (ConLecheX86.F2.Prove.F11.spineLenK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
        (Kraken.Labels.label! "spine_len"))
    (hcr_c3M : ∀ {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version14.code ro] (M : LMap) {Lb : Nat} (_hM : M.Is Lb)
      (V : Views),
      (ConLecheX86.F2.Prove.F11.Nest.ncrKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 1024).Meets 0
        (Kraken.Labels.label! "ib_nest_crest"))
    (nest_hct_c3M : ∀ {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version14.code ro] (M : LMap) (V : Views),
      (ConLecheX86.F2.Prove.F11.Leaf.closeTeleG (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 1024).Meets 0
        (Kraken.Labels.label! "ib_close_tele"))
    (g4t_hno_c3M : ∀ {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version14.code ro] (M : LMap) {L2 : Lim2}
      (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L → ∀ n : Nat, 48 ≤ n →
      (ConLecheX86.F2.Prove.F11.nestOccROK T n).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (hhlC_c3M : ∀ {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version14.code ro] (M : LMap) {L2 : Lim2}
      (Lw : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
      (_hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw) (nd : Nat),
      (ConLecheX86.F2.Prove.F11.hasLooseBVarInK T nd).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (nest_dsClosedK_c3M : ∀ {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version14.code ro] (M : LMap) (V : Views),
      (ConLecheX86.F2.Prove.F11.NestSt.dsClosedKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)).Meets 0
        (Kraken.Labels.label! "ib_nest_ds_closed"))
    (nest_hws_c3M : ∀ {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version14.code ro] (M : LMap) (V : Views),
      (ConLecheX86.F2.Prove.F11.NestSt.walkStackKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)).Meets 0
        (Kraken.Labels.label! "ib_nest_walk_stack"))
    (nest_hgg_c3M : ∀ {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version14.code ro] (M : LMap) (V : Views)
      (nd dI : Nat) (_hnd : 112 + dI ≤ nd)
      (_hit : ∀ m : ConLeche.CheckMode,
        (ConLecheX86.F2.Prove.F11.Nest.instTypeKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) m dI).Meets 0
          (Kraken.Labels.label! "ib_nest_inst_type")),
      ∀ m : ConLeche.CheckMode,
        (ConLecheX86.F2.Prove.F11.Nest.growGroupKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) m nd).Meets 0
          (Kraken.Labels.label! "ib_nest_grow_group"))
    (fkc_c3M_tier : ∀ (M : LMap) {Lb : Nat} (_hM : M.Is Lb) {ro : Program} [XHost]
      [HostOf ConLecheX86.Text.Version14.code ro] (V : Views)
      (_EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V)
      (_hwh : (ConLecheX86.F2.Prove.F7.whnfC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "whnf"))
      (_hin : (ConLecheX86.F2.Prove.F7.inferC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "infer"))
      (_hdq : (ConLecheX86.F2.Prove.F7.defeqC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "defeq")),
      ∀ nd : Nat, 208 ≤ nd →
        (ConLecheX86.F2.Prove.F11.Leaf.fkcC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
          (Kraken.Labels.label! "ib_family_key_checks"))
    (group_ctors_c3M : ∀ {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version14.code ro] (M : LMap) (V : Views)
      (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V) {nd : Nat}
      (_hnd : 160 ≤ nd)
      (_hnc : (ConLecheX86.F2.Prove.F11.Nest.nestContainerC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) EL 80).Meets 0
        (Kraken.Labels.label! "ib_nest_container"))
      (_hal : ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")),
      (ConLecheX86.F2.Prove.F11.Nest.groupCtorsC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) EL nd).Meets 0
        (Kraken.Labels.label! "ib_nest_group_ctors"))
    (ib_nest_ctor_nf_meets_keep : ∀ [XHost] {k : Nat} (_hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_state k)
      (T : ConLecheX86.F2.Prove.F11.TierI) {nd ndr : Nat} (_hnd : 96 + ndr ≤ nd)
      (_ha : ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
      (_hr : (ConLecheX86.F2.Prove.F11.NestSt.CtorNf.rfvK T ndr).Meets 0 (Kraken.Labels.label! "ib_replace_fvars")),
      (ConLecheX86.F2.Prove.F11.NestSt.CtorNf.ctorNfKC T nd).Meets 0 (Kraken.Labels.label! "ib_nest_ctor_nf"))
    (H259 : ConLecheX86.F2.Compose.Closed.NestC3PlacedM.Callees)
    (M : LMap) {Lb : Nat} (hM : M.Is Lb) (V : Views) :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata],
      (ConLecheX86.F2.Prove.F7.whnfC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "whnf") →
      (ConLecheX86.F2.Prove.F7.inferC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "infer") →
      (ConLecheX86.F2.Prove.F7.defeqC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "defeq") →
      (ConLecheX86.F2.Prove.F11.Nest.nckC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 256).Meets 0
        (Kraken.Labels.label! "ib_nest_cont_key") := by
  intro _ _ hwh hin hdq
  have hV : (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL :=
    ConLecheX86.F2.Compose.TierM.theTierM_V_wholeR M V.WL
  let EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V :=
    ConLecheX86.F2.Prove.F9.UcM.envLinkWholeM M V.WL
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F11Nest1_ib_nest_pos
  have hal : ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc") :=
    ConLecheX86.F2.Compose.Closed.PartCallees.ib_alloc_closed_c3 (ro := ConLecheX86.Text.Version14.rodata)
  have hes : (ConLecheX86.F2.Prove.F11.ensureSortKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 1024).Meets 0
      (Kraken.Labels.label! "ensure_sort") :=
    ConLecheX86.F2.Compose.Closed.ESortHesM.hes_nest_cycle_c3M (ro := ConLecheX86.Text.Version14.rodata) M V hwh
  have hit : ∀ mode, (ConLecheX86.F2.Prove.F11.Nest.instTypeKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) mode
      1024).Meets 0 (Kraken.Labels.label! "ib_nest_inst_type") :=
    hit_c3M hM V EL
      (famTele_c3M_closed (ro := ConLecheX86.Text.Version14.rodata) hM V.WL
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV EL 944 (by decide) hwh)
  have hctC : (ConLecheX86.F2.Prove.F11.Nest.nestContainerC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) EL
      80).Meets 0 (Kraken.Labels.label! "ib_nest_container") :=
    nestContainerC_tierOfM (ro := ConLecheX86.Text.Version14.rodata) M V EL
  have hnn : ConLecheX86.Prove.F11.G0.nameNodupC.Meets 0 (Kraken.Labels.label! "ib_name_nodup") := by
    obtain ⟨_, hknn⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_F11G0_1_ib_name_nodup
    obtain ⟨_, hklh⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_Lps_lps_has
    exact ConLecheX86.F2.Prove.F11.G0.NameNodup.ib_name_nodup_meets hknn
      (ConLecheX86.F2.Prove.F9.LpsHas.lps_has_meets_f2 hklh)
  have hfm : (ConLecheX86.F2.Prove.F11.Nest.frameMatesKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 48).Meets 0
      (Kraken.Labels.label! "ib_nest_frame_mates") := by
    obtain ⟨_, hkg⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_F11Nest2_ib_nest_group
    obtain ⟨_, hkef⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_G6a1_env_find
    obtain ⟨_, hkal⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_F11G0_1_ib_alloc
    exact ConLecheX86.F2.Prove.F11.Nest.FrameMatesAtF2.ib_nest_frame_mates_meets_K hkg
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V) (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) rfl
      (ConLecheX86.F2.Prove.Env.EnvFind.env_find_meets hkef)
      (ConLecheX86.F2.Prove.F11.G0.Alloc.ib_alloc_meets_f2 hkal)
  have hnf : (ConLecheX86.F2.Prove.F11.NestSt.CtorNf.ctorNfKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
      1024).Meets 0 (Kraken.Labels.label! "ib_nest_ctor_nf") := by
    obtain ⟨_, hks⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_F11Nest1_ib_nest_state
    obtain ⟨_, p_rf⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_F11Walk2_ib_replace_fvars
    obtain ⟨_, p_app⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_app
    obtain ⟨_, p_lam⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_lam
    obtain ⟨_, p_pi⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_pi
    obtain ⟨_, p_let⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_let
    obtain ⟨_, p_proj⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_proj
    obtain ⟨_, p_sort⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_mk_sort
    obtain ⟨_, p_const⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_mk_const
    obtain ⟨_, p_fvar⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_mk_fvar
    obtain ⟨_, p_lzero⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_mk_lzero
    obtain ⟨_, p_gf⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_gen_fix
    obtain ⟨_, p_appn⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_F5B1_mk_app_n
    obtain ⟨_, p_wrap⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_walk_wrap
    have h64 : 0 + 32 < 2 ^ 64 := by decide
    have h32 : 0 + 32 < 2 ^ 32 := by decide
    have hsF : 80 + (0 + 32) ≤ ConLecheX86.Prove.F7.cStackSlack := by
      unfold ConLecheX86.Prove.F7.cStackSlack; omega
    have hrf : (ConLecheX86.F2.Prove.F11.ReplaceK.replaceFVarsK (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
        32).Meets 0 (Kraken.Labels.label! "ib_replace_fvars") :=
      ConLecheX86.F2.Compose.Bridge.RfvTopKM.replaceFVarsK_of_rfvTopCM M V.WL
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV (dm := 0 + 32) (by omega) hsF
        (ConLecheX86.F2.Compose.Bridge.WalkFitM.hwfit_wholeM M V.WL)
        (ConLecheX86.F2.Compose.Bridge.DeclHDM.declWordOK_wholeM M V.WL)
        (fun vi0 st0 dd => ib_replace_fvars_closed_placed
          p_rf p_app p_lam p_pi p_let p_proj p_sort p_const p_fvar p_lzero p_gf p_appn p_wrap
          vi0 st0 0 h64 h32 dd)
    exact ib_nest_ctor_nf_meets_keep hks
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V) (ndr := 32) (by omega) hal
      (ConLecheX86.F2.Compose.Bridge.RfvCtorNf.rfvK_of_replaceFVarsK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hrf)
  have hop : (ConLecheX86.F2.Prove.F11.openPisEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 80).Meets 0
      (Kraken.Labels.label! "ib_open_pis") :=
    openPisEC_c3M (ro := ConLecheX86.Text.Version14.rodata) M V.WL
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV (Nat.le_refl 80)
  have hfsG : (ConLecheX86.F2.Prove.F11.Leaf.fieldSortsG (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 1104).Meets 0
      (Kraken.Labels.label! "ib_field_sorts") :=
    fieldSortsG_c3M (ro := ConLecheX86.Text.Version14.rodata) M V V.WL
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V) rfl 1024 1104 (by decide) (by decide) hin hes
  have hnoX : (ConLecheX86.F2.Prove.F11.NestN.nestOccKR (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 1024).Meets 0
      (Kraken.Labels.label! "ib_nest_occ") ∧
      (ConLecheX86.F2.Prove.F11.NestN.nestOccKR (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 256).Meets 0
      (Kraken.Labels.label! "ib_nest_occ") := by
    obtain ⟨_, hko⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_F11Walk1_ib_nest_occ
    exact ⟨nest_occ_closed_wholeM (ro := ConLecheX86.Text.Version14.rodata)
        ConLecheX86.F2.Compose.Placed3.inf3t_Lps_lps_has ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_walk_wrap
        M V.WL (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV hko (by omega),
      nest_occ_closed_wholeM (ro := ConLecheX86.Text.Version14.rodata)
        ConLecheX86.F2.Compose.Placed3.inf3t_Lps_lps_has ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_walk_wrap
        M V.WL (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV hko (by omega)⟩
  have h7 := nest_cycle_c3M M V (ConLecheX86.F2.Compose.TierM.tierOfMR M V) rfl
    (hk := hk) (EL := EL) (nd := 4096) (nF := 4096) (nN := 4096) (nK := 256) (cP := 1024) (cD := 1024)
    (cS := 1024) (ndW := 0) (ndM := 48) (ndG := 2048)
    (hnd := by first | omega | (simp only [ConLecheX86.Prove.F7.cStackSlack]; omega)) (hcP := by omega)
    (hcP' := by first | omega | (simp only [ConLecheX86.Prove.F7.cStackSlack]; omega))
    (hcD := by first | omega | (simp only [ConLecheX86.Prove.F7.cStackSlack]; omega))
    (hcS := by first | omega | (simp only [ConLecheX86.Prove.F7.cStackSlack]; omega)) (hnK := by omega)
    (hnN := by first | omega | (simp only [ConLecheX86.Prove.F7.cStackSlack]; omega))
    (hwh := hwh)
    (hnoP := hnoX.1)
    (hfvP := mkFVarIK_c3M (ro := ConLecheX86.Text.Version14.rodata) (V := V) M 1024)
    (hi1P := inst1IK_m_tierOfM M hM (ro := ConLecheX86.Text.Version14.rodata) V)
    (habP := abs1IK_tierOfM M (ro := ConLecheX86.Text.Version14.rodata) V)
    (hpiP := mkPiK_c3M (ro := ConLecheX86.Text.Version14.rodata) (V := V) M 1024)
    (hslP := spine_len_nest_c3M (ro := ConLecheX86.Text.Version14.rodata) M V 1024)
    (hsfP := ConLecheX86.F2.Compose.Closed.NestC3PlacedM.hsf_cM (ro := ConLecheX86.Text.Version14.rodata) M V)
    (hfvD := mkFVarIK_c3M (ro := ConLecheX86.Text.Version14.rodata) (V := V) M 1024)
    (hin1D := inst1IK_m_tierOfM M hM (ro := ConLecheX86.Text.Version14.rodata) V)
    (hnn := hnn)
    (hil := instLPXK_c3M (ro := ConLecheX86.Text.Version14.rodata)
      M V.WL (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV EL (by decide))
    (hcr := hcr_c3M (ro := ConLecheX86.Text.Version14.rodata) M hM V)
    (hin := hin) (hes := hes)
    (hwf := ConLecheX86.F2.Compose.Closed.NestShareHwfM.walkFuelK_tierOfM
      (ro := ConLecheX86.Text.Version14.rodata) M V)
    (hal := hal)
    (hct := nest_hct_c3M (ro := ConLecheX86.Text.Version14.rodata) M V)
    (hsu := ConLecheX86.F2.Compose.Closed.NestC3PlacedM.hsu_cM H259 (ro := ConLecheX86.Text.Version14.rodata) M V)
    (hsl := ConLecheX86.F2.Compose.Closed.NestC3PlacedM.hsl_cM (ro := ConLecheX86.Text.Version14.rodata))
    (hsf := ConLecheX86.F2.Compose.Closed.NestC3PlacedM.hsf_cM (ro := ConLecheX86.Text.Version14.rodata) M V)
    (hno := g4t_hno_c3M (ro := ConLecheX86.Text.Version14.rodata)
      M V.WL (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV 1024 (by decide))
    (hnf := hnf)
    (hki := ConLecheX86.F2.Compose.Closed.NestC3PlacedM.hki_cM (ro := ConLecheX86.Text.Version14.rodata))
    (hdc := nest_dsClosedK_c3M (ro := ConLecheX86.Text.Version14.rodata) M V)
    (hws := nest_hws_c3M (ro := ConLecheX86.Text.Version14.rodata) M V)
    (hfm := hfm)
    (hgg := nest_hgg_c3M (ro := ConLecheX86.Text.Version14.rodata) M V 2048 1024 (by omega) hit)
    (hag := ConLecheX86.F2.Compose.Closed.NestC3PlacedM.hag_cM H259 (ro := ConLecheX86.Text.Version14.rodata) M V)
    (hndM := by first | omega | (simp only [ConLecheX86.Prove.F7.cStackSlack]; omega))
    (hndG := by first | omega | (simp only [ConLecheX86.Prove.F7.cStackSlack]; omega))
    (hnF := by first | omega | (simp only [ConLecheX86.Prove.F7.cStackSlack]; omega))
    (hc240 := by first | omega | (simp only [ConLecheX86.Prove.F7.cStackSlack]; omega))
    (hfkc := fkc_c3M_tier M hM (ro := ConLecheX86.Text.Version14.rodata) V EL hwh hin hdq 4096 (by decide))
    (hpb := ConLecheX86.F2.Compose.Closed.NestC3PlacedM.hpb_cM (ro := ConLecheX86.Text.Version14.rodata) M V)
    (hgc := group_ctors_c3M (ro := ConLecheX86.Text.Version14.rodata) M V EL (by decide) hctC hal)
    (hfvF := mkFVarIK_c3M (ro := ConLecheX86.Text.Version14.rodata) (V := V) M 4096)
    (hfs := ConLecheX86.F2.Compose.Closed.NestFsC3M.frame_sorts_c3M_tierOf
      (ro := ConLecheX86.Text.Version14.rodata) M V 4096 (by decide) hop hfsG)
    (ndc := 80) (ndo := 256) (ndh := 256) (ndf := 256) (nda := 256) (ndi := 1024) (hnC := by omega)
    (hq := quotSlot_tierOfM M V)
    (hctC := hctC)
    (hnoC := hnoX.2)
    (hhlC := hhlC_c3M (ro := ConLecheX86.Text.Version14.rodata)
      M V.WL (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV 256)
    (hfrC := ConLecheX86.F2.Compose.Bridge.FvarRangeKM.fvarRangeK_wholeM M V.WL
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV (by decide)
      (@ConLecheX86.F2.Compose.Closed.G0C3.ib_fvar_range_closed_c3 ConLecheX86.Text.Version14.rodata _ _
        ConLecheX86.Model.RState (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I))
    (hit := hit)
    (K := ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M V.WL)
    (L := ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptLbvM M V.WL)
  exact h7.2.2.2.2.2.1

theorem seedsKC_c3M
    (seeds_c3M : ∀ (M : LMap) (V : Views),
      ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata] (nK : Nat), nK ≤ 1024 →
      (∀ mode, (ConLecheX86.F2.Prove.F11.Nest.instTypeKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) mode
        1024).Meets 0 (Kraken.Labels.label! "ib_nest_inst_type")) →
      (ConLecheX86.F2.Prove.F11.Nest.nckC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nK).Meets 0
        (Kraken.Labels.label! "ib_nest_cont_key") →
      (ConLecheX86.F2.Prove.F11.Nest.seedsKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)).Meets 0
        (Kraken.Labels.label! "ib_nest_seeds"))
    (nest_seven : ∀ (M : LMap) {Lb : Nat} (_hM : M.Is Lb) (V : Views),
      ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata],
      (ConLecheX86.F2.Prove.F7.whnfC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "whnf") →
      (ConLecheX86.F2.Prove.F7.inferC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "infer") →
      (ConLecheX86.F2.Prove.F7.defeqC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "defeq") →
      (ConLecheX86.F2.Prove.F11.Nest.nckC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 256).Meets 0
        (Kraken.Labels.label! "ib_nest_cont_key"))
    (hit_c3M : ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata] {M : LMap} {Lb : Nat}
      (_hM : M.Is Lb) (V : Views)
      (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V)
      (_hft : ∀ mode : ConLeche.CheckMode,
        (ConLecheX86.F2.Prove.F11.Leaf.famTeleXK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) mode L 944).Meets 0
          (Kraken.Labels.label! "ib_family_telescope")),
      ∀ mode : ConLeche.CheckMode,
        (ConLecheX86.F2.Prove.F11.Nest.instTypeKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) mode 1024).Meets 0
          (Kraken.Labels.label! "ib_nest_inst_type"))
    (famTele_c3M_closed : ∀ [XHost] {ro : Program} {M : LMap} {Lb : Nat} (_hM : M.Is Lb) {L2 : Lim2}
      (Lw : ConLecheX86.F2.Prove.View.WholeLaws L2) [HostOf ConLecheX86.Text.Version14.code ro]
      (T : ConLecheX86.F2.Prove.F11.TierI), T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw →
      ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat), 112 ≤ nd →
      (ConLecheX86.F2.Prove.F7.whnfC T.V T.K ConLecheX86.Model.knotFuel).Meets 0 (Kraken.Labels.label! "whnf") →
      ∀ mode : ConLeche.CheckMode,
        (ConLecheX86.F2.Prove.F11.Leaf.famTeleXK T mode L nd).Meets 0 (Kraken.Labels.label! "ib_family_telescope"))
    (M : LMap) {Lb : Nat} (hM : M.Is Lb) (V : Views) :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata],
      (ConLecheX86.F2.Prove.F7.whnfC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "whnf") →
      (ConLecheX86.F2.Prove.F7.inferC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "infer") →
      (ConLecheX86.F2.Prove.F7.defeqC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "defeq") →
      (ConLecheX86.F2.Prove.F11.Nest.seedsKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)).Meets 0
        (Kraken.Labels.label! "ib_nest_seeds") := by
  intro _ _ hwh hin hdq
  have hV : (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL :=
    ConLecheX86.F2.Compose.TierM.theTierM_V_wholeR M V.WL
  let EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V :=
    ConLecheX86.F2.Prove.F9.UcM.envLinkWholeM M V.WL
  exact seeds_c3M M V 256 (by decide)
    (hit_c3M hM V EL
      (famTele_c3M_closed (ro := ConLecheX86.Text.Version14.rodata) hM V.WL
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV EL 944 (by decide) hwh))
    (nest_seven M hM V hwh hin hdq)

end ConLecheX86.F2.Compose.Closed.NckC3M
