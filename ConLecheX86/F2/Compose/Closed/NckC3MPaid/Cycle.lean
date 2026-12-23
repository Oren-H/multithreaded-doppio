import ConLecheX86.F2.Compose.Closed.NckC3M
import ConLecheX86.F2.Prove.F11.NestCycleAll
import ConLecheX86.F2.Prove.F11.Nest.ContH2
import ConLecheX86.F2.Prove.F11.Nest.PosMeetsClosed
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

namespace ConLecheX86.F2.Compose.Closed.NckC3MPaid

theorem nest_cycle_c3M :
    ∀ [XHost] (M : LMap) (V : Views) (T : ConLecheX86.F2.Prove.F11.TierI)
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
        (ConLecheX86.F2.Prove.F11.Nest.ncC T nd).Meets 0 (Kraken.Labels.label! "ib_nest_cont") := by
  intro _ M V T _hT k hk EL nd nF nN nK cP cD cS ndW ndM ndG hnd hcP hcP' hcD hcS hnK hnN hwh hnoP hfvP hi1P habP
    hpiP hslP hsfP hfvD hin1D hnn hil hcr hin hes hwf hal hct hsu hsl hsf hno hnf hki hdc hws hfm hgg hag hndM hndG
    hnF hc240 hfkc hpb hgc hfvF hfs ndc ndo ndh ndf nda ndi hnC hq hctC hnoC hhlC hfrC hit L2 K L
  exact ConLecheX86.F2.Prove.F11.Nest.CycleAll.nest_cycle_allPNFC T hk EL nd nF nN nK cP cD cS ndW ndM ndG hnd hcP
    hcP' hcD hcS hnK hnN hwh hnoP hfvP hi1P habP hpiP hslP hsfP hfvD hin1D hnn hil hcr hin hes hwf hal hct hsu hsl hsf
    hno hnf hki hdc hws hfm hgg hag hndM hndG hnF hc240 hfkc hpb hgc hfvF hfs ndc ndo ndh ndf nda ndi hnC hq
    (ConLecheX86.F2.Prove.F11.Nest.Cont.pinQuotHitF2_holds T) hctC hnoC hhlC hfrC hit
    (fun hk' => ConLecheX86.F2.Prove.F11.Nest.ib_nest_pos_meets_fuel_closed T hk') K L

/-- The check that `nest_cycle_c3M` has exactly the type of `nest_seven_c3M`'s binder: it is accepted there. -/
example : True := by
  have _h := @ConLecheX86.F2.Compose.Closed.NckC3M.nest_seven_c3M @nest_cycle_c3M
  trivial

end ConLecheX86.F2.Compose.Closed.NckC3MPaid
