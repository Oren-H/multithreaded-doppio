import ConLecheX86.F2.Compose.Bridge.RfvDoor
import ConLecheX86.F2.Compose.Supply.ZeroWordsText
import ConLecheX86.F2.Compose.Closed.GenRecM
import ConLecheX86.F2.Compose.Closed.FAEM
import ConLecheX86.F2.Compose.Closed.FAEMKDis
import ConLecheX86.F2.Compose.Closed.TmajAtC3M
import ConLecheX86.F2.Compose.Closed.TmajAtC3MDis
import ConLecheX86.F2.Compose.Closed.ib_target_params_defeq
import ConLecheX86.F2.Compose.Closed.ib_target_params_defeqM
import ConLecheX86.F2.Compose.Closed.ib_target_params_defeqMDis
import ConLecheX86.F2.Compose.Closed.ib_alloc
import ConLecheX86.F2.Compose.Closed.has_loose_bvar_in
import ConLecheX86.F2.Compose.Closed.walk_wrap
import ConLecheX86.F2.Compose.Bridge.Reindex
import ConLecheX86.F2.Compose.Bridge.RfvK
import ConLecheX86.F2.Compose.Bridge.RfvCanonEraseKM
import ConLecheX86.F2.Compose.Bridge.WscopedKnotM
import ConLecheX86.F2.Compose.Bridge.SatWalk
import ConLecheX86.F2.Prove.F11.DabsKnot152M
import ConLecheX86.F2.Prove.F11.G4.P1TmajAtEMeets
import ConLecheX86.F2.Prove.F11.G4.P1TmajAtEMeetsText
import ConLecheX86.F2.Prove.F11.DabsKnot152MText

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Compose.Closed.FieldsAgreeS

abbrev TmajAtMeetsEF2 [XHost] : Prop :=
  ∀ (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
    XInfixAt ConLecheX86.Text.F2.fn.ib_class_gen_pieces k → ∀ (nm : Nat),
    (ConLecheX86.F2.Prove.F11.G4.mkNAnonK T nm).Meets 0 (Kraken.Labels.label! "st_mk_nanon") →
    (ConLecheX86.F2.Prove.F11.G4.mkLListK T nm).Meets 0 (Kraken.Labels.label! "st_mk_llist") →
    ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc") →
    (ConLecheX86.F2.Prove.F11.G4.P1.tmajAtEC T nm).Meets 0 (Kraken.Labels.label! "ib_tmaj_at")

theorem fieldsAgree_of_tmajE (h_tmajE : ∀ [XHost], TmajAtMeetsEF2) :
    ConLecheX86.F2.Compose.Closed.GenRecM.fieldsAgree_S := by
  intro _ ro _ M L2 L T hV nd nn ndt nd1 nd2 hn ht hn1 hn2 nde ndc ndp ndn ndt' ndr dg hk5 hndr hdm hndn
    nl nf np hnl hnf hnp hnl96 nh nr nc hnh hnr hnc hna hnr80 hnc32 hinf hdq hpd
  haveI : ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK := ConLecheX86.F2.Compose.Supply.ZeroWords.zeroOK_of ro
  haveI : ConLecheX86.F2.Prove.Store.MkApp.FarOK := ConLecheX86.F2.Prove.Store.MkApp.farOK_of ro
  exact ConLecheX86.F2.Compose.Closed.FAEM.fields_agree_c3_ecM (ro := ro) M L T hV nd nn ndt nd1 nd2
    hn ht hn1 hn2 hk5 hndr hdm hndn nl nf np hnl hnf hnp hnl96 nh nr nc hnh hnr hnc hna hnr80 hnc32 hinf hdq hpd
    (ib_tmaj_at_meetsE := by
      intro T' k' hk' nm' h1 h2 h3
      exact h_tmajE T' hk' nm' h1 h2 h3)
    (nanonK_c3M := fun M' L' T' hV' nm' =>
      ConLecheX86.F2.Compose.Closed.TmajAtC3M.nanonK_c3M (ro := ro) M' L' T' hV' nm')
    (llistK_c3M := fun M' L' T' hV' nm' =>
      ConLecheX86.F2.Compose.Closed.TmajAtC3MDis.llistK_c3M (ro := ro) M' L' T' hV' nm')
    (ib_alloc_closed := by
      intro k' hk'
      exact ConLecheX86.F2.Compose.Closed.ib_alloc_closed hk')
    (rfvV := ConLecheX86.F2.Compose.Bridge.RfvK.rfvV)
    (has_loose_bvar_in_closed := by
      intro code' ro' _ P
      exact ConLecheX86.F2.Compose.Closed.has_loose_bvar_in_closed (code := code') (ro := ro') P)
    (hlbInK_of_hlbInKV := by
      intro T' nd' d' l' h
      exact ConLecheX86.F2.Compose.Bridge.Reindex.hlbInK_of_hlbInKV h)
    (lbvViewWholeM := fun T' M' L' h => ConLecheX86.F2.Compose.Closed.lbvViewWholeM T' M' L' h)
    (walk_wrap_closed := by
      intro k' hk'
      exact ConLecheX86.F2.Compose.Closed.walk_wrap_closed hk')
    (replaceCanonK_of_rfvTopCM := by
      intro M' L' T' hV' dm' nd' hnd' hdm' hw hD h
      exact ConLecheX86.F2.Compose.Bridge.RfvTwo.replaceCanonK_of_door M' L' T' hV' hnd' hdm' hw hD h)
    (rfv_top_at_rfvV_closed := by
      intro code' ro' _ _ _ q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 dg' hdm'
      exact @ConLecheX86.F2.Compose.Closed.rfv_top_at_rfvV_closed _ code' ro' _ _ _
        (@ConLecheX86.F2.Compose.Closed.ib_target_params_defeqMDis.rfvCallees_knot_holds _ _)
        ConLecheX86.F2.Compose.Closed.ib_target_params_defeqMDis.rfvV_keep_holds
        (@ConLecheX86.F2.Compose.Closed.ib_target_params_defeqMDis.ib_replace_fvars_closed_holds _ _)
        q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 dg' hdm')
    (targetAbsK_of_codeM := by
      intro M' L' T' hV' k' hk' kap kla kpi kbv kle kpr kwr hap hla hpi hbv hle hpr hwr
      exact ConLecheX86.F2.Prove.F11.TargetAbs.Knot152M.targetAbsK_of_codeM M' L' T' hV' hk' hap hla hpi hbv hle
        hpr hwr)
    (bvarBound65536_wholeM := fun M' L' =>
      ConLecheX86.F2.Compose.Bridge.WscopedKnotM.bvarBound65536_wholeM M' L')
    (bvarB_sat_ok := fun T' => ConLecheX86.F2.Compose.Bridge.SatWalk.bvarB_sat_ok T')
    (k53_closed_ecM := by
      intro code' ro' _ _ _ p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24
        p25 p26 p27 p28 p29 p30 M' L' T' hV' k' hk' nd' nde' ndc' ndp' ndn' ndt'' ndr' dg' hnd' hndr' hdm' hndn'
        nl' nf' np' hnl' hnf' hnp' hnl96' htpd'
      exact ConLecheX86.F2.Compose.Closed.FAEMKDis.k53_closed_ecM (code := code') (ro := ro')
        p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28
        p29 p30 M' L' T' hV' hk' hnd' hndr' hdm' hndn' nl' nf' np' hnl' hnf' hnp' hnl96' htpd')

theorem fieldsAgree_closed : ConLecheX86.F2.Compose.Closed.GenRecM.fieldsAgree_S := by
  apply fieldsAgree_of_tmajE
  intro _ T k hk nm hna hll hal0
  exact ConLecheX86.F2.Prove.F11.G4.P1.ib_tmaj_at_meetsE T hk nm hna hll hal0

end ConLecheX86.F2.Compose.Closed.FieldsAgreeS
