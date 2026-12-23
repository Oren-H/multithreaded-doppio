import ConLecheX86.Compose.HostOf
import ConLecheX86.Prove.F11.View
import ConLecheX86.Prove.F7.Knot
import ConLecheX86.Prove.F11.DpinsSpec
import ConLecheX86.Prove.F11.StreamRecs
import ConLecheX86.Prove.F11.G4.P3Spec
import ConLecheX86.Prove.F11.G4.P3SpecSF
import ConLecheX86.Prove.F11.G4.P5Spec
import ConLecheX86.Prove.F11.G4.P6Spec
import ConLecheX86.Prove.F11.G4.P7Spec
import ConLecheX86.Prove.F11.G4T.ASpec
import ConLecheX86.Prove.F11.G4T.FSpec
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DgenOvlLaw
import ConLecheX86.F2.Prove.F11.DgenPopLaw
import ConLecheX86.F2.Prove.F11.DpinsECCuts
import ConLecheX86.F2.Prove.F11.StreamRecsEC
import ConLecheX86.F2.Prove.F11.LargeElim
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P3NfsE
import ConLecheX86.F2.Prove.F11.G4.P3SpecSF
import ConLecheX86.F2.Prove.F11.G4.P5Spec
import ConLecheX86.F2.Prove.F11.G4.P6Spec
import ConLecheX86.F2.Prove.F11.G4.P7Spec
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F7.Knot

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed

theorem ib_gen_rec_check_closed [XHost] {code ro : Program} [ConLecheX86.Compose.HostOf code ro]
    (hMeets : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_gen_rec_check k →
      ConLecheX86.F2.Prove.F11.Dgen.Ovl.OvlCellT T →
      ∀ (nd : Nat) (nPi nSr nNf nCc nB nF nI nLp nLz nPb nRt nFe nRu : Nat),
      ((ConLecheX86.Prove.F11.Pins.pinsSig nPi).need ≤ nd ∧
        (ConLecheX86.Prove.F11.StreamRecs.srSig nSr).need ≤ nd ∧ 32 ≤ nd ∧
        (ConLecheX86.Prove.F11.G4.P3.ClassesNfs.sig nNf).need ≤ nd ∧
        (ConLecheX86.Prove.F11.G4T.ClassesCtors.ccSig nCc).need ≤ nd ∧
        (ConLecheX86.Prove.F11.G4T.FSpec.fySig nB nF nI).need ≤ nd ∧ nLp ≤ nd ∧ nLz ≤ nd ∧
        (ConLecheX86.Prove.F11.G4.P6.pbSig nPb).need ≤ nd ∧
        (ConLecheX86.Prove.F11.G4.P5.rtoSig nRt).need ≤ nd ∧
        (ConLecheX86.Prove.F11.G4.P3.ClassFeR.sig nFe).need ≤ nd ∧
        (ConLecheX86.Prove.F11.G4.P7.rulesOkSig nRu).need ≤ nd) →
      (ConLecheX86.F2.Prove.F11.Pins.EC.pinsEC T nPi).Meets 0 (Kraken.Labels.label! "ib_target_pins") →
      (∀ mode, (ConLecheX86.F2.Prove.F11.StreamRecs.EC.srEC T mode nSr).Meets 0
        (Kraken.Labels.label! "ib_class_stream_recs")) →
      (@ConLecheX86.F2.Prove.F11.LargeElim.leC _ T.I _).Meets 0 (Kraken.Labels.label! "ib_large_elim_allowed") →
      ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc") →
      (ConLecheX86.F2.Prove.F11.G4.P3.ClassesNfsE.nfsEC T nNf).Meets 0 (Kraken.Labels.label! "ib_classes_nfs") →
      ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V),
      (ConLecheX86.F2.Prove.F11.G4T.ClassesCtors.classesCtorsC T L nCc).Meets 0
        (Kraken.Labels.label! "ib_classes_ctors") →
      (∀ mode, (ConLecheX86.F2.Prove.F11.G4T.FSpec.formerTyC T mode nB nF nI).Meets 0
        (Kraken.Labels.label! "ib_class_former_ty")) →
      (ConLecheX86.F2.Prove.F11.Leaf.mkLParamK T nLp).Meets 0 (Kraken.Labels.label! "st_mk_lparam") →
      (ConLecheX86.F2.Prove.F11.Leaf.mkLZeroK T nLz).Meets 0 (Kraken.Labels.label! "st_mk_lzero") →
      (ConLecheX86.F2.Prove.F11.G4.P6.pbC T nPb).Meets 0 (Kraken.Labels.label! "ib_class_prefix_binders") →
      (∀ mode, (ConLecheX86.F2.Prove.F11.G4.P5.rtoC T mode nRt).Meets 0
        (Kraken.Labels.label! "ib_class_rec_tys_ok")) →
      (ConLecheX86.F2.Prove.F11.G4.P3.ClassFeR.feRC T nFe).Meets 0 (Kraken.Labels.label! "ib_class_fe_r") →
      (∀ mode, (ConLecheX86.F2.Prove.F11.G4.P7.rulesOkC T mode nRu).Meets 0
        (Kraken.Labels.label! "ib_class_rules_ok")) →
      ∀ (nPop : Nat), nPop ≤ nd →
      (ConLecheX86.F2.Prove.F11.G2.ovlPopToICN T nPop).Meets 0 (Kraken.Labels.label! "ovl_pop_to") →
      ConLecheX86.F2.Prove.F11.PopLookup T →
      (ConLecheX86.F2.Prove.F11.Dgen.genRecC T L nd).Meets 0 (Kraken.Labels.label! "ib_gen_rec_check"))
    (hEdgePb : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) (nd : Nat) {k_pb : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_class_prefix_binders k_pb →
      ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc") →
      (ConLecheX86.F2.Prove.F11.G4.P2.motiveTyIC T nd).Meets 0 (Kraken.Labels.label! "ib_gen_motive_ty") →
      (ConLecheX86.F2.Prove.F11.G4.P6.mtC T (nd + 64)).Meets 0 (Kraken.Labels.label! "ib_class_minor_ty") →
      (ConLecheX86.F2.Prove.F11.G4.P6.pbC T (nd + 208)).Meets 0 (Kraken.Labels.label! "ib_class_prefix_binders"))
    (hEdgeRt : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) (nd nc : Nat), nc + 80 ≤ nd → ∀ {k_rt : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_class_rec_tys_ok k_rt →
      (ConLecheX86.F2.Prove.F11.G4.P5.grtC T nc).Meets 0 (Kraken.Labels.label! "ib_class_gen_rec_ty") →
      (ConLecheX86.F2.Prove.F11.G4.envFindK T nc).Meets 0 (Kraken.Labels.label! "env_find") →
      (ConLecheX86.F2.Prove.F11.G4.litShapeK T nc).Meets 0 (Kraken.Labels.label! "lit_shape_ok") →
      (ConLecheX86.F2.Prove.F11.G4.nameNodupIC T nc).Meets 0 (Kraken.Labels.label! "ib_name_nodup") →
      (ConLecheX86.F2.Prove.F11.hasLooseBVarInK T nc).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in") →
      (ConLecheX86.F2.Prove.F11.allLPK T nc).Meets 0 (Kraken.Labels.label! "all_lparams_defined") →
      (ConLecheX86.F2.Prove.F11.constsResolveK T nc).Meets 0 (Kraken.Labels.label! "consts_resolve") →
      (ConLecheX86.F2.Prove.F11.G4.P7.mentionsAnyHIC T nc).Meets 0 (Kraken.Labels.label! "ib_mentions_any") →
      (ConLecheX86.F2.Prove.F7.inferC T.V T.K ConLecheX86.Prove.F7.fuelTop).Meets 0
        (Kraken.Labels.label! "infer") →
      (ConLecheX86.F2.Prove.F11.ensureSortKC T nc).Meets 0 (Kraken.Labels.label! "ensure_sort") →
      (ConLecheX86.F2.Prove.F7.defeqC T.V T.K ConLecheX86.Prove.F7.fuelTop).Meets 0
        (Kraken.Labels.label! "defeq") →
      ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc") →
      ∀ mode, (ConLecheX86.F2.Prove.F11.G4.P5.rtoC T mode nd).Meets 0 (Kraken.Labels.label! "ib_class_rec_tys_ok"))
    (hEdgeRu : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) (nd : Nat) {k_ru : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_class_rules_ok k_ru →
      ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc") →
      (∀ mode, (ConLecheX86.F2.Prove.F11.G4.P7.rulesOfC T mode nd).Meets 0
        (Kraken.Labels.label! "ib_class_rules_of")) →
      ∀ mode, (ConLecheX86.F2.Prove.F11.G4.P7.rulesOkC T mode nd).Meets 0 (Kraken.Labels.label! "ib_class_rules_ok"))
    (P_ib_class_prefix_binders : ConLecheX86.Text.F2.fn.ib_class_prefix_binders <:+: code)
    (P_ib_class_rec_tys_ok : ConLecheX86.Text.F2.fn.ib_class_rec_tys_ok <:+: code)
    (P_ib_class_rules_ok : ConLecheX86.Text.F2.fn.ib_class_rules_ok <:+: code)
    (T : ConLecheX86.F2.Prove.F11.TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_gen_rec_check k) (hT : ConLecheX86.F2.Prove.F11.Dgen.Ovl.OvlCellT T)
    (nd nPi nSr nNf nCc nB nF nI nLp nLz nFe : Nat)
    (ndPb ndRt ndRu ncRt : Nat) (hnc : ncRt + 80 ≤ ndRt)
    (hn : (ConLecheX86.Prove.F11.Pins.pinsSig nPi).need ≤ nd ∧
      (ConLecheX86.Prove.F11.StreamRecs.srSig nSr).need ≤ nd ∧ 32 ≤ nd ∧
      (ConLecheX86.Prove.F11.G4.P3.ClassesNfs.sig nNf).need ≤ nd ∧
      (ConLecheX86.Prove.F11.G4T.ClassesCtors.ccSig nCc).need ≤ nd ∧
      (ConLecheX86.Prove.F11.G4T.FSpec.fySig nB nF nI).need ≤ nd ∧ nLp ≤ nd ∧ nLz ≤ nd ∧
      (ConLecheX86.Prove.F11.G4.P6.pbSig (ndPb + 208)).need ≤ nd ∧
      (ConLecheX86.Prove.F11.G4.P5.rtoSig ndRt).need ≤ nd ∧
      (ConLecheX86.Prove.F11.G4.P3.ClassFeR.sig nFe).need ≤ nd ∧
      (ConLecheX86.Prove.F11.G4.P7.rulesOkSig ndRu).need ≤ nd)
    (hpins : (ConLecheX86.F2.Prove.F11.Pins.EC.pinsEC T nPi).Meets 0 (Kraken.Labels.label! "ib_target_pins"))
    (hsr : ∀ mode, (ConLecheX86.F2.Prove.F11.StreamRecs.EC.srEC T mode nSr).Meets 0
      (Kraken.Labels.label! "ib_class_stream_recs"))
    (hle : (@ConLecheX86.F2.Prove.F11.LargeElim.leC _ T.I _).Meets 0
      (Kraken.Labels.label! "ib_large_elim_allowed"))
    (hal : ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hnfs : (ConLecheX86.F2.Prove.F11.G4.P3.ClassesNfsE.nfsEC T nNf).Meets 0
      (Kraken.Labels.label! "ib_classes_nfs"))
    (hct : (ConLecheX86.F2.Prove.F11.G4T.ClassesCtors.classesCtorsC T L nCc).Meets 0
      (Kraken.Labels.label! "ib_classes_ctors"))
    (hft : ∀ mode, (ConLecheX86.F2.Prove.F11.G4T.FSpec.formerTyC T mode nB nF nI).Meets 0
      (Kraken.Labels.label! "ib_class_former_ty"))
    (hlp : (ConLecheX86.F2.Prove.F11.Leaf.mkLParamK T nLp).Meets 0 (Kraken.Labels.label! "st_mk_lparam"))
    (hlz : (ConLecheX86.F2.Prove.F11.Leaf.mkLZeroK T nLz).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (hfe : (ConLecheX86.F2.Prove.F11.G4.P3.ClassFeR.feRC T nFe).Meets 0 (Kraken.Labels.label! "ib_class_fe_r"))
    (hmot : (ConLecheX86.F2.Prove.F11.G4.P2.motiveTyIC T ndPb).Meets 0 (Kraken.Labels.label! "ib_gen_motive_ty"))
    (hmt : (ConLecheX86.F2.Prove.F11.G4.P6.mtC T (ndPb + 64)).Meets 0 (Kraken.Labels.label! "ib_class_minor_ty"))
    (hgrt : (ConLecheX86.F2.Prove.F11.G4.P5.grtC T ncRt).Meets 0 (Kraken.Labels.label! "ib_class_gen_rec_ty"))
    (hef : (ConLecheX86.F2.Prove.F11.G4.envFindK T ncRt).Meets 0 (Kraken.Labels.label! "env_find"))
    (hls : (ConLecheX86.F2.Prove.F11.G4.litShapeK T ncRt).Meets 0 (Kraken.Labels.label! "lit_shape_ok"))
    (hnn : (ConLecheX86.F2.Prove.F11.G4.nameNodupIC T ncRt).Meets 0 (Kraken.Labels.label! "ib_name_nodup"))
    (hlb : (ConLecheX86.F2.Prove.F11.hasLooseBVarInK T ncRt).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (hlpd : (ConLecheX86.F2.Prove.F11.allLPK T ncRt).Meets 0 (Kraken.Labels.label! "all_lparams_defined"))
    (hcr : (ConLecheX86.F2.Prove.F11.constsResolveK T ncRt).Meets 0 (Kraken.Labels.label! "consts_resolve"))
    (hMH : (ConLecheX86.F2.Prove.F11.G4.P7.mentionsAnyHIC T ncRt).Meets 0 (Kraken.Labels.label! "ib_mentions_any"))
    (hin : (ConLecheX86.F2.Prove.F7.inferC T.V T.K ConLecheX86.Prove.F7.fuelTop).Meets 0
      (Kraken.Labels.label! "infer"))
    (hes : (ConLecheX86.F2.Prove.F11.ensureSortKC T ncRt).Meets 0 (Kraken.Labels.label! "ensure_sort"))
    (hdq : (ConLecheX86.F2.Prove.F7.defeqC T.V T.K ConLecheX86.Prove.F7.fuelTop).Meets 0
      (Kraken.Labels.label! "defeq"))
    (hO : ∀ mode, (ConLecheX86.F2.Prove.F11.G4.P7.rulesOfC T mode ndRu).Meets 0
      (Kraken.Labels.label! "ib_class_rules_of"))
    (nPop : Nat) (hnPop : nPop ≤ nd)
    (hpopICN : (ConLecheX86.F2.Prove.F11.G2.ovlPopToICN T nPop).Meets 0 (Kraken.Labels.label! "ovl_pop_to"))
    (hPL : ConLecheX86.F2.Prove.F11.PopLookup T) :
    (ConLecheX86.F2.Prove.F11.Dgen.genRecC T L nd).Meets 0 (Kraken.Labels.label! "ib_gen_rec_check") := by
  obtain ⟨_, p_pb⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_ib_class_prefix_binders
  obtain ⟨_, p_rt⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_ib_class_rec_tys_ok
  obtain ⟨_, p_ru⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_ib_class_rules_ok
  exact hMeets T hk hT nd nPi nSr nNf nCc nB nF nI nLp nLz (ndPb + 208) ndRt nFe ndRu hn hpins hsr hle hal hnfs
    L hct hft hlp hlz
    (hEdgePb T ndPb p_pb hal hmot hmt)
    (hEdgeRt T ndRt ncRt hnc p_rt hgrt hef hls hnn hlb hlpd hcr hMH hin hes hdq hal)
    hfe (hEdgeRu T ndRu p_ru hal hO)
    nPop hnPop hpopICN hPL

end ConLecheX86.F2.Compose.Closed
