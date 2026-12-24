import ConLecheX86.Prove.F11.G4.P5Lend
import ConLecheX86Text.Checker2
import ConLecheX86.Prove.F11.G4.Part144.RecTysOkFv
import ConLecheX86.Prove.F11.Tbl.CtModelAux
import ConLecheX86.Prove.F11.G4.LsDecNs
import ConLecheX86.Prove.F11.StreamClosed
import ConLecheX86.Prove.F11.G2.ConsAfterDesc
import ConLecheX86Text.F11G0_1
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P5Spec
import ConLecheX86.F2.Prove.F11.G4.P6Spec
import ConLecheX86.F2.Prove.F11.G4.P6Loop
import ConLecheX86.F2.Prove.F11.G4.P6Find
import ConLecheX86.F2.Prove.F11.G4.P6Ty
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P6Model
import ConLecheX86.F2.Prove.F11.G4.P6Read
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorNfs
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenLemmas
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.G4.P7Spec
import ConLecheX86.F2.Prove.F11.G4.P7Stated
import ConLecheX86.F2.Compose.Bridge.Alloc
import ConLecheX86.F2.Prove.F11.G4.P6FinalText

open Kraken.X64

namespace ConLecheX86.F2.Compose.F11Edges.Part277

open X86WP (XHost XInfixAt)

theorem edge_ib_gen_rec_check__ib_class_rec_tys_ok [XHost]
    (rec_tys_ok_meets : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_class_rec_tys_ok k →
      ∀ (mode : ConLeche.CheckMode) (nd nc : Nat), nc + 80 ≤ nd →
      (ConLecheX86.F2.Prove.F11.G4.P5.grtC T nc).Meets 0 (Kraken.Labels.label! "ib_class_gen_rec_ty") →
      (ConLecheX86.F2.Prove.F11.G4.envFindK T nc).Meets 0 (Kraken.Labels.label! "env_find") →
      (ConLecheX86.F2.Prove.F11.G4.litShapeK T nc).Meets 0 (Kraken.Labels.label! "lit_shape_ok") →
      (ConLecheX86.F2.Prove.F11.G4.nameNodupIC T nc).Meets 0 (Kraken.Labels.label! "ib_name_nodup") →
      (ConLecheX86.F2.Prove.F11.hasLooseBVarInK T nc).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in") →
      (ConLecheX86.F2.Prove.F11.allLPK T nc).Meets 0 (Kraken.Labels.label! "all_lparams_defined") →
      (ConLecheX86.F2.Prove.F11.constsResolveK T nc).Meets 0 (Kraken.Labels.label! "consts_resolve") →
      (ConLecheX86.F2.Prove.F11.G4.P7.mentionsAnyHIC T nc).Meets 0 (Kraken.Labels.label! "ib_mentions_any") →
      (ConLecheX86.F2.Prove.F7.inferC T.V T.K ConLecheX86.Prove.F7.fuelTop).Meets 0 (Kraken.Labels.label! "infer") →
      (ConLecheX86.F2.Prove.F11.ensureSortKC T nc).Meets 0 (Kraken.Labels.label! "ensure_sort") →
      (ConLecheX86.F2.Prove.F7.defeqC T.V T.K ConLecheX86.Prove.F7.fuelTop).Meets 0 (Kraken.Labels.label! "defeq") →
      ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc") →
      (ConLecheX86.F2.Prove.F11.G4.P5.rtoC T mode nd).Meets 0 (Kraken.Labels.label! "ib_class_rec_tys_ok"))
    (T : ConLecheX86.F2.Prove.F11.TierI) (nd nc : Nat) (hnc : nc + 80 ≤ nd)
    {k_rt : Nat}
    (p_class_rec_tys_ok : XInfixAt ConLecheX86.Text.F2.fn.ib_class_rec_tys_ok k_rt)
    (hgrt : (ConLecheX86.F2.Prove.F11.G4.P5.grtC T nc).Meets 0 (Kraken.Labels.label! "ib_class_gen_rec_ty"))
    (hef : (ConLecheX86.F2.Prove.F11.G4.envFindK T nc).Meets 0 (Kraken.Labels.label! "env_find"))
    (hls : (ConLecheX86.F2.Prove.F11.G4.litShapeK T nc).Meets 0 (Kraken.Labels.label! "lit_shape_ok"))
    (hnn : (ConLecheX86.F2.Prove.F11.G4.nameNodupIC T nc).Meets 0 (Kraken.Labels.label! "ib_name_nodup"))
    (hlb : (ConLecheX86.F2.Prove.F11.hasLooseBVarInK T nc).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (hlp : (ConLecheX86.F2.Prove.F11.allLPK T nc).Meets 0 (Kraken.Labels.label! "all_lparams_defined"))
    (hcr : (ConLecheX86.F2.Prove.F11.constsResolveK T nc).Meets 0 (Kraken.Labels.label! "consts_resolve"))
    (hMH : (ConLecheX86.F2.Prove.F11.G4.P7.mentionsAnyHIC T nc).Meets 0 (Kraken.Labels.label! "ib_mentions_any"))
    (hin : (ConLecheX86.F2.Prove.F7.inferC T.V T.K ConLecheX86.Prove.F7.fuelTop).Meets 0
      (Kraken.Labels.label! "infer"))
    (hes : (ConLecheX86.F2.Prove.F11.ensureSortKC T nc).Meets 0 (Kraken.Labels.label! "ensure_sort"))
    (hdq : (ConLecheX86.F2.Prove.F7.defeqC T.V T.K ConLecheX86.Prove.F7.fuelTop).Meets 0
      (Kraken.Labels.label! "defeq"))
    (hal : ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")) :
    ∀ mode, (ConLecheX86.F2.Prove.F11.G4.P5.rtoC T mode nd).Meets 0 (Kraken.Labels.label! "ib_class_rec_tys_ok") :=
  fun mode =>
    rec_tys_ok_meets T p_class_rec_tys_ok mode nd nc hnc hgrt hef hls hnn hlb hlp hcr hMH hin hes hdq hal

end ConLecheX86.F2.Compose.F11Edges.Part277
