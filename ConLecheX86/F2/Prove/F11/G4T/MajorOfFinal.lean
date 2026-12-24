import ConLecheX86.F2.Prove.F11.G4T.MajorOf
import ConLecheX86.F2.Prove.F11.G4T.MSpec
import ConLecheX86.F2.Prove.F11.G4T.MajorOfModel
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4T.MajorOfOutsideCuts
import ConLecheX86.Prove.F5.Spine
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F11.G4T.MajorOfMemok
import ConLecheX86.F2.Prove.F11.G4T.MajorOfOutside
import ConLecheX86.F2.Prove.F11.G4T.MajorOfOutsideNA
import ConLecheX86.F2.Prove.F11.G4T.MajorOfOutsideClosed
import ConLecheX86.F2.Prove.F11.G4T.MajorOfOutsideAny
import ConLecheX86.F2.Prove.F11.G4T.MajorOfOutsideOk
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorOf
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.TierLendE
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.G4T.MajorOfText

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.IbTargetMajorOf

open_if_ns ConLecheX86.F2.Prove.F11

variable [XHost]

/-- **`ib_target_major_of` meets its contract**, relative to its callees'
contracts. -/
theorem major_of_meets_final (T : TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_target_major_of k)
    (nd nN nH nL nF nI nP nR nO : Nat)
    (hn0 : 128 ≤ nd) (hnN : 112 + nN ≤ nd) (hnH : 112 + nH ≤ nd) (hnL : 112 + nL ≤ nd) (hnR : 112 + nR ≤ nd) (hnO : 112 + nO ≤ nd)
    (hnF : 112 + (64 + max nF (max nI (nP + 48))) ≤ nd)
    (hq : QuotSlot T.V)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hnc : (ConLecheX86.F2.Prove.F11.Nest.nestContainerC T L nN).Meets 0 (Kraken.Labels.label! "ib_nest_container"))
    (hhl : (hlbInK T nH).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (hfr : (fvarRangeK T nR).Meets 0 (Kraken.Labels.label! "ib_fvar_range"))
    (hno : (nestOccRK T nO).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (hoi : ∀ mode, (ConLecheX86.F2.Prove.F11.G4T.FSpec.outsideInstC T mode nF nI nP).Meets 0 (Kraken.Labels.label! "ib_target_outside_inst"))
    (hle : (lvlEquivK T nL).Meets 0 (Kraken.Labels.label! "lvl_equiv")) :
    (majorOfC T L nd).Meets 0 (Kraken.Labels.label! "ib_target_major_of") :=
  major_of_meets_regions T L hk nd (by omega) hal hsl hsf
    (Out.major_of_outside T L (F2.Prove.F11.G4T.Code.IbTargetMajorOf.code_eq_text ▸ hk) nd nN hnN hq hnc
      (Out.seg_closed T L (F2.Prove.F11.G4T.Code.IbTargetMajorOf.code_eq_text ▸ hk) nd nH nR hnH hnR hhl hfr hal)
      (Out.seg_names T L (F2.Prove.F11.G4T.Code.IbTargetMajorOf.code_eq_text ▸ hk) nd (by omega))
      (Out.seg_any T L (F2.Prove.F11.G4T.Code.IbTargetMajorOf.code_eq_text ▸ hk) nd nO nF nI nP nL hnO hnF hnL
        hno hoi hle
        (Out.seg_outok T L (F2.Prove.F11.G4T.Code.IbTargetMajorOf.code_eq_text ▸ hk) nd (by omega))))
    (memok_region T L (F2.Prove.F11.G4T.Code.IbTargetMajorOf.code_eq_text ▸ hk) nd (by omega))

end ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf
