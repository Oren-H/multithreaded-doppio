import ConLecheX86.F2.Prove.F11.G4T.MajorOf
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorOfText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.IbTargetMajorOf
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorOf (code code_eq_text)
variable [XHost] (T : TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)

theorem major_of_meets_regions {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_target_major_of k)
    (nd : Nat) (hnd : 112 ≤ nd)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hout : OutsideRegion T L nd) (hmk : MemokRegion T L nd) :
    (majorOfC T L nd).Meets 0 (Kraken.Labels.label! "ib_target_major_of") :=
  major_of_meets_code T L (code_eq_text ▸ hk) nd hnd hal hsl hsf hout hmk

end ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf
