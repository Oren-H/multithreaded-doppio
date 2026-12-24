import ConLecheX86.F2.Prove.F11.Nest.Cont
import ConLecheX86.F2.Prove.F11.G4T.MajorOfModel
import ConLecheX86.F2.Prove.F11.Nest.ContText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F11.Nest.Cont
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.Cont

open ConLecheX86.F2.Prove.F11.Nest.PosFileCode
open_if_ns ConLecheX86.F2.Prove.F11.Nest

theorem pinQuotHitF2_holds (T : ConLecheX86.F2.Prove.F11.TierI) : PinQuotHitF2 T :=
  fun _ _ hwf hq => ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf.pinQuot_hit T (ConLecheX86.Model.Store.WF2.toWF hwf) hq

variable (T : TierI) [XHost]

end ConLecheX86.F2.Prove.F11.Nest.Cont
