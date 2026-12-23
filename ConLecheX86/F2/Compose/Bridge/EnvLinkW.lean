import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Compose.TierF11
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.M4a.IfaceWholeFacts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.M5.RenumReader
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.TopModelM3
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.Hand.F2.Compose.TierF11R

open Kraken.X64

namespace ConLecheX86.F2.Compose.Bridge.EnvLinkW
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

open ConLecheX86.F2.Prove.F7 (KView EnvOKW)
open ConLecheX86.F2.Prove.F11.Leaf (EnvLink)
open ConLecheX86.F2.Prove.View (WholeLaws wholeKView)

variable [X86WP.XHost]

/-- **`EnvLink` at `KView.withEnv W`**, for every knot view `W`. -/
def envLinkWithEnv (W : KView) : EnvLink (ConLecheX86.F2.Prove.F7.KView.withEnv W) where
  img := id
  cells := fun _ _ _ => rfl
  ok := fun _ _ _ _ h => ConLecheX86.F2.Prove.F7.EnvOKW.rep h
  acc := fun _ _ _ h => h

end ConLecheX86.F2.Compose.Bridge.EnvLinkW
