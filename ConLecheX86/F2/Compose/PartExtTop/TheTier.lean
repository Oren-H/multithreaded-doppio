import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Prove.F11.ExtKeep.Tier
import ConLecheX86.F2.Prove.Head.KnotKeepsKm
import ConLecheX86.F2.Compose.TierF11
import ConLecheX86.Hand.F2.Compose.TierF11R

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Model
open ConLecheX86.Prove.F11.ExtKeep ConLecheX86.Prove.F11.ExtKeep.Knot
open ConLecheX86.F2.Prove.F11.ExtKeep.TierLaw

namespace ConLecheX86.F2.Compose.PartExtTop.TheTier

variable [XHost]

/-- **The tier law at `ExtTop`, at the composition's tier, with no hypothesis.** -/
theorem keepsExtTop_theTier {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    KeepsExtTop (ConLecheX86.F2.Compose.Tier.theTierR L) :=
  keepsExtTop_of_knotH L2 (B := knotBodiesF2 L2) (fun _ _ _ => rfl)
    (ConLecheX86.F2.Prove.Head.bodiesKeepX_Km L2)
    (fun fe cv a b c σ v σ' h =>
      ccvAt_extTop_knotCore L2 (ConLecheX86.F2.Compose.Tier.theColdM3 L2)
        (fun fe => ConLecheX86.F2.Prove.Head.knotKeepsX_Km L2 fe knotFuel false)
        fe cv a b c σ v σ' h)

end ConLecheX86.F2.Compose.PartExtTop.TheTier
