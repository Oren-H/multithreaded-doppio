import ConLecheX86.Prove.F11.BelowKeep.Tier
import ConLecheX86.Prove.F11.BelowKeep.Bodies
import ConLecheX86.Compose.TierF11

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Model
open ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.Knot
open ConLecheX86.Prove.F11.BelowKeep.TierLaw

namespace ConLecheX86.Compose.BelowTop.TheTier

variable [XHost]

/-- **The tier law at `ExtTop`, at the composition's tier, with no hypothesis.** -/
theorem keepsExtTop_theTier (L : ConLecheX86.Prove.View.WholeLaws) :
    KeepsExtTop (ConLecheX86.Compose.Tier.theTier L) :=
  keepsExtTop_of_knotH (B := m3Bodies) (fun _ _ _ => rfl) ConLecheX86.Prove.F11.BelowKeep.Bodies.bodiesKeepX_m3Bodies
    (fun fe cv a b c σ v σ' h =>
      ccvAt_extTop_knotCore ConLecheX86.Compose.Tier.theColdM3
        (fun fe => ConLecheX86.Prove.F11.BelowKeep.Bodies.knotKeepsX_m3 fe knotFuel false) fe cv a b c σ v σ' h)

end ConLecheX86.Compose.BelowTop.TheTier
