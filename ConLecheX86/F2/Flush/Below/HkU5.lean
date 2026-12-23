import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Copies.BelowKeepH2
import ConLecheX86.F2.Prove.Head.KnotKeepsKm
import ConLecheX86.Prove.F11.BelowKeep.One

open Kraken.X64

set_option autoImplicit false

open ConLeche ConLecheX86.Model
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.Knot

namespace ConLecheX86.F2.Compose.BelowTop.DeclStep

theorem hk_U5 (L2 : Lim2) : ∀ fe : EnvV, KnotKeepsX (knotHF2 L2 fe (knotBodiesF2 L2 fe) knotFuel false) :=
  fun fe => knotKeepsX_iff.2 (ConLecheX86.F2.Prove.Head.knotKeepsX_Km L2 fe knotFuel false)

end ConLecheX86.F2.Compose.BelowTop.DeclStep
