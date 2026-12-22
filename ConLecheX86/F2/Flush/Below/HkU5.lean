import ConLecheX86.F2.Copies.BelowKeepH2

set_option autoImplicit false

open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.DKA ConLecheX86.Prove.F11.BelowKeep.Knot

namespace ConLecheX86.F2.Compose.BelowTop.DeclStep

theorem hk_U5 (L2 : Lim2) : ∀ fe : EnvV, KnotKeepsX (knotHF2 L2 fe (m3BodiesU5F2 L2 fe) knotFuel false) :=
  fun fe => ConLecheX86.F2.Prove.F11.KeepU5.knotKeepsX_m3U5F2 L2 fe knotFuel false

end ConLecheX86.F2.Compose.BelowTop.DeclStep
