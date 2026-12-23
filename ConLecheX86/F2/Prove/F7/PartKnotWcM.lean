import ConLecheX86.F2.Prove.F7.KnotWc
import ConLecheX86.F2.Prove.View.WholeM

open Kraken.X64

open X86WP (XHost)

namespace ConLecheX86.F2.Prove.F7.KnotWcM

variable [XHost]

/-- **The knot view over the map `M`**: the whole view at the laws `L`, per map. -/
abbrev WcM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    ConLecheX86.F2.Prove.F7.KView :=
  ConLecheX86.F2.Prove.View.WholeM.wholeKView M L

end ConLecheX86.F2.Prove.F7.KnotWcM
