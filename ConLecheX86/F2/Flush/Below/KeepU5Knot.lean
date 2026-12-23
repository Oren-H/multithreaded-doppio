import ConLecheX86.F2.Flush.Below.KeepU5
import ConLecheX86.F2.Flush.Below.KeepU5Defeq

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.Knot

namespace ConLecheX86.F2.Prove.F11.KeepU5

/-- **The knot of U5's bodies keeps the store**, at every level and in both towers. -/
theorem knotKeepsX_m3U5 (fe : EnvV) (f : Nat) (e : Bool) : KnotKeepsX (knotH fe (m3BodiesU5 fe) f e) :=
  knotKeepsX_m3U5_of fe (kExtKeep_defeqU5 fe) f e

end ConLecheX86.F2.Prove.F11.KeepU5
