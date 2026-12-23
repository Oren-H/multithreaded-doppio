import ConLecheX86.Prove.View.Laws.Basic
import ConLecheX86.Prove.View.Laws.Geom
import ConLecheX86.Prove.View.Laws.KeptStep

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Kept

namespace ConLecheX86.Prove.View

variable [XHost]

/-- **The laws of the knot's view at the whole-state data.** `Wc := wholeKView wholeLaws` is the knot's
concrete view. -/
theorem wholeLaws : WholeLaws where
  payload := law_payload
  env_step := law_env_step
  h_step := law_h_step
  kept_step := law_kept_step
  tGeom_acc := law_tGeom_acc
  keptGeom_acc := law_keptGeom_acc

end ConLecheX86.Prove.View
