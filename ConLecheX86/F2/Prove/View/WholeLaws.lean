import ConLecheX86.F2.Prove.View.Laws.Basic
import ConLecheX86.F2.Prove.View.Laws.Geom
import ConLecheX86.F2.Prove.View.Laws.KeptStep
import ConLecheX86.F2.Flush.Below.KeptNoRO2

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Kept

namespace ConLecheX86.F2.Prove.View

variable [XHost]

theorem wholeLaws (L2 : ConLecheX86.Model.Lim2) : ConLecheX86.F2.Prove.View.WholeLaws L2 where
  payload := law_payload
  env_step := law_env_step
  h_step := law_h_step
  kept_step := law_kept_step
  tGeom_acc := law_tGeom_acc
  keptGeom_acc := law_keptGeom_acc

end ConLecheX86.F2.Prove.View
