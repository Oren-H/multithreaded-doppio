import ConLecheX86.F2.Compose.Supply.ZeroWords
import ConLecheX86.F2.Prove.Walk.WalksBCode
import ConLecheX86.F2.Prove.F11.NestOccB.Top
import ConLecheX86.F2.Prove.F11.DepthB.Top

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Prove.Walk.Wrap (wrapC)

namespace ConLecheX86.F2.Compose.Supply.ZeroWords

variable [XHost] [ZeroOK]

theorem nestOccB_ok (hlps : ConLecheX86.Prove.F9.LpsHas.lpsHasC.Meets 0 (Kraken.Labels.label! "lps_has")) (hwrap : wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    ConLecheX86.F2.Prove.F11.NestOccB.nestOccK.Meets 0 (Kraken.Labels.label! "ib_nest_occ_b") :=
  let ⟨_, hw⟩ := ZeroOK.walksB
  let ⟨_, _, _, _, _, _, _, _, _, _, q⟩ := ConLecheX86.F2.Prove.Walk.WalksBCode.placed hw
  ConLecheX86.F2.Prove.F11.NestOccB.nestOcc_meets q.nestOcc hlps hwrap

theorem depthB_ok (hwrap : wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) : ConLecheX86.F2.Prove.F11.DepthB.depthC.Meets 0 (Kraken.Labels.label! "ib_depth_b") :=
  let ⟨_, hw⟩ := ZeroOK.walksB
  let ⟨_, _, _, _, _, _, _, _, _, _, q⟩ := ConLecheX86.F2.Prove.Walk.WalksBCode.placed hw
  ConLecheX86.F2.Prove.F11.DepthB.depth_meets q.walkFuel hwrap

end ConLecheX86.F2.Compose.Supply.ZeroWords
