import ConLecheX86.Hand.Prove.F0.CellsLayout
import ConLecheX86.Compose.FrPost.Frame
import ConLecheX86.Prove.F9.ClPartsELM
import ConLecheX86.Prove.F0.LayoutCapM
import ConLecheX86.Prove.F0.LayoutSpecM
import ConLecheX86.Prove.F0.LayoutMap

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model.Layout
open ConLecheX86.Prove.F0.Layout (at')
open ConLecheX86.Prove.F0.LayoutMap (LMap full)
open ConLecheX86.Prove.F0.LayoutM (lgXM lgPairM lgSideM)
open ConLecheX86.Prove.F9.ClCheck.ELM (writesNoTopB)
open ConLecheX86.Prove.Env (EnvImg)

namespace ConLecheX86.Compose.FrPost.FrameM

/-! ## The bases of the frame's areas, over the map -/

/-! ## ENV's entry image, over the map -/

def envEntryM (M : LMap) (W : BitVec 64) : EnvImg where
  eb := at' W M.env
  ews := List.replicate (M.cEnv / 8) 0
  et := 1
  off := []
  ob := at' W W_OVL
  ows := List.replicate (2 * C_OVL) 0
  n := 0
  mb := at' W W_OVLMAP
  mws := List.replicate (2 ^ C_OVLMAP_LOG) 0
  rb := at' W W_OVLREC
  rws := List.replicate (C_OVLREC / 8) 0
  rt := 0

/-! ## The frame's written words, over the map -/

/-! ## The frame's areas, over the map -/

end ConLecheX86.Compose.FrPost.FrameM
