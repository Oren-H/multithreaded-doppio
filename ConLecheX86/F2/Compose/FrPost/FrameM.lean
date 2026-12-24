import ConLecheX86.Compose.FrPost.Frame
import ConLecheX86.Prove.F9.ClPartsELM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Model.Layout

open Kraken.X64

open ConLecheX86.F2.Model.Layout
open ConLecheX86.Prove.F0.Layout (at')
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.Env (EnvImg)

namespace ConLecheX86.F2.Compose.FrPost.FrameM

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

end ConLecheX86.F2.Compose.FrPost.FrameM
