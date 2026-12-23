import ConLecheX86.Compose.Bridge.FrPreSplit3H
import ConLecheX86.F2.Model.Layout
import ConLecheX86.Hand.Prove.F0.BindIdx

open Kraken.X64

open ConLecheX86.F2.Model.Layout
open ConLecheX86.Compose.Bridge.FrPreSplit3H (oOffs)

namespace ConLecheX86.F2.Compose.Bridge.FrPreSplit3H

def bOffs : List Nat :=
  [S_ARENA_TOP, S_ARENA_LIMIT, S_TAPP_BASE, S_TAPP_MASK, S_TAPP_SHIFT, S_TAPP_ROOM, S_TAPP_LIMIT,
   S_TLAM_BASE, S_TLAM_MASK, S_TLAM_SHIFT, S_TLAM_ROOM, S_TLAM_LIMIT,
   S_TPI_BASE, S_TPI_MASK, S_TPI_SHIFT, S_TPI_ROOM, S_TPI_LIMIT, 728, 736,
   S_TAPP_MASKI, S_TAPP_CAP, S_TLAM_MASKI, S_TLAM_CAP, S_TPI_MASKI, S_TPI_CAP, 88,
   S_BIH, W_ARENA, W_TAPP, W_TLAM, W_TPI]

def T9 : List Nat := bOffs ++ oOffs

end ConLecheX86.F2.Compose.Bridge.FrPreSplit3H
