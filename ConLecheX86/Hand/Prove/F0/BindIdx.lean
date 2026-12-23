import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Model.Layout
import ConLecheX86.Prove.F0.LayoutSpecM

open Kraken.X64

open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.F0.Layout (nb)
open ConLecheX86.Prove.F0.LayoutM (lgLamM lgPiM)
open ConLecheX86.F2.Model.Layout (S_TLAM_MASKI S_TLAM_CAP S_TPI_MASKI S_TPI_CAP)

namespace ConLecheX86.Hand.Prove.F0.BindIdx

/-- The four 64-bit words `entry_layout` writes, at the tables' logs over the map. -/
def bindWordsM (M : LMap) (W : BitVec 64) (inl : Nat) : List (Nat × BitVec 64) :=
  [(S_TLAM_MASKI, nb (2 ^ lgLamM M.toLMap inl - 1)), (S_TLAM_CAP, nb (2 ^ lgLamM M.toLMap inl)),
   (S_TPI_MASKI, nb (2 ^ lgPiM M.toLMap inl - 1)), (S_TPI_CAP, nb (2 ^ lgPiM M.toLMap inl))]

/-- Their offsets. -/
def bindOffs : List Nat := [S_TLAM_MASKI, S_TLAM_CAP, S_TPI_MASKI, S_TPI_CAP]

end ConLecheX86.Hand.Prove.F0.BindIdx
