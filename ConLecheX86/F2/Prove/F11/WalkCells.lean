import ConLecheX86.Hand.Kept.NumTab
import X86WP.Heap.Extra

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumCells)

namespace ConLecheX86.F2.Prove.F11

def KWalkCells (S lim : BitVec 64) (c : NumSt) : SepProp := ((S + 56#64) ↦₆₄ lim) ∗ NumCells S c

theorem kwalkCells_noRO (S lim : BitVec 64) (c : NumSt) : (KWalkCells S lim c).NoRO := NoRO.sepConj (NoRO.pointsTo64 _ _) (ConLecheX86.F2.Prove.Walk.Wn.numCells_noro S c)

end ConLecheX86.F2.Prove.F11
