import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.Prove.F0.LayoutSpec
import ConLecheX86.Hand.Prove.F0.Pair2Layout

open Kraken.X64

open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.F0.Layout (at')
open ConLecheX86.Hand.Prove.F0.Pair2Layout

namespace ConLecheX86.Hand.Prove.F0.Pair2Words

/-- The state word of the room that is left in the second home (4 bytes). -/
def S_PAIR_ROOM : Nat := 3856

/-- The state word of the second home's base. -/
def S_PAIR2_BASE : Nat := 3864

/-- The room 0 below the number 1: nothing goes over into the second home. -/
def roomNumW : BitVec 64 := 4294967296#64

/-- The two 64-bit words that `entry_layout` writes. -/
def pair2WordsM (M : LMap) (W : BitVec 64) (_inl : Nat) : List (Nat × BitVec 64) := [(S_PAIR2_BASE, at' W M.pair2), (S_PAIR_ROOM, roomNumW)]

end ConLecheX86.Hand.Prove.F0.Pair2Words
