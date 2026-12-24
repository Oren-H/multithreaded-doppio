import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.Prove.F0.LayoutSpec
import ConLecheX86.Hand.Prove.F0.AskLayout

open Kraken.X64

open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.F0.Layout (at')

namespace ConLecheX86.Hand.Prove.F0.AskWords

/-- The table's 64-bit word that `entry_layout` writes: `S_ASK_BASE := W' + M.ask`. -/
def askWordsM (M : LMap) (W : BitVec 64) (_inl : Nat) : List (Nat × BitVec 64) :=
  [(ConLecheX86.Hand.Prove.F0.AskLayout.S_ASK_BASE, at' W M.ask)]

end ConLecheX86.Hand.Prove.F0.AskWords
