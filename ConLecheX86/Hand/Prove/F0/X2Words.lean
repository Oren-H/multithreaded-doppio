import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.LayoutSpecM
import ConLecheX86.Prove.F0.LayoutSpec
import ConLecheX86.Hand.Prove.F0.X2Layout

open Kraken.X64

open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.F0.LayoutM (lgXM)
open ConLecheX86.Prove.F0.Layout (at' nb)
open ConLecheX86.F2.Model.Layout (EL_SH_GEN)
open ConLecheX86.Hand.Prove.F0.X2Layout

namespace ConLecheX86.Hand.Prove.F0.X2Words

def S_X2_ON : Nat := 3872

def S_X2_BASE : Nat := 3880

def x2TopW : BitVec 64 := 4294967296#64

/-- The two 64-bit words that `entry_layout` writes. -/
def x2WordsM (M : LMap) (W : BitVec 64) (_inl : Nat) : List (Nat × BitVec 64) := [(S_X2_BASE, at' W M.x2), (S_X2_ON, x2TopW)]

def xmapWordM (M : LMap) (inl : Nat) : BitVec 64 := nb (EL_SH_GEN - lgXM M inl)

end ConLecheX86.Hand.Prove.F0.X2Words
