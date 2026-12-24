import ConLecheX86.Prove.F0.LayoutSpec
import ConLecheX86.Prove.F0.LayoutMap
import ConLecheX86.Prove.F0.LayoutSpecM
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.Store.Acc
import ConLecheX86.M1.Layout
import X86WP.Mech.Contract

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Model.Layout
open ConLecheX86.Prove.F0.Layout
open ConLecheX86.Prove.F0.LayoutMap
open ConLecheX86.Prove.F0.LayoutM

namespace ConLecheX86.Prove.F0.LayoutCapM

def hotWordsQ (q : Bool) (oB oM oS oL oK : Nat) (base : BitVec 64) (lg lgs sh : Nat) :
    List (Nat × BitVec 64) :=
  [(oB, base), (oM, nb ((2 ^ lg - 1) * 2 ^ lgs)), (oS, nb (sh - lg)), (oL, nb (hotLimit lg)),
   (oK, nb (if q then hotLimit lg - hotLimit lg / 4 else hotLimit lg))]

/-! ## 4. The contract -/

end ConLecheX86.Prove.F0.LayoutCapM
