import ConLecheX86.Prove.F9.ClCheckCapTiers
import ConLecheX86.Prove.F9.IfaceWholeM
import ConLecheX86.M1.LinkRestrict
import ConLecheX86.Prove.F9.TopModelM3

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.Decl
open ConLecheX86.Prove.F9.Top (FrontGhost FrontOut)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.Prove.F9.IfaceWhole (St Outer IfaceWholeLaws)
open ConLecheX86.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.Prove.F9.ClCheckCap

section
variable [XHost] (M : LMap) (O : Outer) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLaws rd room cap preB)

def topRoom (M : LMap) (_S B : BitVec 64) : SepProp :=
  ∃∗ wt : List (BitVec 64), ⌜wt.length = M.arenaWords - M.arenaLimit⌝ ∗
    ((B + BitVec.ofNat 64 (8 * M.arenaLimit)) ↦₆₄* wt)

end

section
variable [XHost] (O : Outer) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLaws rd room cap preB)

end

end ConLecheX86.Prove.F9.ClCheckCap
