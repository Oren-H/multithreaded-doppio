import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.F2.Prove.F9.IfaceWholeM
import ConLecheX86.M4a.ModelAt
import ConLecheX86.Prove.F0.LayoutMapInit
import ConLecheX86.F2.Prove.F0.LayoutMapInit
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLeche
open ConLecheX86.Model
open ConLecheX86.Prove.F0.LayoutMap
open ConLecheX86.F2.Prove.F9.IfaceWhole (Outer IfaceWholeLaws)

namespace ConLecheX86.F2.Prove.F9.IfaceWholeAt
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9

def initOf (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) : Nat → Store → RState :=
  fun n st => ConLecheX86.F2.Prove.F0.LayoutMap.initAt M st n

end ConLecheX86.F2.Prove.F9.IfaceWholeAt
