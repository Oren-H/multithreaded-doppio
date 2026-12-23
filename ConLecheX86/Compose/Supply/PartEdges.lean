import ConLecheX86.Compose.Bridge.KnotArmsDefeq
import ConLecheX86.Prove.F9.PinsC.Bridge

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F9.IfaceWhole
open ConLecheX86.Prove.View
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc)
open ConLecheX86.Compose.Bridge.KnotArms
open ConLecheX86.Compose.Bridge.KnotArmsDefeq (liveK_of_arms)

namespace ConLecheX86.Compose.Supply.PartEdges

open ConLecheX86.Prove.F9.Arms ConLecheX86.Prove.F9.Arms.Whole
open ConLecheX86.Prove.F9.PinsC (IArgs inferDC)

section
variable [XHost] (O : Outer) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
  (L : IfaceWholeLaws rd room cap preB) {l : Int64}

/-- The knot's argument of the pins' `infer(rdi e, rsi 0, rdx d)`: the term, the `infer` slot, the depth. -/
def inferDK (x : IArgs) : ConLecheX86.Prove.F7.HFD := ⟨x.e, false, x.d⟩

end

end ConLecheX86.Compose.Supply.PartEdges
