import ConLecheX86.Compose.Bridge.KnotArmsDefeq
import ConLecheX86.Prove.F9.PinsC.Bridge
import ConLecheX86.Compose.OuterF11

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F9.IfaceWhole
open ConLecheX86.Prove.View
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc)
open ConLecheX86.Compose.Bridge.KnotArms
open ConLecheX86.Compose.Bridge.KnotArmsDefeq (defeqM defeqC_eq liveK_of_arms coreDefeq)

namespace ConLecheX86.Compose.Supply.EdgesAt34

open ConLecheX86.Prove.F9.Arms ConLecheX86.Prove.F9.Arms.Whole
open ConLecheX86.Prove.F9.PinsC (DArgs defeqDC)

section
variable [XHost] (O : Outer) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
  (L : IfaceWholeLaws rd room cap preB) {l : Int64}

/-- The knot's arguments of the pins' `defeq(rdi a, rsi b, rdx d)`: the two terms and the depth. -/
def defeqDK (x : DArgs) : ConLecheX86.Prove.F7.HHD := ⟨x.a, x.b, x.d⟩

end

end ConLecheX86.Compose.Supply.EdgesAt34
