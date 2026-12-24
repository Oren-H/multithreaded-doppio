import ConLecheX86.Compose.Bridge.KnotArms
import ConLecheX86.Compose.Bridge.CcvArmsA

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F9.IfaceWhole
open ConLecheX86.Prove.View
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd)
open ConLecheX86.Compose.Bridge.KnotArms

namespace ConLecheX86.Compose.Bridge.KnotArmsDefeq

open ConLecheX86.Prove.F9.Arms ConLecheX86.Prove.F9.Arms.Whole

section
variable [XHost] (O : Outer) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
  (L : IfaceWholeLaws rd room cap preB) {l : Int64}

/-- The knot's arguments of the arms' `defeq(rdi a, rsi b, rdx 0)`: the two terms, depth 0. -/
def defeqK (p : Handle × Handle) : ConLecheX86.Prove.F7.HHD := ⟨p.1, p.2, 0⟩

/-- The core's `defeq` under a constant name (see `KnotArms.coreInfer`). -/
def coreDefeq (C : CoreI) : EnvV → Nat → Handle → Handle → WM C.CS Bool := C.defeq

end

end ConLecheX86.Compose.Bridge.KnotArmsDefeq
