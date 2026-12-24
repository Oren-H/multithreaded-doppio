import ConLecheX86.Prove.Walk.LiftGoC
import ConLecheX86.M3a.Lift

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk

namespace ConLecheX86.Prove.F5.InstLift

/-- The T14 kind of `inst_lift` (R0 `WM_OFF_ILIFT` = 4 * C_WALK_BYTES). -/
abbrev ilKind : Nat := 4

/-- The values as the model's array: `vs = cs.reverse`, as handles. -/
def valsOf (cs : List (BitVec 32)) : Array Handle := (cs.reverse.map (·.toNat)).toArray

/-- The address of the range's first cell, `top - 4k`. -/
abbrev rangeAt (t : MachineData) : BitVec 64 := t.regs.rsi.toBitVec - t.regs.rdx.toBitVec * 4#64

variable [XHost]

end ConLecheX86.Prove.F5.InstLift
