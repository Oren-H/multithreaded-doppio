import ConLecheX86.Hand.Flush.ZeroSideE7Defs
import ConLecheX86.Hand.Prove.F0.CellsLayout

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Prove.Cap16.ZeroSide
open ConLecheX86.F2.Flush.ZeroSide
open ConLecheX86.Hand.Flush.ZeroSideE7

namespace ConLecheX86.Hand.Flush.ZeroSideE8

variable [XHost]

/-- `W_WSC`: WSC's offset from `S`. -/
abbrev oWsc : BitVec 64 := 37748736#64
/-- `W_LLQ`: LLQ's offset from `S`. -/
abbrev oLlq : BitVec 64 := 520093696#64

end ConLecheX86.Hand.Flush.ZeroSideE8
