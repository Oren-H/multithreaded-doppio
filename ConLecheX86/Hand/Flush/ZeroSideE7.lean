import ConLecheX86.F2.Flush.ZeroSide
import ConLecheX86.Hand.Flush.ZeroSideE7Defs

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86.Prove.Cap16.ZeroSide
open ConLecheX86.F2.Flush.ZeroSide ConLecheX86.F2.Flush.ZeroSide.Side
open ConLecheX86.Hand.Flush.ZeroSideE7

namespace ConLecheX86.Hand.Flush.ZeroSideE7.Side

variable [XHost]

/-! ## The memory at the cut points -/

abbrev PinCellsE7 (x : ZsArgsE7) (S : BitVec 64) (W : SepProp) : SepProp :=
  (((S + oLpuTbl) ↦₆₄* List.replicate x.lpuWs.length 0#64) ∗ ((S + oLpudN) ↦₆₄ 0#64)) ∗
    PinCellsF2 x.toZsArgsF2 S W

abbrev OutCellsE7 (x : ZsArgsE7) (S : BitVec 64) (W : SepProp) : SepProp :=
  (((S + oLpuTbl) ↦₆₄* List.replicate x.lpuWs.length 0#64) ∗ ((S + oLpudN) ↦₆₄ 0#64)) ∗
    OutCellsF2 x.toZsArgsF2 S W

end ConLecheX86.Hand.Flush.ZeroSideE7.Side
