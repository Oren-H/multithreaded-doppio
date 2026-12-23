import ConLecheX86.Hand.Flush.ZeroSideLXCode
import ConLecheX86.Hand.Flush.ZeroSideLXDefs
import ConLecheX86.Hand.Flush.ZeroSideE7

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86.Prove.Cap16.ZeroSide
open ConLecheX86.F2.Flush.ZeroSide ConLecheX86.F2.Flush.ZeroSide.Side
open ConLecheX86.Hand.Flush.ZeroSideE7 ConLecheX86.Hand.Flush.ZeroSideE7.Side
open ConLecheX86.Hand.Flush.ZeroSideLX

namespace ConLecheX86.Hand.Flush.ZeroSideLX.Side

variable [XHost]

abbrev PinCellsLX (x : ZsArgsLX) (S : BitVec 64) (W : SepProp) : SepProp :=
  (((S + oLxBase) ↦₆₄ x.lxP) ∗ (x.lxP ↦₆₄* List.replicate x.lxWs.length 0#64)) ∗
    PinCellsE7 x.toZsArgsE7 S W

/-- The memory of the post. -/
abbrev OutCellsLX (x : ZsArgsLX) (S : BitVec 64) (W : SepProp) : SepProp :=
  (((S + oLxBase) ↦₆₄ x.lxP) ∗ (x.lxP ↦₆₄* List.replicate x.lxWs.length 0#64)) ∗
    OutCellsE7 x.toZsArgsE7 S W

/-! ## The composition: `cap_zero_side` meets `zsCLX` -/

/-! ## The axiom guard -/

end ConLecheX86.Hand.Flush.ZeroSideLX.Side
