import ConLecheX86.Hand.Flush.ZeroSideLX
import ConLecheX86.Hand.Flush.ZeroSideLX8Code
import ConLecheX86.Hand.Flush.ZeroSideLX8Defs

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86.Prove.Cap16.ZeroSide
open ConLecheX86.F2.Flush.ZeroSide ConLecheX86.F2.Flush.ZeroSide.Side
open ConLecheX86.Hand.Flush.ZeroSideE7 ConLecheX86.Hand.Flush.ZeroSideE7.Side
open ConLecheX86.Hand.Flush.ZeroSideLX ConLecheX86.Hand.Flush.ZeroSideLX.Side
open ConLecheX86.Hand.Flush.ZeroSideE8 ConLecheX86.Hand.Flush.ZeroSideLX8

namespace ConLecheX86.Hand.Flush.ZeroSideLX8.Side

variable [XHost]

abbrev PinCellsLX8 (x : ZsArgsLX8) (S : BitVec 64) (W : SepProp) : SepProp :=
  (((S + oLpu2Tbl) ↦₆₄* List.replicate x.lpu2Ws.length 0#64) ∗ ((S + oLpud2N) ↦₆₄ 0#64)) ∗
    ((((S + oWsc) ↦₆₄* List.replicate x.wscWs.length 0#64) ∗
      ((S + oLlq) ↦₆₄* List.replicate x.llqWs.length 0#64) ∗ ((S + oArenaLimitApp) ↦₆₄ x.appOld)) ∗
    PinCellsLX x.toZsArgsLX S W)

/-- The memory of the post. -/
abbrev OutCellsLX8 (x : ZsArgsLX8) (S : BitVec 64) (W : SepProp) : SepProp :=
  (((S + oLpu2Tbl) ↦₆₄* List.replicate x.lpu2Ws.length 0#64) ∗ ((S + oLpud2N) ↦₆₄ 0#64)) ∗
    ((((S + oWsc) ↦₆₄* List.replicate x.wscWs.length 0#64) ∗
      ((S + oLlq) ↦₆₄* List.replicate x.llqWs.length 0#64) ∗ ((S + oArenaLimitApp) ↦₆₄ (x.arenaEnd - 3#64))) ∗
    OutCellsLX x.toZsArgsLX S W)

/-! ## The composition: `cap_zero_side` meets `zsCLX8` -/

/-! ## The axiom guard -/

end ConLecheX86.Hand.Flush.ZeroSideLX8.Side
