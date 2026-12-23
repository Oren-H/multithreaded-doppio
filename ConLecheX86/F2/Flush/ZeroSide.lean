import ConLecheX86Text.Version14
import ConLecheX86.Prove.Cap16.ZeroSide.SideJ
import ConLecheX86.F2.Flush.ZeroSideDefs

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86.Prove.Cap16.ZeroSide

namespace ConLecheX86.F2.Flush.ZeroSide.Side

variable [XHost]

abbrev PinCellsF2 (x : ZsArgsF2) (S : BitVec 64) (W : SepProp) : SepProp :=
  (x.t2m.zeroed ∗ x.t1m.zeroed ∗ x.roWordsF2 S ∗ x.wrWordsF2' S) ∗ SideJ.PinCellsJ x.toZsArgsJ S W

abbrev OutCellsF2 (x : ZsArgsF2) (S : BitVec 64) (W : SepProp) : SepProp :=
  (x.t2m.zeroed ∗ x.t1m.zeroed ∗ x.roWordsF2 S ∗ x.wrWordsF2' S) ∗ SideJ.OutCellsJ x.toZsArgsJ S W

/-! ## The axiom guard -/

end ConLecheX86.F2.Flush.ZeroSide.Side
