import ConLecheX86.Prove.Cap16.ZeroSide.Side
import ConLecheX86.Prove.Cap16.ZeroSide.DefsJ

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop

namespace ConLecheX86.Prove.Cap16.ZeroSide.SideJ

variable [XHost]

abbrev PinCellsJ (x : ZsArgsJ) (S : BitVec 64) (W : SepProp) : SepProp :=
  (x.t15.zeroed ∗ x.lbv.zeroed ∗ x.roWordsJ S) ∗ Side.PinCells x.toZsArgs S W

abbrev OutCellsJ (x : ZsArgsJ) (S : BitVec 64) (W : SepProp) : SepProp :=
  (x.t15.zeroed ∗ x.lbv.zeroed ∗ x.roWordsJ S) ∗ Side.OutCells x.toZsArgs S W

end ConLecheX86.Prove.Cap16.ZeroSide.SideJ
