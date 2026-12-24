import ConLecheX86.Prove.F1.FrViewC16
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines ConLecheX86.Prove.F1.PsView ConLecheX86.Prove.F1.FrViewC16

namespace ConLecheX86.Prove.F1.FrParseC16

variable {V : Tables} {W : RestView}

/-! ## The code -/

/-! ## The split of a stream -/

/-- `qo` ends the main region of the stream `B`: no main region, or the main region ends with an LF and 64 bytes
of the stream follow it. -/
def SplitPt (B : List (BitVec 8)) (qo : Nat) : Prop :=
  qo = 0 ∨ (qo + 64 ≤ B.length ∧ B[qo - 1]? = some 0x0A#8)

/-- What the copy puts into TAIL: the tail of the stream from `qo`, with one LF added when the stream does not end
with one. -/
def tailOf (B : List (BitVec 8)) (qo : Nat) : List (BitVec 8) :=
  B.drop qo ++ (if B.getLast? = some 0x0A#8 then [] else [0x0A#8])

/-! ## The cut table -/

variable [XHost]

end ConLecheX86.Prove.F1.FrParseC16
