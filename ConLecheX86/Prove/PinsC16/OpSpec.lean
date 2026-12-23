import ConLecheX86.Prove.PinsC16.Spec
import ConLecheX86.Prove.PinsC16.ReadSpec
import ConLecheX86.Prove.Pins.OpSpec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Pins ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.PinsC16
open ConLecheX86.Prove.Pins

/-- `rdOp` reads exactly the lines `ls0` and gives `o`, whatever follows, with every fuel that covers them. -/
def ReadsOp (ls0 : Lines) (o : POp) : Prop :=
  ∀ fuel, ls0.length ≤ fuel → ∀ ls', rdOp fuel (ls0 ++ ls') = some (o, ls')

/-- The first word of op block `f` in a record. -/
def opBlock (f : Nat) : Nat := 16 + 16 * f

variable [XHost]

end ConLecheX86.Prove.PinsC16
