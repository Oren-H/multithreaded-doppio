import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.Prove.F7.Whnf
import ConLecheX86.Hand.Model.ProjLazy

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche

namespace ConLecheX86.Hand.Prove.F7.ProjLazy

variable (V : ConLecheX86.F2.Prove.F7.KView) [XHost]

/-- **`kr_x_seen` in the knot form** at `fuelTop`, need `ns`: the mark `xSeenH h` on the model state the bytes stand
for; `rax` holds its answer, which is below `2 ^ 32`. -/
def seenC (ns : Nat) : Contract (ConLecheX86.F2.Prove.F7.KArgs V Handle) :=
  ConLecheX86.F2.Prove.F7.rmC V
    { regs := ConLecheX86.Prove.F7.Whnf.eRegs,
      res := fun a _ s => s.regs.rax.toBitVec.toNat = a ∧ a < 2 ^ 32,
      need := ns }
    (fun h _ _ => ConLecheX86.Hand.Model.ProjLazy.xSeenH h) ConLecheX86.Prove.F7.fuelTop

end ConLecheX86.Hand.Prove.F7.ProjLazy
