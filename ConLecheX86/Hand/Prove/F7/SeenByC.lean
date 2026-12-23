import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.Prove.F7.Whnf
import ConLecheX86.Hand.Model.SeenBy

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche

namespace ConLecheX86.Hand.Prove.F7.SeenBy

variable (V : ConLecheX86.F2.Prove.F7.KView) [XHost]

/-- **`kr_x_seen_by` in the knot form** at `fuelTop`, need `ns`: the mark `xSeenByH h i` on the model state the bytes stand for; `rax`
holds its answer, which is at most 2. The arguments: the key and the asker's number. -/
def seenByC (ns : Nat) : Contract (ConLecheX86.F2.Prove.F7.KArgs V (Handle × Nat)) :=
  ConLecheX86.F2.Prove.F7.rmC V
    { regs := fun σ a t => ConLecheX86.Prove.F7.Whnf.eRegs σ a.1 t ∧ t.regs.rsi.toBitVec.toNat = a.2,
      res := fun a _ s => s.regs.rax.toBitVec.toNat = a ∧ a ≤ 2,
      need := ns }
    (fun a _ _ => ConLecheX86.Hand.Model.SeenBy.xSeenByH a.1 a.2) ConLecheX86.Prove.F7.fuelTop

end ConLecheX86.Hand.Prove.F7.SeenBy
