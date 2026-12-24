import ConLecheX86.F2.Prove.Walk.WasNDefs
import ConLecheX86.F2.Prove.Walk.WnAnyPlace
import ConLecheX86.F2.Prove.Walk.ClassRoom
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoN.Was.B

variable [XHost]

def goBC (V : Tables2) (m dd : Nat) : Contract (GoMArgs V) :=
  { goMC V m true dd with
    args := fun x t => (goMC V m true dd).args x t ∧
      ClassRoom m dd t.regs.rsp.toBitVec.toNat x.img.us t.regs.rdi.toBitVec.toNat }

/-- The walk at every reservation below `dd` (the induction hypothesis of the proof): a child's reservation is smaller, its class too. -/
def GoBBelow (V : Tables2) (m dd : Nat) : Prop :=
  ∀ dd', dd' < dd → (goBC V m dd').Meets dd' (Kraken.Labels.label! "inst_rev_was_b")

end ConLecheX86.F2.Prove.Walk.GoN.Was.B
