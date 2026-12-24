import ConLecheX86.F2.Prove.Walk.WnGCuts
import ConLecheX86.F2.Prove.Walk.ClassRoom
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoN.B

open ConLecheX86.F2.Prove.Walk.Whole (MeetsW)

variable [XHost]

/-- **The contract of `inst_rev_go_b`** at the reservation `dd`, the makers' reservation `m`. -/
def goBC (V : Tables2) (m dd : Nat) : Contract (GoMArgs V) :=
  { goMC V m true dd with
    args := fun x t => (goMC V m true dd).args x t ∧
      ClassRoom m dd t.regs.rsp.toBitVec.toNat x.img.us t.regs.rdi.toBitVec.toNat }

/-- The walk at every reservation below `dd` (the induction hypothesis of the proof): a child's reservation is smaller, its class too. -/
def GoBBelow (V : Tables2) (m dd : Nat) : Prop :=
  ∀ dd', dd' < dd → MeetsW (goBC V m dd') (Back dd') dd' (Kraken.Labels.label! "inst_rev_go_b")

def GoRBelow (V : Tables2) (m dd : Nat) : Prop :=
  ∀ dd', dd' < dd → MeetsW (goBC V m dd') (Back dd') dd' (Kraken.Labels.label! "inst_rev_go_r")

def SilentR (V : Tables2) (m : Nat) : Prop :=
  ∀ dd, (∀ dd', dd' ≤ dd → MeetsW (goBC V m dd') (Back dd') dd' (Kraken.Labels.label! "inst_rev_go_b")) → MeetsW (goBC V m dd) (Back dd) dd (Kraken.Labels.label! "inst_rev_go_r")

theorem SilentR.below {V : Tables2} {m dd : Nat} (h : SilentR V m) (ih : GoBBelow V m dd) : GoRBelow V m dd :=
  fun dd' hd => h dd' fun dd'' h' => ih dd'' (Nat.lt_of_le_of_lt h' hd)

end ConLecheX86.F2.Prove.Walk.GoN.B
