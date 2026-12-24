import ConLecheX86.F2.Prove.Walk.LrC
import ConLecheX86.F2.Prove.Walk.ClassRoom
import ConLecheX86.F2.Prove.Walk.WnBC
import ConLecheX86.F2.Prove.Walk.WholeCall

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.Walk.Wn (keyN)

namespace ConLecheX86.F2.Prove.Walk.Lr.B
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

variable {V : Tables2} {Λ : LvSide}

/-- **The room of the visited node**: its class is below 15; the limit is at most `48 * (15 - class)` above the stack pointer; the reservation reaches `48 + dm`
below the limit. -/
def LRoom (dm dd : Nat) (x : LrArgs V Λ) (t : MachineData) : Prop :=
  cls x.img.us t.regs.rdi.toBitVec.toNat < 15 ∧
    x.lim.toNat + 48 * cls x.img.us t.regs.rdi.toBitVec.toNat ≤ t.regs.rsp.toBitVec.toNat + 720 ∧
    t.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd + x.lim.toNat

variable [XHost]

/-- **The contract of `inst_lr_go_b`**: `inst_lr_go`'s, with the node's room in the place of the two facts of the last guard. -/
noncomputable def lrGoBC (V : Tables2) (Λ : LvSide) (dm dd : Nat) : Contract (LrArgs V Λ) :=
  { lrGoC V Λ dm dd with
    args := fun x t => LPre x t ∧ t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ x.st.decodeE t.regs.rdi.toBitVec.toNat = some x.E ∧
      x.st.hasLP t.regs.rdi.toBitVec.toNat = true ∧ t.regs.rbp.toBitVec.toNat < satLbr ∧
      lbrCut x.st t.regs.rdi.toBitVec.toNat t.regs.rbp.toBitVec.toNat = false ∧
      t.regs.r13.toBitVec = keyN 0 t.regs.rbp.toBitVec.toNat x.gen.toNat ∧ 48 + dm ≤ x.lim.toNat ∧ LRoom dm dd x t }

def LrBelow (V : Tables2) (Λ : LvSide) (dm dd : Nat) : Prop :=
  ∀ dd', dd' < dd → Whole.MeetsW (lrGoBC V Λ dm dd') (lrX dd') dd' (Kraken.Labels.label! "inst_lr_go_b")

def LrSBelow (V : Tables2) (Λ : LvSide) (dm dd : Nat) : Prop :=
  ∀ dd', dd' < dd → Whole.MeetsW (lrGoBC V Λ dm dd') (lrX dd') dd' (Kraken.Labels.label! "inst_lr_go_s")

def SilentS (V : Tables2) (Λ : LvSide) (dm : Nat) : Prop :=
  ∀ dd, (∀ dd', dd' ≤ dd → Whole.MeetsW (lrGoBC V Λ dm dd') (lrX dd') dd' (Kraken.Labels.label! "inst_lr_go_b")) →
    Whole.MeetsW (lrGoBC V Λ dm dd) (lrX dd) dd (Kraken.Labels.label! "inst_lr_go_s")

theorem SilentS.below {V : Tables2} {Λ : LvSide} {dm dd : Nat} (h : SilentS V Λ dm) (ih : LrBelow V Λ dm dd) : LrSBelow V Λ dm dd :=
  fun dd' hd => h dd' fun dd'' h' => ih dd'' (Nat.lt_of_le_of_lt h' hd)

end ConLecheX86.F2.Prove.Walk.Lr.B
