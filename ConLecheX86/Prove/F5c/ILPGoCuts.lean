import ConLecheX86.Prove.F5c.Contracts
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.Prove.Store.GenMakersVC
import ConLecheX86.Prove.F5c.LPModel
import ConLecheX86.Prove.Walk.LiftGoFacts
import X86WP.Loop.Tactic
import X86WP.Mech.CallRoom
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (StoreStep cStackSlack LimitCell)

namespace ConLecheX86.Prove.F5c.ILPGo

open ConLecheX86.Prove.F5c

variable [XHost]

/-- The seven words below the entry's return cell (top first). -/
def Frame7 (t : MachineData) (a1 a2 a3 w3 w2 w1 w0 : BitVec 64) : SepProp :=
  ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ a1) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ a2) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ a3) ∗ ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ w3) ∗
    ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ w2) ∗ ((t.regs.rsp.toBitVec - 48#64) ↦₆₄ w1) ∗
    ((t.regs.rsp.toBitVec - 56#64) ↦₆₄ w0)

/-- The const arm's level buffer: its base (the loop's stack pointer) for `need` bytes. -/
def bufAt (t : MachineData) (need : Nat) : BitVec 64 := t.regs.rsp.toBitVec - 56#64 - BitVec.ofNat 64 need

/-- A binder node at `h`: `lam` or `forallE`. -/
def IsBin (st : Store) (h ty b : Nat) : Prop :=
  st.viewE? h = some (.lam ty b) ∨ st.viewE? h = some (.forallE ty b)

/-! ## The function's ends -/

omit [XHost] in
theorem any_frame {A R : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

omit [XHost] in
theorem any_absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact any_frame hm

end ConLecheX86.Prove.F5c.ILPGo
