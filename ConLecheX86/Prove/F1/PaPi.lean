import ConLecheX86.Prove.F1.Apply
import ConLecheX86.Prove.Store.MakerC
import ConLecheX86.Prove.Store.Tables
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply

namespace ConLecheX86.Prove.F1.PaPi

def regs : ExprRec → MachineData → Prop
  | .forallE _ _ f a, t => t.regs.rcx.toBitVec.toNat = f ∧ t.regs.r8.toBitVec.toNat = a
  | _, _ => False

variable [XHost]

omit [XHost] in
theorem regs_app {r : ExprRec} {t : MachineData} (h : regs r t) : ∃ n bi f a, r = .forallE n bi f a := by
  cases r <;> simp only [regs] at h
  exact ⟨_, _, _, _, rfl⟩

end ConLecheX86.Prove.F1.PaPi
