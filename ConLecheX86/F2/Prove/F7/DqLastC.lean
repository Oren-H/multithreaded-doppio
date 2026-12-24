import ConLecheX86.F2.Prove.F7.V13.ArmNe
import ConLecheX86.F2.Prove.F7.DefeqStuckCuts
import ConLecheX86.Prove.Kept.View

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.DqLast
open_if_ns ConLecheX86.Prove

structure LQ where
  a : Handle
  b : Handle
  d : Nat
  u : Handle
  v : Handle

def LQ.regs (σ : RState) (x : LQ) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.a ∧ t.regs.rsi.toBitVec.toNat = x.b ∧ t.regs.rdx.toBitVec.toNat = x.d ∧
    t.regs.r8.toBitVec = ConLecheX86.Prove.Kept.PairImg.key x.u x.v ∧ LiveE σ.store x.a ∧ LiveE σ.store x.b ∧ LiveE σ.store x.u ∧ LiveE σ.store x.v ∧ x.a ≠ x.b

noncomputable def lastH (eager : Bool) (k : KnotH) (fe : EnvV) (x : LQ) : RM Bool := do
  if ← k.defeq x.d x.a x.b then pure true else M3c.stuckIrrelHF2 eager k fe x.d x.u x.v

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

noncomputable abbrev lastC (n : Nat) : Contract (KArgs V LQ) :=
  rmC V { regs := LQ.regs, res := resB } (fun x fe e => lastH e (K fe n e) fe x) n

end ConLecheX86.F2.Prove.F7.DqLast
