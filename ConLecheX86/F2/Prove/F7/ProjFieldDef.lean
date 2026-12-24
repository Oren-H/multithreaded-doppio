import ConLecheX86.Hand.F2.Model2.CopyR
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import Kraken.X64.Parser

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.ProjFieldOf
open_if_ns ConLecheX86.Prove

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

end ConLecheX86.F2.Prove.F7.ProjFieldOf

namespace ConLecheX86.F2.Prove.F7.ProjField
open_if_ns ConLecheX86.Prove

/-- The arguments of `proj_field`: the two applications, the value of their head, the depth. -/
structure PA where
  a : Handle
  b : Handle
  v : Handle
  d : Nat

/-- The registers of `PA`; the two applications are live expressions, `v` a lambda of the store. -/
def PA.regs (σ : RState) (x : PA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.a ∧ t.regs.rsi.toBitVec.toNat = x.b ∧ t.regs.rdx.toBitVec.toNat = x.d ∧ t.regs.rcx.toBitVec.toNat = x.v ∧
    LiveE σ.store x.a ∧ LiveE σ.store x.b ∧ ∃ ty bd, σ.store.viewE? x.v = some (.lam ty bd)

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- **`proj_field` at rank `n`.** -/
def fieldC (n : Nat) : Contract (KArgs V PA) :=
  rmC V { regs := PA.regs, res := resOB } (fun x fe e => projFieldHF2 (K fe n e) fe e x.d x.a x.b x.v) n

end ConLecheX86.F2.Prove.F7.ProjField
