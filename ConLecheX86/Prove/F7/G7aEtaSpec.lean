import ConLecheX86.Prove.F7.KArm
import ConLecheX86.Prove.F7.OffCycle
import ConLecheX86.M3c.Defeq

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F7

/-! ## Arguments -/

/-- `eta_cert(rdi ty₁, rsi body₁, rdx b, rcx d)`: the λ's binder type and body, the other side, the depth. -/
structure EtaArgs where
  ty : Handle
  body : Handle
  b : Handle
  d : Nat

def EtaArgs.regs (σ : RState) (x : EtaArgs) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.ty ∧ t.regs.rsi.toBitVec.toNat = x.body ∧ t.regs.rdx.toBitVec.toNat = x.b ∧
    t.regs.rcx.toBitVec.toNat = x.d ∧ LiveE σ.store x.ty ∧ LiveE σ.store x.body ∧ LiveE σ.store x.b

variable (V : KView) [XHost] (K : EnvV → Nat → Bool → KnotH)

/-! ## The four contracts -/

def etaCertC (n : Nat) : Contract (KArgs V EtaArgs) :=
  rmC V { regs := EtaArgs.regs, res := resB } (fun x fe e => M3c.etaCertH (K fe n e) x.d x.ty x.body x.b) n

end ConLecheX86.Prove.F7
