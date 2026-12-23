import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.M3c.Defeq
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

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

/-- `struct_eta_expand(rdi a, rsi b, rdx t, rcx k, r8 d)`: both sides, the type still to open, the binder count, the
depth. -/
structure ExpArgs where
  a : Handle
  b : Handle
  t : Handle
  k : Nat
  d : Nat

def ExpArgs.regs (σ : RState) (x : ExpArgs) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.a ∧ t.regs.rsi.toBitVec.toNat = x.b ∧ t.regs.rdx.toBitVec.toNat = x.t ∧
    t.regs.rcx.toBitVec.toNat = x.k ∧ t.regs.r8.toBitVec.toNat = x.d ∧
    LiveE σ.store x.a ∧ LiveE σ.store x.b ∧ LiveE σ.store x.t

variable (V : KView) [XHost] (K : EnvV → Nat → Bool → KnotH)

/-! ## The four contracts -/

def etaCertC (n : Nat) : Contract (KArgs V EtaArgs) :=
  rmC V { regs := EtaArgs.regs, res := resB } (fun x fe e => M3c.etaCertHF2 (K fe n e) x.d x.ty x.body x.b) n

/-- **`struct_eta_full` at rank `n`**: `structEtaFullH e (K fe n e) fe d a b`. -/
abbrev structEtaFullC (n : Nat) : Contract (KArgs V HHD) := armC V K M3c.structEtaFullHF2 n

/-- **`struct_eta_expand` at rank `n`**: `structEtaExpandH e (K fe n e) fe k d a b t`. -/
def structEtaExpandC (n : Nat) : Contract (KArgs V ExpArgs) :=
  rmC V { regs := ExpArgs.regs, res := resB }
    (fun x fe e => M3c.structEtaExpandHF2 e (K fe n e) fe x.k x.d x.a x.b x.t) n

abbrev structEtaCertC (n : Nat) : Contract (KArgs V HHD) := armC V K M3c.structEtaCertHF2 n

end ConLecheX86.F2.Prove.F7
