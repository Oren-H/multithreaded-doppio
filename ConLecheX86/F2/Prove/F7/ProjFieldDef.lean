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

/-- The arguments of `proj_field_of`: the structure, the projection node, its structure name and field number, the depth. -/
structure PF where
  f : Handle
  vp : Handle
  sn : Handle
  i : Nat
  d : Nat

/-- The registers of `PF`; the structure is a live expression, `vp` a projection node of the store. -/
def PF.regs (σ : RState) (x : PF) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.f ∧ t.regs.rsi.toBitVec.toNat = x.vp ∧ t.regs.rdx.toBitVec.toNat = x.d ∧ LiveE σ.store x.f ∧
    ∃ e, σ.store.viewE? x.vp = some (.proj x.sn x.i e)

/-- `proj_field_of`'s answer: 1 where the head is no definition, 0 where no field is taken, else the field's handle. -/
def resPF (v : Option (Option Handle)) (σ' : RState) (s : MachineData) : Prop :=
  match v with
  | none => s.regs.rax.toBitVec.toNat = 1
  | some none => s.regs.rax.toBitVec.toNat = 0
  | some (some w) => s.regs.rax.toBitVec.toNat = w ∧ LiveE σ'.store w

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- **`proj_field_of` at rank `n`**, with `nf` bytes of stack below its return address. -/
def fieldOfC (nf n : Nat) : Contract (KArgs V PF) :=
  rmC V { regs := PF.regs, res := resPF, need := nf } (fun x fe e => projFieldOfHF2 (K fe n e) fe x.d x.f x.sn x.i) n

def FieldOfMeets (code : Program) (W : KView) (nm nf : Nat) : Prop :=
  ∀ {k : Nat}, XInfixAt code k → ∀ n : Nat, nm + 32 ≤ nf →
    (mkProjK (KView.withEnv W) nm).Meets 0 (Kraken.Labels.label! "st_mk_proj") →
    (whnfCoreC (KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "whnf_core") →
    (fieldOfC (KView.withEnv W) K nf n).Meets 0 (Kraken.Labels.label! "proj_field_of")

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
  rmC V { regs := PA.regs, res := resOB } (fun x fe e => projFieldHF2 (K fe n e) fe x.d x.a x.b x.v) n

def FieldMeets (code : Program) (na nf : Nat) : Prop :=
  ∀ {k : Nat}, XInfixAt code k → ∀ n : Nat, na + 232 ≤ cStackSlack → nf + 232 ≤ cStackSlack →
    (mkAppK V na).Meets 0 (Kraken.Labels.label! "st_mk_app") →
    (ProjFieldOf.fieldOfC V K nf n).Meets 0 (Kraken.Labels.label! "proj_field_of") →
    (whnfCoreC V K n).Meets 0 (Kraken.Labels.label! "whnf_core") →
    (defeqC V K n).Meets 0 (Kraken.Labels.label! "defeq") →
    (fieldC V K n).Meets 0 (Kraken.Labels.label! "proj_field")

end ConLecheX86.F2.Prove.F7.ProjField
