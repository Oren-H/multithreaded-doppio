import ConLecheX86.Prove.F7.DefeqIface

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLeche

namespace ConLecheX86.Prove.F7.Arm

/-! ## The model of `defeq_binders` on two binder nodes -/

/-- Two binder nodes of the same kind. -/
def SameBinder (st : Store) (a b : Nat) : Prop :=
  (∃ t₁ b₁ t₂ b₂, st.viewE? a = some (.forallE t₁ b₁) ∧ st.viewE? b = some (.forallE t₂ b₂)) ∨
  (∃ t₁ b₁ t₂ b₂, st.viewE? a = some (.lam t₁ b₁) ∧ st.viewE? b = some (.lam t₂ b₂))

/-! ## The answers -/

/-- A `DeltaStepH` answer: `eax` the kind, `rdx` the pair of a `.cont`. -/
def resStep (v : DeltaStepH) (σ' : RState) (s : MachineData) : Prop :=
  match v with
  | .cont a b => s.regs.rax.toBitVec.toNat = 0 ∧ s.regs.rdx.toBitVec.toNat = a + b * 2 ^ 32 ∧ a < 2 ^ 32 ∧
      b < 2 ^ 32 ∧ LiveE σ'.store a ∧ LiveE σ'.store b
  | .eq => s.regs.rax.toBitVec.toNat = 1
  | .diff => s.regs.rax.toBitVec.toNat = 2
  | .unknown => s.regs.rax.toBitVec.toNat = 3

/-! ## The arguments of `defeq_list` and `lazy_delta_proj` -/

/-- `defeq_list(rdi pa, rsi pb, rdx n, rcx d)`: two buffers of `n` u32 handles, owned by the caller. -/
structure LArgs where
  pa : BitVec 64
  pb : BitVec 64
  as : List (BitVec 32)
  bs : List (BitVec 32)
  d : Nat

def LArgs.regs (σ : RState) (x : LArgs) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.pa ∧ t.regs.rsi.toBitVec = x.pb ∧ t.regs.rdx.toBitVec.toNat = x.as.length ∧
    t.regs.rcx.toBitVec.toNat = x.d ∧ x.bs.length = x.as.length ∧ x.as.length < 2 ^ 62 ∧
    (∀ c ∈ x.as, LiveE σ.store c.toNat) ∧ (∀ c ∈ x.bs, LiveE σ.store c.toNat)

/-- `lazy_delta_proj(rdi sn, rsi i, rdx a, rcx b, r8 d)`. -/
structure PArgs where
  sn : Handle
  i : Nat
  a : Handle
  b : Handle
  d : Nat

/-- `sn` names a NAME node. -/
def PArgs.regs (σ : RState) (x : PArgs) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.sn ∧ t.regs.rsi.toBitVec.toNat = x.i ∧ t.regs.rdx.toBitVec.toNat = x.a ∧
    t.regs.rcx.toBitVec.toNat = x.b ∧ t.regs.r8.toBitVec.toNat = x.d ∧ LiveE σ.store x.a ∧ LiveE σ.store x.b ∧
    (σ.store.decodeN x.sn).isSome

/-! ## The nine contracts -/

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

end ConLecheX86.Prove.F7.Arm
