import ConLecheX86.Prove.F7.DefeqIface

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLeche

namespace ConLecheX86.Prove.F7.Arm

/-! ## The model of `defeq_binders` on two binder nodes -/

/-- `defeq_binders(a, b, d)`: M3c's `defeqBindersH` on the two binder nodes of the same kind (its pre). -/
def bindersM (k : KnotH) (d a b : Nat) : RM Bool := do
  match ← viewE a, ← viewE b with
  | .forallE t₁ b₁, .forallE t₂ b₂ => defeqBindersH k false bindersFuel d #[] t₁ b₁ t₂ b₂
  | .lam t₁ b₁, .lam t₂ b₂ => defeqBindersH k true bindersFuel d #[] t₁ b₁ t₂ b₂
  | _, _ => throw .exhausted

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

/-- A `LazyResH` answer: `eax` 0 / 1 for a verdict, 2 for `.unknown` with the pair in `rdx` (both live). -/
def resLazy (v : LazyResH) (σ' : RState) (s : MachineData) : Prop :=
  match v with
  | .verdict b => s.regs.rax.toBitVec.toNat = b.toNat
  | .unknown a b => s.regs.rax.toBitVec.toNat = 2 ∧ s.regs.rdx.toBitVec.toNat = a + b * 2 ^ 32 ∧ a < 2 ^ 32 ∧
      b < 2 ^ 32 ∧ LiveE σ'.store a ∧ LiveE σ'.store b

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

def quickC (n : Nat) : Contract (KArgs V HHD) :=
  rmC V { regs := HHD.regs, res := resOB } (fun x fe e => quickDefEqH (K fe n e) x.d x.a x.b) n

/-- **`defeq_offset`**: M3c's `defeqOffsetH`. -/
def offsetC (n : Nat) : Contract (KArgs V HHD) :=
  rmC V { regs := HHD.regs, res := resOB } (fun x fe e => defeqOffsetH (K fe n e) fe x.d x.a x.b) n

/-- **`defeq_list`**: M3a's `defEqListH` on the two buffers (caller-owned cells, given back unchanged). -/
def listC (n : Nat) : Contract (KArgs V LArgs) :=
  rmC V { regs := LArgs.regs, res := resB,
          xcells := fun x => ConLecheX86.Prove.Store.pointsToWords32 x.pa x.as ∗
            ConLecheX86.Prove.Store.pointsToWords32 x.pb x.bs,
          xacc := fun x => RdOK x.pa (4 * x.as.length) ∧ RdOK x.pb (4 * x.bs.length) }
    (fun x fe e => defEqListH fe e (K fe n e) x.d (x.as.map BitVec.toNat) (x.bs.map BitVec.toNat)) n

/-- **`defeq_spine`**: M3c's `defeqSpineH`. -/
def spineC (n : Nat) : Contract (KArgs V HHD) :=
  rmC V { regs := HHD.regs, res := resB } (fun x fe e => defeqSpineH e (K fe n e) fe x.d x.a x.b) n

/-- **`defeq_binders`**: `bindersM` (M3c's `defeqBindersH` on the two binder nodes of one kind). -/
def bindersC (n : Nat) : Contract (KArgs V HHD) :=
  rmC V { regs := fun σ x t => HHD.regs σ x t ∧ SameBinder σ.store x.a x.b, res := resB }
    (fun x fe e => bindersM (K fe n e) x.d x.a x.b) n

/-- **`lazy_delta_step`**: M3c's `lazyDeltaStepH`. -/
def stepC (n : Nat) : Contract (KArgs V HHD) :=
  rmC V { regs := HHD.regs, res := resStep } (fun x fe e => lazyDeltaStepH e (K fe n e) fe x.d x.a x.b) n

def lazyC (n : Nat) : Contract (KArgs V HHD) :=
  rmC V { regs := HHD.regs, res := resLazy }
    (fun x fe e => lazyDeltaReductionH e (K fe n e) fe x.d defeqLoopFuel x.a x.b) n

def projC (n : Nat) : Contract (KArgs V PArgs) :=
  rmC V { regs := PArgs.regs, res := resB }
    (fun x fe e => lazyDeltaProjReductionH e (K fe n e) fe x.d x.sn x.i defeqLoopFuel x.a x.b) n

/-- **`defeq_proj_pair`**: M3c's `defeqProjPairH`. -/
def pairC (n : Nat) : Contract (KArgs V HHD) :=
  rmC V { regs := HHD.regs, res := resB } (fun x fe e => defeqProjPairH e (K fe n e) fe x.d x.a x.b) n

end ConLecheX86.Prove.F7.Arm
