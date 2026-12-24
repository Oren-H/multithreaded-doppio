import ConLecheX86.Prove.F7.Knot
import ConLecheX86.Prove.F7.OffCycle
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.M3a.Iota
import ConLecheX86.M3a.IotaOps
import ConLecheX86.M3a.Spine

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F7.IotaB

open ConLecheX86.Prove.F7

/-! ## Buffers of u32 handles -/

/-- The handles of a buffer's cells. -/
def hs (vs : List (BitVec 32)) : List Handle := vs.map BitVec.toNat

/-- A buffer of u32 cells at `buf`. -/
def BufCells (buf : BitVec 64) (vs : List (BitVec 32)) : SepProp :=
  ConLecheX86.Prove.Store.pointsToWords32 buf vs

/-- Its access fact: read. -/
def BufAcc [XHost] (buf : BitVec 64) (vs : List (BitVec 32)) : Prop := RdOK buf (4 * vs.length)

/-- A buffer handed over: 4-aligned, no wrap, fewer than `2^32` cells, every cell's handle meets `P` in the store. -/
def BufOK (P : Store → Handle → Prop) (st : Store) (buf : BitVec 64) (vs : List (BitVec 32)) : Prop :=
  buf.toNat % 4 = 0 ∧ buf.toNat + 4 * vs.length < 2 ^ 64 ∧ vs.length < 2 ^ 32 ∧ ∀ v ∈ vs, P st v.toNat

/-- A live level node (`iota_case_at`'s comparand levels). -/
def LiveL (st : Store) (h : Handle) : Prop := (st.viewL? h).isSome

/-- A name node (what `env_find` asks of its argument). -/
def IsName (st : Store) (h : Handle) : Prop := ∃ v, st.node? h = some (.n v)

/-! ## The arguments -/

/-- `pi_residual(rdi e, rsi buf, rdx n)` and `inst_spine(…, rcx t)`: a handle, a buffer, (the cursor `t`). -/
structure EB where
  e : Handle
  buf : BitVec 64
  vs : List (BitVec 32)
  t : Nat := 0

def EB.regs (σ : RState) (x : EB) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.e ∧ t.regs.rsi.toBitVec = x.buf ∧ t.regs.rdx.toBitVec.toNat = x.vs.length ∧
    LiveE σ.store x.e ∧ BufOK LiveE σ.store x.buf x.vs

/-- `inst_spine`'s registers: `EB.regs` and `rcx = t`, `t < 2^63` (the text's `t + 1` does not wrap). -/
def EB.regsT (σ : RState) (x : EB) (t : MachineData) : Prop :=
  EB.regs σ x t ∧ t.regs.rcx.toBitVec.toNat = x.t ∧ x.t < 2 ^ 63

/-- `iota_certs_full(rdi ty, rsi buf, rdx n, rcx d)`. -/
structure TBD where
  ty : Handle
  buf : BitVec 64
  vs : List (BitVec 32)
  d : Nat

def TBD.regs (σ : RState) (x : TBD) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.ty ∧ t.regs.rsi.toBitVec = x.buf ∧ t.regs.rdx.toBitVec.toNat = x.vs.length ∧
    t.regs.rcx.toBitVec.toNat = x.d ∧ LiveE σ.store x.ty ∧ BufOK LiveE σ.store x.buf x.vs

/-- `iota_index_ok(rdi tyCtor, rsi margs, rdx nm | cnP << 32, rcx idx, r8 nidx, r9 d)`; `mI`, `rP` are ghosts
(the caller calls it only at `mI ≠ rP`). -/
structure IdxA where
  ty : Handle
  mbuf : BitVec 64
  ms : List (BitVec 32)
  cnP : Nat
  ibuf : BitVec 64
  is : List (BitVec 32)
  d : Nat
  mI : Nat
  rP : Nat

def IdxA.regs (σ : RState) (x : IdxA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.ty ∧ t.regs.rsi.toBitVec = x.mbuf ∧
    t.regs.rdx.toBitVec.toNat = x.ms.length + 2 ^ 32 * x.cnP ∧ x.cnP < 2 ^ 32 ∧
    t.regs.rcx.toBitVec = x.ibuf ∧ t.regs.r8.toBitVec.toNat = x.is.length ∧ t.regs.r9.toBitVec.toNat = x.d ∧
    x.mI ≠ x.rP ∧ LiveE σ.store x.ty ∧ BufOK LiveE σ.store x.mbuf x.ms ∧ BufOK LiveE σ.store x.ibuf x.is

/-- `iota_case_at(rdi isK, rsi induct, rdx vs, rcx nv)`: the levels are LEVEL handles. -/
structure CaseA where
  isK : Bool
  induct : Handle
  buf : BitVec 64
  vs : List (BitVec 32)

def CaseA.regs (σ : RState) (x : CaseA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.isK.toNat ∧ t.regs.rsi.toBitVec.toNat = x.induct ∧ t.regs.rdx.toBitVec = x.buf ∧
    t.regs.rcx.toBitVec.toNat = x.vs.length ∧ IsName σ.store x.induct ∧ BufOK LiveL σ.store x.buf x.vs

/-! ## The signatures -/

section Sigs

variable [XHost]

/-- `pi_residual`'s signature (unguarded: `need = nd`). -/
def piResidualSig (nd : Nat) : KSig EB (Option Handle) :=
  { regs := EB.regs, res := resOH, xcells := fun x => BufCells x.buf x.vs,
    xacc := fun x => BufAcc x.buf x.vs, need := nd }

/-- `inst_spine`'s signature (unguarded: `need = nd`). -/
def instSpineSig (nd : Nat) : KSig EB Handle :=
  { regs := EB.regsT, res := resH, xcells := fun x => BufCells x.buf x.vs,
    xacc := fun x => BufAcc x.buf x.vs, need := nd }

/-- `iota_certs_full`'s signature (guarded). -/
def certsSig : KSig TBD Bool :=
  { regs := TBD.regs, res := resB, xcells := fun x => BufCells x.buf x.vs, xacc := fun x => BufAcc x.buf x.vs }

/-- `iota_index_ok`'s signature (guarded); the two buffers are disjoint. -/
def indexSig : KSig IdxA Bool :=
  { regs := IdxA.regs, res := resB, xcells := fun x => BufCells x.mbuf x.ms ∗ BufCells x.ibuf x.is,
    xacc := fun x => BufAcc x.mbuf x.ms ∧ BufAcc x.ibuf x.is }

/-- `leaf_guard`'s signature (guarded at both functions; the state block's room is tested: `need = nd` is kept as a
parameter for the walk's callee `walk_wrap`). -/
def leafSig (nd : Nat) : KSig HH Bool := { regs := HH.regs, res := resB, need := nd }

end Sigs

/-! ## The models -/

/-- `leaf_guard`'s model: con-leche's `Expr.leafGuard` on handles (`leafGuardS`, `leafGuardS_spec`). -/
def leafM (x : HH) (_ : EnvV) (_ : Bool) : RM Bool := Red.readS (leafGuardS · x.a x.b)

/-! ## The contracts -/

section Contracts

variable (V : KView) [XHost] (K : EnvV → Nat → Bool → KnotH)

end Contracts

/-! ## The fields by `rfl` (for callers) -/

section Fields

variable [XHost]

theorem piResidualSig_xcells (nd : Nat) (x : EB) : (piResidualSig nd).xcells x = BufCells x.buf x.vs := rfl
theorem indexSig_xcells (x : IdxA) : indexSig.xcells x = (BufCells x.mbuf x.ms ∗ BufCells x.ibuf x.is) := rfl

end Fields

end ConLecheX86.Prove.F7.IotaB
