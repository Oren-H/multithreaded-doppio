import ConLecheX86.Prove.F7.Knot
import ConLecheX86.M3c.Iface

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F7

/-! ## Arguments and results -/

/-- Two handles (`rdi`, `rsi`): a binary maker's children. -/
structure HH where
  a : Handle
  b : Handle

def HH.regs (σ : RState) (x : HH) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.a ∧ t.regs.rsi.toBitVec.toNat = x.b ∧ LiveE σ.store x.a ∧ LiveE σ.store x.b

/-- A number and a handle (`rdi`, `rsi`): `st_mk_fvar(idx, ty)`. -/
structure NH where
  i : Nat
  h : Handle

def NH.regs (σ : RState) (x : NH) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.i ∧ t.regs.rsi.toBitVec.toNat = x.h ∧ LiveE σ.store x.h

/-- A number (`rdi`): `st_mk_natlit(v)`. -/
structure N1 where
  v : Nat

def N1.regs (_ : RState) (x : N1) (t : MachineData) : Prop := t.regs.rdi.toBitVec.toNat = x.v

/-- `inst1_m(rdi e, rsi v, rdx d)`. -/
structure HHN where
  e : Handle
  v : Handle
  d : Nat

def HHN.regs (σ : RState) (x : HHN) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.e ∧ t.regs.rsi.toBitVec.toNat = x.v ∧ t.regs.rdx.toBitVec.toNat = x.d ∧
    LiveE σ.store x.e ∧ LiveE σ.store x.v

/-- `abs1(rdi e, rsi d, rdx c)` at `c = 0` (the only form the arms call). -/
def HD.regs0 (σ : RState) (x : HD) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.i ∧ t.regs.rsi.toBitVec.toNat = x.d ∧ t.regs.rdx.toBitVec.toNat = 0 ∧
    LiveE σ.store x.i

/-- `st_mk_proj(rdi s, rsi i, rdx e)`: a name handle, an index (any 64-bit value), an
expression. -/
structure HNH where
  s : Handle
  i : Nat
  e : Handle

def HNH.regs (σ : RState) (x : HNH) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.s ∧ t.regs.rsi.toBitVec.toNat = x.i ∧ t.regs.rdx.toBitVec.toNat = x.e ∧
    (σ.store.decodeN x.s).isSome ∧ LiveE σ.store x.e

/-- An optional handle answer: `rax = 0` for `none` (handle 0 is no node), else the handle, a live node. -/
def resOH (v : Option Handle) (σ' : RState) (s : MachineData) : Prop :=
  match v with
  | none => s.regs.rax.toBitVec.toNat = 0
  | some h => s.regs.rax.toBitVec.toNat = h ∧ LiveE σ'.store h

variable (V : KView) [XHost]

/-! ## The makers -/

/-! ## The walks -/

end ConLecheX86.Prove.F7
