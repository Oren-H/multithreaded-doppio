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

/-- `st_mk_app(rdi f, rsi a)`: `mkAppH f a`. -/
def mkAppK (nd : Nat) : Contract (KArgs V HH) :=
  rmC V { regs := HH.regs, res := resH, need := nd } (fun x _ _ => mkAppH x.a x.b) fuelTop

/-- `st_mk_lam(rdi t, rsi b)`: `mkLamH t b`. -/
def mkLamK (nd : Nat) : Contract (KArgs V HH) :=
  rmC V { regs := HH.regs, res := resH, need := nd } (fun x _ _ => mkLamH x.a x.b) fuelTop

/-- `st_mk_fvar(rdi idx, rsi ty)`: `mkFVarH idx ty`. -/
def mkFVarK (nd : Nat) : Contract (KArgs V NH) :=
  rmC V { regs := NH.regs, res := resH, need := nd } (fun x _ _ => mkFVarH x.i x.h) fuelTop

/-- `st_mk_natlit(rdi v)`: `mkNatLitH v` (`v < 2^64`: the register's value). -/
def mkNatLitK (nd : Nat) : Contract (KArgs V N1) :=
  rmC V { regs := N1.regs, res := resH, need := nd } (fun x _ _ => mkNatLitH x.v) fuelTop

/-- `st_mk_proj(rdi s, rsi i, rdx e)`: `mkProjH s i e`. -/
def mkProjK (nd : Nat) : Contract (KArgs V HNH) :=
  rmC V { regs := HNH.regs, res := resH, need := nd } (fun x _ _ => mkProjH x.s x.i x.e) fuelTop

/-! ## The walks -/

/-- `inst1_m(rdi e, rsi v, rdx d)`: `Red.inst1 e v d` (con-leche `instantiate1`). -/
def inst1K (nd : Nat) : Contract (KArgs V HHN) :=
  rmC V { regs := HHN.regs, res := resH, need := nd } (fun x _ _ => Red.inst1 x.e x.v x.d) fuelTop

/-- `abs1(rdi e, rsi d, rdx 0)`: `abs1H e d` (con-leche `abstract1`). -/
def abs1K (nd : Nat) : Contract (KArgs V HD) :=
  rmC V { regs := HD.regs0, res := resH, need := nd } (fun x _ _ => abs1H x.i x.d) fuelTop

end ConLecheX86.Prove.F7
