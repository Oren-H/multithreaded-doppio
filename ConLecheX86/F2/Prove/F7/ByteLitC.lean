import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy3
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F7
noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

/-- The arguments of `lit_type`: the literal's node and its word 1. -/
structure LTA where
  h : Handle
  w : Nat

/-- `lit_type(rdi h)`: `h` is a literal of bytes with word 1 `w`. -/
def LTA.regs (σ : RState) (x : LTA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.h ∧ σ.store.viewE? x.h = some (.strLit x.w)

/-- The arguments of `lit_proj`: the structure's name, the field, the literal's node and its word 1. -/
structure LPA where
  sn : Handle
  i : Nat
  h : Handle
  w : Nat

/-- `lit_proj(rdi sn, rsi i, rdx h)`: `sn` a name, `h` a literal of bytes with word 1 `w`. -/
def LPA.regs (σ : RState) (x : LPA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.sn ∧ t.regs.rsi.toBitVec.toNat = x.i ∧ t.regs.rdx.toBitVec.toNat = x.h ∧
    (σ.store.decodeN x.sn).isSome ∧ σ.store.viewE? x.h = some (.strLit x.w)

/-- An application whose head is a constant without levels under one or two arguments. -/
def ConstHead (st : Store) (e : Handle) : Prop :=
  ∃ f b c us, st.viewE? e = some (.app f b) ∧ st.viewLs? us = some [] ∧
    (st.viewE? f = some (.const c us) ∨ ∃ g a, st.viewE? f = some (.app g a) ∧ st.viewE? g = some (.const c us))

/-- `reduce_byte(rdi e, rsi d)`: `e` live, its head a constant without levels. -/
def rbRegs (σ : RState) (x : HD) (t : MachineData) : Prop :=
  HD.regs σ x t ∧ ConstHead σ.store x.i

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- **`lit_type(rdi h)`** at `fuelTop` with stack need `nd`: `rax` = the type of the literal, or the exit
`cl_decline`. -/
def litTypeK (nd : Nat) : Contract (KArgs V LTA) :=
  rmC V { regs := LTA.regs, res := resH, need := nd } (fun x fe _ => litTypeHF2 fe x.w) fuelTop

/-- **`lit_proj(rdi sn, rsi i, rdx h)`** at `fuelTop` with stack need `nd`: `rax` = the field, or 0. -/
def litProjK (nd : Nat) : Contract (KArgs V LPA) :=
  rmC V { regs := LPA.regs, res := resOH, need := nd } (fun x fe _ => Red.litProjHF2 fe x.sn x.i x.w) fuelTop

/-- **`reduce_byte(rdi e, rsi d)`** at rank `n`: `rax` = the number, or 0. -/
def reduceByteC (n : Nat) : Contract (KArgs V HD) :=
  rmC V { regs := rbRegs, res := resOH } (fun x fe e => M3c.reduceByteHF2 (K fe n e) fe x.d x.i) n

end
end ConLecheX86.F2.Prove.F7
