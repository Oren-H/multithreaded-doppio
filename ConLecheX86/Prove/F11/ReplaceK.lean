import ConLecheX86.Prove.F11.Tier
import ConLecheX86.Prove.F11.RfvC
import ConLecheX86.Prove.F11.RappC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.ReplaceK

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Replace

variable (T : TierI) [XHost]

/-! ## `ib_replace_fvars` -/

structure RFA where
  p : BitVec 64
  F : FvMap
  e : Handle

def RFA.regs (σ : RState) (x : RFA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.p ∧ t.regs.rsi.toBitVec.toNat = x.e ∧ LiveE σ.store x.e ∧ FvMapOK σ.store x.F

/-! ## `ib_replace_apps` -/

/-- `ib_replace_apps(rdi p, rsi k, rdx us, rcx n, r8 e)`: the names' address `p`, the names, `us`, `n`, the term. -/
structure RAA where
  p : BitVec 64
  names : List Handle
  us : Handle
  n : Nat
  e : Handle

/-- Its registers: `rdi` the names, `rsi` their count, `rdx` us (a u32 handle, compared by handle), `rcx` n, `r8`
the term (zero-extended, live). -/
def RAA.regs (σ : RState) (x : RAA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.p ∧ t.regs.rsi.toBitVec.toNat = x.names.length ∧ t.regs.rdx.toBitVec.toNat = x.us ∧
    x.us < 2 ^ 32 ∧ t.regs.rcx.toBitVec.toNat = x.n ∧ x.n + x.names.length ≤ 2 ^ 64 ∧ t.regs.r8.toBitVec.toNat = x.e ∧ LiveE σ.store x.e

/-! ## The models at `T.I` are the memo-free walks -/

end ConLecheX86.Prove.F11.ReplaceK
