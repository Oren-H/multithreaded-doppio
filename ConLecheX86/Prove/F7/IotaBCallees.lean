import ConLecheX86.Prove.F7.IotaB
import ConLecheX86.Prove.F7.KCall
import ConLecheX86.Prove.F7.EnvKView

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env

namespace ConLecheX86.Prove.F7.IotaB

open ConLecheX86.Prove.F7

/-! ## Arguments -/

/-- `inst_rev_range_m(rdi e, rsi top, rdx k, rcx d)` and `inst_list(…)`: the `k = vs.length` cells end at `top`. -/
structure RangeA where
  e : Handle
  top : BitVec 64
  vs : List (BitVec 32)
  d : Nat

/-- The address of the first cell. -/
def RangeA.buf (x : RangeA) : BitVec 64 := x.top - BitVec.ofNat 64 (4 * x.vs.length)

def RangeA.regs (σ : RState) (x : RangeA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.e ∧ t.regs.rsi.toBitVec = x.top ∧ t.regs.rdx.toBitVec.toNat = x.vs.length ∧
    t.regs.rcx.toBitVec.toNat = x.d ∧ 4 * x.vs.length ≤ x.top.toNat ∧ LiveE σ.store x.e ∧
    BufOK LiveE σ.store x.buf x.vs

/-- `defeq_list(rdi pa, rsi pb, rdx n, rcx d)`: two buffers of the same length. -/
structure PairA where
  pa : BitVec 64
  as : List (BitVec 32)
  pb : BitVec 64
  bs : List (BitVec 32)
  d : Nat

def PairA.regs (σ : RState) (x : PairA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.pa ∧ t.regs.rsi.toBitVec = x.pb ∧ t.regs.rdx.toBitVec.toNat = x.as.length ∧
    x.bs.length = x.as.length ∧ t.regs.rcx.toBitVec.toNat = x.d ∧
    BufOK LiveE σ.store x.pa x.as ∧ BufOK LiveE σ.store x.pb x.bs

section Sigs

variable [XHost]

def rangeSig (nd : Nat) : KSig RangeA Handle :=
  { regs := RangeA.regs, res := resH, xcells := fun x => BufCells x.buf x.vs,
    xacc := fun x => BufAcc x.buf x.vs, need := nd }

def pairSig : KSig PairA Bool :=
  { regs := PairA.regs, res := resB, xcells := fun x => BufCells x.pa x.as ∗ BufCells x.pb x.bs,
    xacc := fun x => BufAcc x.pa x.as ∧ BufAcc x.pb x.bs }

end Sigs

/-! ## The knot form with one more entry clause on the ghost (`rmCA`) and its call rule -/

section RmCA

variable (V : KView) [XHost]

end RmCA

/-! ## The callees' contracts -/

section Callees

variable (V : KView) [XHost] (K : EnvV → Nat → Bool → KnotH)

/-- **`inst_list`** in the knot form at `fuelTop`: `instListH e vs d`, `vs` the cells reversed. -/
def instListK (nd : Nat) : Contract (KArgs V RangeA) :=
  rmC V (rangeSig nd) (fun x _ _ => instListH x.e (hs x.vs).reverse x.d) fuelTop

end Callees

section CalleesEnv

variable (W : KView) [XHost] (K : EnvV → Nat → Bool → KnotH)

end CalleesEnv

end ConLecheX86.Prove.F7.IotaB
