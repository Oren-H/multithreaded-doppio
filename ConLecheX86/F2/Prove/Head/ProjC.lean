import ConLecheX86.F2.Prove.Head.Cuts
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.ReduceProjC
import ConLecheX86.Hand.Prove.F7.ProjLazyC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig LiveE resOH fuelTop)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

structure RunT extends RunA where
  t : Handle

/-- `wm_run(rdi t, rsi d, rdx want, rcx sn, r8 i)`: `sn` and `i` are read when a field is wanted. -/
def RunT.regs (σ : RState) (x : RunT) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.t ∧ t.regs.rsi.toBitVec.toNat = x.d ∧ t.regs.rdx.toBitVec.toNat = x.want.toNat ∧
    LiveE σ.store x.t ∧ σ.store.lbr x.t = 0 ∧
    (x.want = true → t.regs.rcx.toBitVec.toNat = x.sn ∧ t.regs.r8.toBitVec.toNat = x.i ∧ (σ.store.decodeN x.sn).isSome)

/-- The answer of `wm_run`. -/
def resRun (v : Option (Handle × Bool)) (σ' : RState) (s : MachineData) : Prop :=
  match v with
  | none => s.regs.rax.toBitVec.toNat = 0
  | some (h, f) => s.regs.rax.toBitVec.toNat = h ∧ s.regs.rdx.toBitVec.toNat = f.toNat ∧ LiveE σ'.store h

/-- The arguments of `wm_proj`: the projected term, the structure's name, the field's number, the bound of the free variables; a ghost: the rank that the
caller's run has (no run without a frame reads it). -/
structure PjA where
  pe : Handle
  sn : Handle
  i : Nat
  d : Nat
  rank : Nat

def PjA.regs (σ : RState) (x : PjA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.pe ∧ t.regs.rsi.toBitVec.toNat = x.sn ∧ t.regs.rdx.toBitVec.toNat = x.i ∧
    t.regs.rcx.toBitVec.toNat = x.d ∧ (σ.store.decodeN x.sn).isSome ∧ LiveE σ.store x.pe

variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH) (C : EnvV → Bool → KnotH → WmFns)

/-- What a run is given by its arguments. -/
def runPA (n : Nat) (fe : EnvV) (e : Bool) (a : RunA) : WmP :=
  { fe := fe, eager := e, k := K fe n e, C := C fe e (K fe n e), d := a.d, want := a.want, sn := a.sn, i := a.i, rank := a.rank }

/-- What `wm_proj` is given: a run without a wish. -/
def projP (n : Nat) (fe : EnvV) (e : Bool) (x : PjA) : WmP :=
  { fe := fe, eager := e, k := K fe n e, C := C fe e (K fe n e), d := x.d, rank := x.rank }

/-- **The contract of `wm_run`.** -/
noncomputable def wmRunC (nr n m : Nat) : Contract (KArgs (KView.withEnv W) RunT) :=
  rmC (KView.withEnv W) { regs := RunT.regs, res := resRun, need := nr } (fun x fe e => wmRunHF2 L (runPA K C n fe e x.toRunA) x.t) m

/-- **The contract of `wm_proj`.** -/
noncomputable def wmProjC (np n m : Nat) : Contract (KArgs (KView.withEnv W) PjA) :=
  rmC (KView.withEnv W) { regs := PjA.regs, res := resOH, need := np } (fun x fe e => wmProjHF2 L (projP K C n fe e x) x.pe x.sn x.i) m

/-- **`kr_x_seen_by(rdi pe, rsi i)`** as the machine's `seenBy`: the mark, at most 2. -/
def seenK (ns n : Nat) : Contract (KArgs (KView.withEnv W) (Handle × Nat)) :=
  rmC (KView.withEnv W)
    { regs := fun σ a t => ConLecheX86.Prove.F7.Whnf.eRegs σ a.1 t ∧ t.regs.rsi.toBitVec.toNat = a.2,
      res := fun a _ s => s.regs.rax.toBitVec.toNat = a ∧ a ≤ 2, need := ns }
    (fun a fe e => (C fe e (K fe n e)).seenBy a.1 a.2) fuelTop

end ConLecheX86.F2.Prove.Head
