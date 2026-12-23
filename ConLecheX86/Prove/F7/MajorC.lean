import ConLecheX86.Prove.F7.G7aSpec
import ConLecheX86.Prove.F7.IotaB

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.F7.IotaB (IsName BufOK BufCells BufAcc hs)

namespace ConLecheX86.Prove.F7

/-! ## The arguments -/

/-- `iota_rec(rdi R, rsi base, rdx us, rcx args, r8 nargs, r9 d)`: the recursor's CREC `R` with its list base, the
const's level list `us`, the spine's arguments (`nargs` u32 handles at `args`, read only); ghosts: the recursor's
name `c` and record. -/
structure IRA where
  R : BitVec 64
  base : BitVec 64
  us : Handle
  buf : BitVec 64
  vs : List (BitVec 32)
  d : Nat
  c : Handle
  cv : CValH
  mI : Nat
  rP : Nat
  isK : Bool
  rules : List RecRuleH

def IRA.regs (σ : RState) (x : IRA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.R ∧ t.regs.rsi.toBitVec = x.base ∧ t.regs.rdx.toBitVec.toNat = x.us ∧
    t.regs.rcx.toBitVec = x.buf ∧ t.regs.r8.toBitVec.toNat = x.vs.length ∧ t.regs.r9.toBitVec.toNat = x.d ∧
    BufOK LiveE σ.store x.buf x.vs ∧ σ.store.lsLen? x.us = some x.cv.lps.length ∧ x.mI + 1 ≤ x.vs.length ∧
    x.c = x.cv.name ∧ (σ.store.decodeE x.cv.type).isSome ∧ (∀ rl ∈ x.rules, IsName σ.store rl.ctor) ∧
    IsName σ.store x.cv.name ∧ ∀ rl ∈ x.rules, FireLive σ.store rl.fire

/-! ## The answer of the major's functions -/

/-! ## The caller's facts about the image -/

section Facts

variable [XHost] (W : KView)

/-- The recursor's CREC as `env_find` returned it. -/
def IRA.xi (x : IRA) (xi : KImg (KView.withEnv W)) : Prop :=
  CRecAt xi.env (.recInfo x.cv x.mI x.rP x.isK x.rules) x.R x.base

end Facts

/-! ## The contracts -/

section LitMajor

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

end LitMajor

section Contracts

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- `iota_rec`'s signature: the argument buffer is the caller's, read only. -/
def iotaRecSig : KSig IRA (Option Handle) :=
  { regs := IRA.regs, res := resOH, xcells := fun x => BufCells x.buf x.vs, xacc := fun x => BufAcc x.buf x.vs }

/-- **`iota_rec` at rank `n`**: `iotaRecH fe e (K fe n e) d c us cv mI rP isK rules args`, `args` the buffer's
handles; `rax` = the reduct or 0. -/
def iotaRecC (n : Nat) : Contract (KArgs (KView.withEnv W) IRA) :=
  rmCX (KView.withEnv W) iotaRecSig (IRA.xi W)
    (fun x fe e => iotaRecH fe e (K fe n e) x.d x.c x.us x.cv x.mI x.rP x.isK x.rules (hs x.vs).toArray) n

end Contracts

end ConLecheX86.Prove.F7
