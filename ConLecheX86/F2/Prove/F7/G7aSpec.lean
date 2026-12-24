import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.M3a.Shared
import ConLecheX86.M3a.Iota
import ConLecheX86.M3c.Defeq
import ConLecheX86.M3c.DefeqRead
import ConLecheX86.M3c.PropPW
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

/-! ## Arguments and results -/

/-- `former_sort_loop(rdi e, rsi k, rdx d)`: a handle, a binder count, the depth. -/
structure HND where
  e : Handle
  k : Nat
  d : Nat

def HND.regs (σ : RState) (x : HND) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.e ∧ t.regs.rsi.toBitVec.toNat = x.k ∧ t.regs.rdx.toBitVec.toNat = x.d ∧
    LiveE σ.store x.e

def resOL (v : Option Handle) (σ' : RState) (s : MachineData) : Prop :=
  match v with
  | none => s.regs.rax.toBitVec.toNat = 0
  | some h => s.regs.rax.toBitVec.toNat = h ∧ (σ'.store.decodeL h).isSome

/-- `prop_pw(rdi e)`: one expression handle. -/
structure HE where
  e : Handle

def HE.regs (σ : RState) (x : HE) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.e ∧ LiveE σ.store x.e

def pwCode : Option PropWhen → Nat
  | none => 0
  | some pw => if pw.isProp then 2 else 1

def resPW (v : Option PropWhen) (_ : RState) (s : MachineData) : Prop := s.regs.rax.toBitVec.toNat = pwCode v

/-- `major_is_proof(rdi m, rsi R, rdx base, rcx d)`: the major `m`, the recursor's CREC `R` with its list base,
the depth; ghost: the recursor's decoded record (its rules are the model's `rules`). -/
structure MIP where
  m : Handle
  R : BitVec 64
  base : BitVec 64
  d : Nat
  cv : CValH
  mI : Nat
  rP : Nat
  isK : Bool
  rules : List RecRuleH

def MIP.regs (σ : RState) (x : MIP) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.m ∧ t.regs.rsi.toBitVec = x.R ∧ t.regs.rdx.toBitVec = x.base ∧
    t.regs.rcx.toBitVec.toNat = x.d ∧ LiveE σ.store x.m ∧ CNames σ.store (.recInfo x.cv x.mI x.rP x.isK x.rules)

/-- `former_never_zero(rdi C, rsi base, rdx vs, rcx nv)`: the inductive's CREC `C` with its list base, the `nv`
level handles `usL` at `vs` (KWalk's `KLoc`: a caller's buffer for
`iota_case_at`'s call, an L_LIST's payload in the arena, or an environment area); ghost: the inductive's decoded record. -/
structure FNZB where
  C : BitVec 64
  base : BitVec 64
  vs : KLoc
  usL : List Handle
  cvT : CValH
  caps : IndCapsH
  /-- the depth of the question, as the register holds it -/
  D : BitVec 64

def FNZB.regs (σ : RState) (x : FNZB) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.C ∧ t.regs.rsi.toBitVec = x.base ∧ t.regs.rdx.toBitVec = x.vs.addr t.regs.r15.toBitVec ∧
    t.regs.rcx.toBitVec.toNat = x.usL.length ∧ (∀ v ∈ x.usL, (σ.store.decodeL v).isSome) ∧
    LiveE σ.store x.cvT.type ∧ t.regs.r8.toBitVec = x.D

/-- The caller's cells of `vs` (a buffer's; none for a list in the image). -/
def FNZB.xcells (x : FNZB) : SepProp := x.vs.cells

/-- Their access facts. -/
def FNZB.xacc [XHost] (x : FNZB) : Prop := x.vs.acc

/-! ## The caller's facts about the image (`rmCX`'s `xi`) -/

section Facts

variable [XHost] (W : KView)

/-- `major_is_proof`'s `R`: the recursor's CREC as `env_find` returned it. -/
def MIP.xi (x : MIP) (xi : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) : Prop :=
  CRecAt xi.env (.recInfo x.cv x.mI x.rP x.isK x.rules) x.R x.base

/-- `former_never_zero`'s `C` and its `vs`: the `nv` handles `usL` lie at `vs`. -/
def FNZB.xi (x : FNZB) (xi : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) : Prop :=
  CRecAt xi.env (.indInfo x.cvT x.caps) x.C x.base ∧ ConLecheX86.F2.Prove.F7.KLoc.Holds xi.img xi.env x.usL.length x.usL x.vs

end Facts

def ULExtra (st : Store) (fe : EnvV) : Prop :=
  (∀ T tb, fe.findTableV st T = some tb → IsNameN st tb.ctor) ∧
    (∀ n c, fe.findV st n = some c → (st.decodeE c.cv.type).isSome)

def ULExtraOK [XHost] (W : KView) : Prop :=
  ∀ fe st img e, (ConLecheX86.F2.Prove.F7.KView.withEnv W).envOK fe st img e → ULExtra st fe

theorem ULExtraOK.of_envOKW [XHost] (W : KView) : ULExtraOK W := fun _ _ _ _ h => ⟨h.tctors, h.types⟩

/-! ## The contracts -/

section Contracts

variable [XHost] (V : KView) (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- **`is_prop_type` at rank `n`**: `isPropTypeH fe e (K fe n e) d T` (con-leche `isPropTypeI`). -/
def isPropC (n : Nat) : Contract (KArgs V HD) :=
  rmC V { regs := HD.regs, res := resB } (fun x fe e => isPropTypeHF2 fe e (K fe n e) x.d x.i) n

/-- **`former_sort_loop` at rank `n`**: `formerSortLoopH (K fe n e) d k e` (con-leche `formerSortLoopI`), a level
handle or 0. -/
def formerSortLoopC (n : Nat) : Contract (KArgs V HND) :=
  rmC V { regs := HND.regs, res := resOL } (fun x fe e => formerSortLoopHF2 (K fe n e) x.d x.k x.e) n

/-- **`unit_like_loop` at rank `n` and model fuel `f`** (the bound `min n f`: `S_FUEL ≤ n` and `S_FUEL ≤ f`). -/
def unitLikeLoopC (n f : Nat) : Contract (KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HD) :=
  rmC (ConLecheX86.F2.Prove.F7.KView.withEnv W) { regs := HD.regs, res := resB }
    (fun x fe e => unitLikeLoopHF2 fe e (K fe n e) f x.d x.i) (min n f)

/-- **`unit_like_struct` at rank `n`, the field test the loop at model fuel `f`** (its one caller's pass: `f` is
the fuel left after the pass's decrement). -/
def unitLikeStructC (n f : Nat) : Contract (KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HD) :=
  rmC (ConLecheX86.F2.Prove.F7.KView.withEnv W) { regs := HD.regs, res := resB }
    (fun x fe e => unitLikeStructHF2 fe e (K fe n e) (unitLikeLoopHF2 fe e (K fe n e) f) x.d x.i) (min n f)

abbrev structUnitCertC (n : Nat) : Contract (KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) :=
  armC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K M3c.structUnitCertHF2 n

def majorIsProofC (n : Nat) : Contract (KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) MIP) :=
  rmCX (ConLecheX86.F2.Prove.F7.KView.withEnv W) { regs := MIP.regs, res := resB } (MIP.xi W)
    (fun x fe e => majorIsProofHF2 fe e (K fe n e) x.d x.rules x.m) n

def formerNeverZeroC (n : Nat) : Contract (KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) FNZB) :=
  rmCX (ConLecheX86.F2.Prove.F7.KView.withEnv W) { regs := FNZB.regs, res := resB, xcells := FNZB.xcells, xacc := FNZB.xacc } (FNZB.xi W)
    (fun x fe e => formerNeverZeroHF2 fe e (K fe n e) x.D.toNat x.cvT x.caps x.usL) n

/-- **`prop_pw`** (off the knot cycle: no guard; stated at `fuelTop`, `rmC.meets_of_le` lowers it to any rank):
`M3c.proofPWLH fe e` coded 0/1/2; `nd` its
stack need below `rsp` (its frames and its callees'). Stated at `KView.withEnv W` (it reads CREC words). -/
def propPwC (nd : Nat) : Contract (KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HE) :=
  rmC (ConLecheX86.F2.Prove.F7.KView.withEnv W) { regs := HE.regs, res := resPW, need := nd } (fun x fe _ => M3c.proofPWLHF2 fe x.e) fuelTop

end Contracts

end ConLecheX86.F2.Prove.F7
