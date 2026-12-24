import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F7.IotaB (IsName BufOK BufCells BufAcc hs)

namespace ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

/-! ## The arguments -/

/-- `major_to_ctor(rdi R, rsi base, rdx major, rcx d)` and `prepare_major` (the same registers): the recursor's
CREC `R` with its list base; ghosts: the recursor's name `c` (the models pass it on, unused), its record, and the
environment image `en` the answer refers to. -/
structure MTA where
  R : BitVec 64
  base : BitVec 64
  m : Handle
  d : Nat
  c : Handle
  cv : CValH
  mI : Nat
  rP : Nat
  isK : Bool
  rules : List RecRuleH
  en : EnvImg

/-- The registers; the major is live, every rule's constructor is a name node (the text looks it up). -/
def MTA.regs (σ : RState) (x : MTA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.R ∧ t.regs.rsi.toBitVec = x.base ∧ t.regs.rdx.toBitVec.toNat = x.m ∧
    t.regs.rcx.toBitVec.toNat = x.d ∧ LiveE σ.store x.m ∧ ∀ rl ∈ x.rules, IsName σ.store rl.ctor

/-- `ctor_view(rdi e)`; ghost: the environment image `en` the answer refers to. -/
structure CVA where
  e : Handle
  en : EnvImg

def CVA.regs (σ : RState) (x : CVA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.e ∧ LiveE σ.store x.e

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

/-- **A `MajorViewH` in registers**, about the environment image `en`: `rax` = the expression (live); `.ctor`:
`rdx` = the constructor's CREC (its record `cvj nP nF induct`), `rcx` = its list base, and the expression's head
is the const node `cj usj`, the inductive `induct` and the constructor's level names are name nodes (`iota_rec`
looks the inductive up and makes the level parameters); `.stuck`: `rdx` = 0. -/
def MajorRes (v : MajorViewH × EnvImg) (σ' : RState) (s : MachineData) : Prop :=
  s.regs.rax.toBitVec.toNat = v.1.expr ∧ LiveE σ'.store v.1.expr ∧
    match v.1 with
    | .ctor e cj usj cvj nP nF ind =>
      CRecAt v.2 (.ctorInfo cvj nP nF ind) s.regs.rdx.toBitVec s.regs.rcx.toBitVec ∧
        (∃ h, Red.appFnS σ'.store e = some h ∧ σ'.store.viewE? h = some (.const cj usj)) ∧
        IsName σ'.store ind ∧ ∀ p ∈ cvj.lps, IsName σ'.store p
    | .stuck _ => s.regs.rdx.toBitVec = 0#64

/-- The model's value paired with the ghost image. -/
def withEn {α : Type} (en : EnvImg) (m : RM α) : RM (α × EnvImg) := (fun v => (v, en)) <$> m

theorem withEn_ok {α : Type} {en en' : EnvImg} {m : RM α} {σ σ' : RState} {v : α} :
    withEn en m σ = .ok ((v, en'), σ') ↔ m σ = .ok (v, σ') ∧ en' = en := by
  unfold withEn
  show (do let a ← m; pure (a, en)) σ = _ ↔ _
  simp only [bind, StateT.bind, Pure.pure, StateT.pure]
  cases h : m σ with
  | error e => simp [Except.bind]
  | ok p =>
    obtain ⟨a, s⟩ := p
    simp only [Except.bind, Except.pure, Except.ok.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl, rfl⟩, rfl⟩; exact ⟨⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨⟨rfl, rfl⟩, rfl⟩; exact ⟨⟨rfl, rfl⟩, rfl⟩

/-! ## The caller's facts about the image -/

section Facts

variable [XHost] (W : KView)

/-- The recursor's CREC as `env_find` returned it; the ghost image is the call's. -/
def MTA.xi (x : MTA) (xi : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) : Prop :=
  x.en = xi.env ∧ CRecAt xi.env (.recInfo x.cv x.mI x.rP x.isK x.rules) x.R x.base

/-- The ghost image is the call's. -/
def CVA.xi (x : CVA) (xi : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) : Prop := x.en = xi.env

/-- The recursor's CREC as `env_find` returned it. -/
def IRA.xi (x : IRA) (xi : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) : Prop :=
  CRecAt xi.env (.recInfo x.cv x.mI x.rP x.isK x.rules) x.R x.base

def NatSuccSlot (V : KView) : Prop :=
  ∀ fe st hs, V.hOK fe st hs → hs.length = 4096 ∧ st.decodeN (hs.getD 5 0#32).toNat = some ConLeche.natSuccName

end Facts

/-! ## The contracts -/

section LitMajor

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- **`lit_major_to_ctor` at rank `n`** (`rdi e`, `rsi d`): `litToCtorIfNatH fe eager e`, `rax` the handle (at any view:
it reads no environment record). It asks nothing of the knot: `_K` is there for the form of its neighbours. -/
def litMajorC (_K : EnvV → Nat → Bool → KnotH) (n : Nat) : Contract (KArgs V HD) :=
  rmC V { regs := HD.regs, res := resH } (fun x fe e => litToCtorIfNatHF2 fe e x.i) n

/-- **`st_mk_lparam(rdi n)`** as the iota model calls it (`paramLs`: `runW (·.mkLParam n)`, M1's intern of
`.param n`), `n` a name node; unguarded, stack need `nd`; `rax` the level handle. -/
def N1.regsName (σ : RState) (x : N1) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.v ∧ IsName σ.store x.v

def mkLParamRK (nd : Nat) : Contract (KArgs V N1) :=
  rmC V { regs := N1.regsName, res := resLv, need := nd } (fun x _ _ => Red.runW (·.mkLParam2 x.v)) fuelTop

end LitMajor

section Contracts

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- **`ctor_view`** (not on a cycle, unguarded: stack need `nd`): `ctorViewH fe e`. -/
def ctorViewK (nd : Nat) : Contract (KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) CVA) :=
  rmCX (ConLecheX86.F2.Prove.F7.KView.withEnv W) { regs := CVA.regs, res := MajorRes, need := nd } (CVA.xi W)
    (fun x fe _ => withEn x.en (ctorViewH fe x.e)) fuelTop

/-- **`major_to_ctor` at rank `n`**: `majorToCtorH fe e (K fe n e) d c isK rules major`. -/
def majorToCtorC (n : Nat) : Contract (KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) MTA) :=
  rmCX (ConLecheX86.F2.Prove.F7.KView.withEnv W) { regs := MTA.regs, res := MajorRes } (MTA.xi W)
    (fun x fe e => withEn x.en (majorToCtorHF2 fe e (K fe n e) x.d x.c x.isK x.rules x.m)) n

/-- **`prepare_major` at rank `n`**: `prepareMajorH fe e (K fe n e) d c isK rules major`. -/
def prepareMajorC (n : Nat) : Contract (KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) MTA) :=
  rmCX (ConLecheX86.F2.Prove.F7.KView.withEnv W) { regs := MTA.regs, res := MajorRes } (MTA.xi W)
    (fun x fe e => withEn x.en (prepareMajorHF2 fe e (K fe n e) x.d x.c x.isK x.rules x.m)) n

/-- `rule_body_at(rdi c, rsi cj, rdx us)`: the recursor's name, the constructor's name, a level list. -/
structure RBK where
  c : Handle
  cj : Handle
  us : Handle

def RBK.regs (σ : RState) (x : RBK) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.c ∧ t.regs.rsi.toBitVec.toNat = x.cj ∧ t.regs.rdx.toBitVec.toNat = x.us ∧
    IsName σ.store x.c ∧ IsName σ.store x.cj ∧ (σ.store.viewLs? x.us).isSome

def ruleBodyAtK (nd : Nat) : Contract (KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) RBK) :=
  rmC (ConLecheX86.F2.Prove.F7.KView.withEnv W) { regs := RBK.regs, res := resH, need := nd }
    (fun x fe _ => ruleBodyAtH fe (ruleBodyComputeF2 fe) (x.c, x.cj, x.us)) fuelTop

/-- `iota_rec`'s signature: the argument buffer is the caller's, read only. -/
def iotaRecSig : KSig IRA (Option Handle) :=
  { regs := IRA.regs, res := resOH, xcells := fun x => BufCells x.buf x.vs, xacc := fun x => BufAcc x.buf x.vs }

/-- **`iota_rec` at rank `n`**: `iotaRecH fe e (K fe n e) d c us cv mI rP isK rules args`, `args` the buffer's
handles; `rax` = the reduct or 0. -/
def iotaRecC (n : Nat) : Contract (KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) :=
  rmCX (ConLecheX86.F2.Prove.F7.KView.withEnv W) iotaRecSig (IRA.xi W)
    (fun x fe e => iotaRecHF2 fe e (K fe n e) x.d x.c x.us x.cv x.mI x.rP x.isK x.rules (hs x.vs).toArray) n

end Contracts

end ConLecheX86.F2.Prove.F7
