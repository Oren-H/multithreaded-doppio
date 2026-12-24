import ConLecheX86.Prove.F7.KCall
import ConLecheX86.Prove.F7.KCallX
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F7.KOut
import ConLecheX86.Prove.F7.KArm
import ConLecheX86.Prove.F7.OffCycle
import ConLecheX86.Prove.F7.EnvKView
import ConLecheX86.Prove.Store.Acc
import ConLecheX86.M3a.RedBase
import X86WP.Heap.Store
import X86WP.Mech.Contract
import ConLecheX86.Prove.Env.Contracts
import ConLecheX86.M3b.Infer
import ConLecheX86.M3b.ProjGuard
import X86WP.Loop.Tactic
import X86WP.Heap.Narrow
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env

namespace ConLecheX86.Prove.F7.Infer

open ConLecheX86.Prove.F7

/-! ## Small register forms -/

/-- A live level node (`viewL?`). -/
def LiveL (st : Store) (h : Handle) : Prop := (st.viewL? h).isSome

/-- A live level-list node (`viewLs?`). -/
def LiveLs (st : Store) (h : Handle) : Prop := (st.viewLs? h).isSome

def resL (v : Handle) (σ' : RState) (s : MachineData) : Prop :=
  s.regs.rax.toBitVec.toNat = v ∧ LiveL σ'.store v

/-- A unit answer: nothing is promised of the registers. -/
def resU (_ : Unit) (_ : RState) (_ : MachineData) : Prop := True

/-- One level handle (`rdi`). -/
def L1.regs (σ : RState) (u : Handle) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = u ∧ LiveL σ.store u

/-- Two level handles (`rdi`, `rsi`). -/
def LL.regs (σ : RState) (x : HH) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.a ∧ t.regs.rsi.toBitVec.toNat = x.b ∧ LiveL σ.store x.a ∧ LiveL σ.store x.b

/-- One expression handle (`rdi`). -/
def E1.regs (σ : RState) (h : Handle) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = h ∧ LiveE σ.store h

/-! ## The three helpers on the knot cycle -/

/-- `infer_darg(rdi a, rsi ta, rdx ty, rcx d)`: the argument, its type, the domain, the depth. -/
structure DA where
  a : Handle
  ta : Handle
  ty : Handle
  d : Nat

/-- The environment image of a knot image at `KView.withEnv W`. -/
abbrev envOf [XHost] {W : KView} (x : KImg (KView.withEnv W)) : EnvImg := x.env

section Helpers

variable [XHost] (V : KView) (W : KView) (K : EnvV → Nat → Bool → KnotH)

def bodyM (n : Nat) (x : HFD) (fe : EnvV) (e : Bool) : RM Handle :=
  if x.f then inferBodyIOH (K fe n e) fe x.d x.i else inferBodyH (K fe n e) fe x.d x.i

end Helpers

/-! ## The callees off the knot cycle that several arms share (`rmC` at `fuelTop`, `need` a parameter) -/

/-- `inst_rev_range_m(rdi e, rsi top, rdx k, rcx 0)`: the range `[top - 4k, top)` of u32 handles, in memory order
`vs` (entry `j` at `top - 4 (j + 1)` is `vs[k - 1 - j]`): `instantiateRev e vs`. -/
structure RR where
  e : Handle
  top : BitVec 64
  vs : List Handle

/-- The range's cells: the u32 handles from `top - 4k` up. -/
def RR.cells (x : RR) : SepProp :=
  X86WP.Heap.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.vs.length)) (x.vs.map (BitVec.ofNat 32))

/-- `inst_lparams(rdi ks, rsi vs, rdx n, ecx e)`: `ks` the u32 parameter names after the count of a CREC's `lps`
list (in ENV or in the overlay's record area), `vs` the level handles of the list node `us` (its word 2 on), `n` the
smaller of the two counts, `e` an expression handle: `instLevelParamsH ks us e`. -/
structure ILP where
  kp : BitVec 64
  ks : List Handle
  us : Handle
  n : Nat
  e : Handle

def ILP.regs (σ : RState) (x : ILP) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.kp ∧ t.regs.rsi.toBitVec = t.regs.r15.toBitVec + BitVec.ofNat 64 (8 * x.us + 16) ∧
    t.regs.rdx.toBitVec.toNat = x.n ∧ t.regs.rcx.toBitVec.toNat = x.e ∧ LiveE σ.store x.e ∧
    ∃ usL, σ.store.viewLs? x.us = some usL ∧ x.n = min x.ks.length usL.length

def ILP.xi [XHost] {W : KView} (x : ILP) (xi : KImg (KView.withEnv W)) : Prop :=
  ∃ off, (x.kp = (envOf xi).eb + BitVec.ofNat 64 (8 * off + 4) ∧ ListAt (envOf xi).ews (envOf xi).et off x.ks) ∨
    (x.kp = (envOf xi).rb + BitVec.ofNat 64 (8 * off + 4) ∧ ListAt (envOf xi).rws (envOf xi).rt off x.ks)

section Callees

variable [XHost] (V : KView) (W : KView)

end Callees

end ConLecheX86.Prove.F7.Infer
