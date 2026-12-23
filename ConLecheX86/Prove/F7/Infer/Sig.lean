import ConLecheX86.Prove.F7.KCall
import ConLecheX86.Prove.F7.KCallX
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F7.KOut
import ConLecheX86.Prove.F7.KArm
import ConLecheX86.Prove.F7.OffCycle
import ConLecheX86.Prove.F7.EnvKView
import ConLecheX86.Prove.F7.Infer.Code
import ConLecheX86.Prove.F5.SpineC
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

def DA.regs (σ : RState) (x : DA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.a ∧ t.regs.rsi.toBitVec.toNat = x.ta ∧ t.regs.rdx.toBitVec.toNat = x.ty ∧
    t.regs.rcx.toBitVec.toNat = x.d ∧ LiveE σ.store x.a ∧ LiveE σ.store x.ta ∧ LiveE σ.store x.ty

/-- `infer_guard(rdi A, rsi us, rdx C, rcx i)`: the table's and the structure CREC's addresses, the level list,
the field index; ghost: the table `tb`. -/
structure GA where
  A : BitVec 64
  C : BitVec 64
  us : Handle
  i : Nat
  tb : ProjTableH

def GA.regs (σ : RState) (x : GA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.A ∧ t.regs.rsi.toBitVec.toNat = x.us ∧ t.regs.rdx.toBitVec = x.C ∧
    t.regs.rcx.toBitVec.toNat = x.i ∧ LiveLs σ.store x.us

/-- The environment image of a knot image at `KView.withEnv W`. -/
abbrev envOf [XHost] {W : KView} (x : KImg (KView.withEnv W)) : EnvImg := x.env

section Helpers

variable [XHost] (V : KView) (W : KView) (K : EnvV → Nat → Bool → KnotH)

def bodyM (n : Nat) (x : HFD) (fe : EnvV) (e : Bool) : RM Handle :=
  if x.f then inferBodyIOH (K fe n e) fe x.d x.i else inferBodyH (K fe n e) fe x.d x.i

/-- **`infer_body` at rank `n`** (guarded; it reads the environment: `V := KView.withEnv W`). -/
def bodyC (n : Nat) : Contract (KArgs (KView.withEnv W) HFD) :=
  rmC (KView.withEnv W) { regs := HFD.regs, res := resH } (bodyM K n) n

/-- **`infer_darg` at rank `n`** (guarded; tail jumps to the knot entries `defeq_e` / `defeq`). -/
def dargC (n : Nat) : Contract (KArgs V DA) :=
  rmC V { regs := DA.regs, res := resB } (fun x fe e => defeqArgH (K fe n e) fe x.d x.a x.ta x.ty) n

/-- **`infer_guard` at rank `n`**: `checkProjGuardH` at the table `tb` that `env_find_proj` left at `A`, entry `i`. -/
def guardC (n : Nat) : Contract (KArgs (KView.withEnv W) GA) :=
  rmCX (KView.withEnv W) { regs := GA.regs, res := resU }
    (fun g x => TableAt (envOf x) g.tb g.A g.C (envOf x).eb ∧ g.i < g.tb.numFields)
    (fun g fe e => checkProjGuardH (K fe n e) fe (g.tb.entryH g.i) g.us) n

end Helpers

/-! ## The callees off the knot cycle that several arms share (`rmC` at `fuelTop`, `need` a parameter) -/

/-- `inst_rev_range_m(rdi e, rsi top, rdx k, rcx 0)`: the range `[top - 4k, top)` of u32 handles, in memory order
`vs` (entry `j` at `top - 4 (j + 1)` is `vs[k - 1 - j]`): `instantiateRev e vs`. -/
structure RR where
  e : Handle
  top : BitVec 64
  vs : List Handle

def RR.regs (σ : RState) (x : RR) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.e ∧ t.regs.rsi.toBitVec = x.top ∧ t.regs.rdx.toBitVec.toNat = x.vs.length ∧
    t.regs.rcx.toBitVec.toNat = 0 ∧ LiveE σ.store x.e ∧ (∀ v ∈ x.vs, LiveE σ.store v) ∧
    4 * x.vs.length ≤ x.top.toNat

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

/-- `st_mk_sort(rdi u)`: `mkE (.sort u)`. -/
def mkSortK (nd : Nat) : Contract (KArgs V Handle) :=
  rmC V { regs := L1.regs, res := resH, need := nd } (fun u _ _ => mkE (.sort u)) fuelTop

/-- `st_mk_lsucc(rdi u)`: `mkL (.succ u)`. -/
def mkLSuccK (nd : Nat) : Contract (KArgs V Handle) :=
  rmC V { regs := L1.regs, res := resL, need := nd } (fun u _ _ => mkL (.succ u)) fuelTop

/-- `st_mk_limax(rdi u, rsi v)`: `mkL (.imax u v)`. -/
def mkLIMaxK (nd : Nat) : Contract (KArgs V HH) :=
  rmC V { regs := LL.regs, res := resL, need := nd } (fun x _ _ => mkL (.imax x.a x.b)) fuelTop

/-- `st_mk_pi(rdi t, rsi b)`: `mkE (.forallE t b)`. -/
def mkPiK (nd : Nat) : Contract (KArgs V HH) :=
  rmC V { regs := HH.regs, res := resH, need := nd } (fun x _ _ => mkE (.forallE x.a x.b)) fuelTop

def mkFVarI (nd : Nat) : Contract (KArgs V NH) :=
  rmC V { regs := NH.regs, res := resH, need := nd } (fun x _ _ => mkE (.fvar x.i x.h)) fuelTop

def inst1I (nd : Nat) : Contract (KArgs V HHN) :=
  rmC V { regs := HHN.regs, res := resH, need := nd } (fun x _ _ => inst1H x.e x.v x.d) fuelTop

/-- `abs1(rdi e, rsi d, rdx 0)`: M3b's `abstract1H e d`. -/
def abs1I (nd : Nat) : Contract (KArgs V HD) :=
  rmC V { regs := HD.regs0, res := resH, need := nd } (fun x _ _ => abstract1H x.i x.d) fuelTop

/-- `abs_range(rdi e, rsi d, rdx k, rcx 0)`: `abstractRangeH e d k`. -/
structure HNN where
  e : Handle
  d : Nat
  k : Nat

def HNN.regs0 (σ : RState) (x : HNN) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.e ∧ t.regs.rsi.toBitVec.toNat = x.d ∧ t.regs.rdx.toBitVec.toNat = x.k ∧
    t.regs.rcx.toBitVec.toNat = 0 ∧ LiveE σ.store x.e

def absRangeI (nd : Nat) : Contract (KArgs V HNN) :=
  rmC V { regs := HNN.regs0, res := resH, need := nd } (fun x _ _ => abstractRangeH x.e x.d x.k) fuelTop

/-- `inst_rev_range_m(rdi e, rsi top, rdx k, rcx 0)`: `instListRevH e vs` on the range (read, back unchanged). -/
def instRevI (nd : Nat) : Contract (KArgs V RR) :=
  rmC V { regs := RR.regs, res := resH, xcells := RR.cells,
          xacc := fun x => RdOK (x.top - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length), need := nd }
    (fun x _ _ => instListRevH x.e x.vs.toArray) fuelTop

/-- `inst_lparams(rdi ks, rsi vs, rdx n, ecx e)`: `instLevelParamsH ks us e` (names read in the environment's
image, levels in the arena: `rmCX` with `ILP.xi`). -/
def instLPI (nd : Nat) : Contract (KArgs (KView.withEnv W) ILP) :=
  rmCX (KView.withEnv W) { regs := ILP.regs, res := resH, need := nd } (fun x xi => ILP.xi x xi)
    (fun x _ _ => instLevelParamsH x.ks x.us x.e) fuelTop

end Callees

/-- **What the H slots infer.s reads mean** (u32 cells at `S + 8192`, slot `j` at `S + 8192 + 4 j`): `BI_N_SORRY_AX`
(slot 24) and `BI_N_EAGER_REDUCE` (slot 45) are the names the model reads from `fe.wk`; `BI_LZERO` (slot 66) is a
level node that decodes to `Level.zero`; `BI_NAT` (slot 69) and `BI_STRING` (slot 82) are what the literal arms'
tails make (`const Nat []`, `const String []`): running the tail from any state on this store answers the slot's
handle and leaves the state. -/
structure InferH (fe : EnvV) (st : Store) (hs : List (BitVec 32)) : Prop where
  sorryAx : (hs.getD 24 0).toNat = fe.wk.get .sorryAxName
  eagerReduce : (hs.getD 45 0).toNat = fe.wk.get .eagerReduceName
  lzero : st.decodeL (hs.getD 66 0).toNat = some .zero ∧ LiveL st (hs.getD 66 0).toNat
  nat : ∀ σ : RState, σ.store = st →
    (do let ni ← nameNat fe; let nil ← lsNil; mkE (.const ni nil)) σ = .ok ((hs.getD 69 0).toNat, σ)
  string : ∀ σ : RState, σ.store = st →
    (do let si ← nameString fe; let nil ← lsNil; mkE (.const si nil)) σ = .ok ((hs.getD 82 0).toNat, σ)
  liveNat : LiveE st (hs.getD 69 0).toNat
  liveString : LiveE st (hs.getD 82 0).toNat

end ConLecheX86.Prove.F7.Infer
