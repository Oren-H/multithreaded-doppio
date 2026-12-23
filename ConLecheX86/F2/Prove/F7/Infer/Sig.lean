import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Model2.U5
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.Prove.F7.Infer.Code
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.M3b.Infer
import ConLecheX86.M3b.ProjGuard
import X86WP.Loop.Tactic
import X86WP.Heap.Narrow
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.Infer.Sig

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.Infer
noncomputable section
open_if_ns ConLecheX86.Prove.F7.Infer
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer

open ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

/-! ## Small register forms -/

/-! ## The three helpers on the knot cycle -/

/-- The environment image of a knot image at `KView.withEnv W`. -/
abbrev envOf [XHost] {W : KView} (x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) : EnvImg := x.env

section Helpers

variable [XHost] (V : KView) (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH)

def bodyM (n : Nat) (x : HFD) (fe : EnvV) (e : Bool) : RM Handle :=
  if x.f then inferBodyIOHF2 (K fe n e) fe x.d x.i else inferBodyWHF2 L e (K fe n e) fe x.d x.i

omit [XHost] in
/-- At every node but an application and a let the full body is models' strict body `inferBodySHF2`. -/
theorem bodyM_other {L : Lim2} {K : EnvV → Nat → Bool → KnotH} {n : Nat} {x : HFD} {fe : EnvV} {e : Bool}
    {σ : RState} {v : NodeE} (hv : σ.store.viewE? x.i = some v) (hn : tagOf (.e v) ≠ 5)
    (hn8 : tagOf (.e v) ≠ 8 := by simp [tagOf]) :
    bodyM L K n x fe e σ =
      (if x.f then inferBodyIOHF2 (K fe n e) fe x.d x.i else inferBodySHF2 (K fe n e) fe x.d x.i) σ := by
  unfold bodyM
  cases x.f
  · simp only [Bool.false_eq_true, ↓reduceIte]
    delta inferBodyWHF2
    rw [show ∀ f : NodeE → RM Handle, (viewE x.i >>= f) σ = f v σ from fun f =>
      ConLecheX86.Prove.F7.RM.bind_ok (ConLecheX86.Link.viewE_ok.mpr ⟨hv, rfl⟩)]
    cases v
    case app => exact absurd rfl hn
    case letE => exact absurd rfl hn8
    all_goals rfl
  · rfl

omit [XHost] in
/-- At a let the full body is the nest `inferLetHF2`. -/
theorem bodyM_let {L : Lim2} {K : EnvV → Nat → Bool → KnotH} {n : Nat} {x : HFD} {fe : EnvV} {e : Bool}
    {σ : RState} {ty v b : Handle} (hf : x.f = false) (hv : σ.store.viewE? x.i = some (.letE ty v b)) :
    bodyM L K n x fe e σ = inferLetHF2 (K fe n e) x.d ty v b σ := by
  unfold bodyM
  rw [hf]
  simp only [Bool.false_eq_true, ↓reduceIte]
  delta inferBodyWHF2
  rw [show ∀ f : NodeE → RM Handle, (viewE x.i >>= f) σ = f (.letE ty v b) σ from fun f =>
    ConLecheX86.Prove.F7.RM.bind_ok (ConLecheX86.Link.viewE_ok.mpr ⟨hv, rfl⟩)]

/-- **`infer_body` at rank `n`** (guarded; it reads the environment: `V := KView.withEnv W`). -/
def bodyC (n : Nat) : Contract (KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) :=
  rmC (ConLecheX86.F2.Prove.F7.KView.withEnv W) { regs := HFD.regs, res := resH } (bodyM L K n) n

/-- The record `DA`'s registers in `infer_darg`'s order: `defeq`'s three arguments `(ta, ty, d)` in `rdi`, `rsi`,
`rdx`, the argument `a` in `rcx`; the three handles live. -/
def DA.regsD (σ : ConLecheX86.Model.RState) (x : ConLecheX86.Prove.F7.Infer.DA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.ta ∧ t.regs.rsi.toBitVec.toNat = x.ty ∧ t.regs.rdx.toBitVec.toNat = x.d ∧
    t.regs.rcx.toBitVec.toNat = x.a ∧ LiveE σ.store x.a ∧ LiveE σ.store x.ta ∧ LiveE σ.store x.ty

/-- **`infer_darg` at rank `n`** (tail jumps to the knot entries `defeq_e` / `defeq`). -/
def dargC (n : Nat) : Contract (KArgs V ConLecheX86.Prove.F7.Infer.DA) :=
  rmC V { regs := DA.regsD, res := resB } (fun x fe e => defeqArgH (K fe n e) fe x.d x.a x.ta x.ty) n

/-- **`infer_guard` at rank `n`**: `checkProjGuardH` at the table `tb` that `env_find_proj` left at `A`, entry `i`. -/
def guardC (n : Nat) : Contract (KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) ConLecheX86.Prove.F7.Infer.GA) :=
  rmCX (ConLecheX86.F2.Prove.F7.KView.withEnv W) { regs := ConLecheX86.Prove.F7.Infer.GA.regs, res := ConLecheX86.Prove.F7.Infer.resU }
    (fun g x => TableAt (envOf x) g.tb g.A g.C (envOf x).eb ∧ g.i < g.tb.numFields)
    (fun g fe e => checkProjGuardHF2 (K fe n e) fe (g.tb.entryH g.i) g.us) n

end Helpers

/-! ## The callees off the knot cycle that several arms share (`rmC` at `fuelTop`, `need` a parameter) -/

def ILP.regs (σ : ConLecheX86.Model.RState) (x : ConLecheX86.Prove.F7.Infer.ILP) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.kp ∧ t.regs.rsi.toBitVec = t.regs.r15.toBitVec + BitVec.ofNat 64 (4 * x.us + 16) ∧
    t.regs.rdx.toBitVec.toNat = x.n ∧ t.regs.rcx.toBitVec.toNat = x.e ∧
    ConLecheX86.Prove.F7.LiveE σ.store x.e ∧
    ∃ usL, σ.store.viewLs? x.us = some usL ∧ x.n = min x.ks.length usL.length

def ILP.xi [XHost] {W : KView} (x : ConLecheX86.Prove.F7.Infer.ILP) (xi : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) : Prop :=
  ∃ off, (x.kp = (envOf xi).eb + BitVec.ofNat 64 (8 * off + 4) ∧ ListAt (envOf xi).ews (envOf xi).et off x.ks) ∨
    (x.kp = (envOf xi).rb + BitVec.ofNat 64 (8 * off + 4) ∧ ListAt (envOf xi).rws (envOf xi).rt off x.ks)

section Callees

variable [XHost] (V : KView) (W : KView)

/-- `st_mk_sort(rdi u)`: `mkE (.sort u)`. -/
def mkSortK (nd : Nat) : Contract (KArgs V Handle) :=
  rmC V { regs := ConLecheX86.Prove.F7.Infer.L1.regs, res := resH, need := nd } (fun u _ _ => mkEF2 (.sort u)) fuelTop

/-- `st_mk_lsucc(rdi u)`: `mkL (.succ u)`. -/
def mkLSuccK (nd : Nat) : Contract (KArgs V Handle) :=
  rmC V { regs := ConLecheX86.Prove.F7.Infer.L1.regs, res := ConLecheX86.Prove.F7.Infer.resL, need := nd } (fun u _ _ => mkLF2 (.succ u)) fuelTop

/-- `st_mk_limax(rdi u, rsi v)`: `mkL (.imax u v)`. -/
def mkLIMaxK (nd : Nat) : Contract (KArgs V HH) :=
  rmC V { regs := ConLecheX86.Prove.F7.Infer.LL.regs, res := ConLecheX86.Prove.F7.Infer.resL, need := nd } (fun x _ _ => mkLF2 (.imax x.a x.b)) fuelTop

/-- `st_mk_pi(rdi t, rsi b)`: `mkE (.forallE t b)`. -/
def mkPiK (nd : Nat) : Contract (KArgs V HH) :=
  rmC V { regs := HH.regs, res := resH, need := nd } (fun x _ _ => mkEF2 (.forallE x.a x.b)) fuelTop

def mkFVarI (nd : Nat) : Contract (KArgs V NH) :=
  rmC V { regs := NH.regs, res := resH, need := nd } (fun x _ _ => mkEF2 (.fvar x.i x.h)) fuelTop

def inst1I (nd : Nat) : Contract (KArgs V HHN) :=
  rmC V { regs := HHN.regs, res := resH, need := nd } (fun x _ _ => inst1HF2 x.e x.v x.d) fuelTop

/-- `abs1(rdi e, rsi d, rdx 0)`: M3b's `abstract1H e d`. -/
def abs1I (nd : Nat) : Contract (KArgs V HD) :=
  rmC V { regs := HD.regs0, res := resH, need := nd } (fun x _ _ => abstract1HF2 x.i x.d) fuelTop

def absRangeI (nd : Nat) : Contract (KArgs V ConLecheX86.Prove.F7.Infer.HNN) :=
  rmC V { regs := ConLecheX86.Prove.F7.Infer.HNN.regs0, res := resH, need := nd } (fun x _ _ => abstractRangeHF2 x.e x.d x.k) fuelTop

/-- `inst_rev_range_m(rdi e, rsi top, rdx k, rcx 0)`: `instListRevH e vs` on the range (read, back unchanged). -/
def instRevI (nd : Nat) : Contract (KArgs V ConLecheX86.Prove.F7.Infer.RR) :=
  rmC V { regs := ConLecheX86.Prove.F7.Infer.RR.regs, res := resH, xcells := ConLecheX86.Prove.F7.Infer.RR.cells,
          xacc := fun x => RdOK (x.top - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length), need := nd }
    (fun x _ _ => instListRevHF2 x.e x.vs.toArray) fuelTop

/-- `inst_lparams(rdi ks, rsi vs, rdx n, ecx e)`: `instLevelParamsH ks us e` (names read in the environment's
image, levels in the arena: `rmCX` with `ILP.xi`). -/
def instLPI (nd : Nat) : Contract (KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) ConLecheX86.Prove.F7.Infer.ILP) :=
  rmCX (ConLecheX86.F2.Prove.F7.KView.withEnv W) { regs := ConLecheX86.F2.Prove.F7.Infer.ILP.regs, res := resH, need := nd } (fun x xi => ILP.xi x xi)
    (fun x _ _ => instLevelParamsHF2 x.ks x.us x.e) fuelTop

end Callees

/-- **What the H slots infer.s reads mean** (u32 cells at `S + 8192`, slot `j` at `S + 8192 + 4 j`): `BI_N_SORRY_AX`
(slot 24) and `BI_N_EAGER_REDUCE` (slot 45) are the names the model reads from `fe.wk`; `BI_LZERO` (slot 66) is a
level node that decodes to `Level.zero`; `BI_NAT` (slot 69) and `BI_STRING` (slot 82) are what the literal arms'
tails make (`const Nat []`, `const String []`): running the tail from any state on this store answers the slot's
handle and leaves the state. -/
structure InferH (fe : EnvV) (st : Store) (hs : List (BitVec 32)) : Prop where
  sorryAx : (hs.getD 24 0).toNat = fe.wk.get .sorryAxName
  eagerReduce : (hs.getD 45 0).toNat = fe.wk.get .eagerReduceName
  lzero : st.decodeL (hs.getD 66 0).toNat = some .zero ∧ ConLecheX86.Prove.F7.Infer.LiveL st (hs.getD 66 0).toNat
  nat : ∀ σ : RState, σ.store = st →
    (do let ni ← nameNat fe; let nil ← lsNilF2; mkEF2 (.const ni nil)) σ = .ok ((hs.getD 69 0).toNat, σ)
  string : ∀ σ : RState, σ.store = st →
    (do let si ← nameString fe; let nil ← lsNilF2; mkEF2 (.const si nil)) σ = .ok ((hs.getD 82 0).toNat, σ)
  liveNat : LiveE st (hs.getD 69 0).toNat
  liveString : LiveE st (hs.getD 82 0).toNat

end
end ConLecheX86.F2.Prove.F7.Infer
