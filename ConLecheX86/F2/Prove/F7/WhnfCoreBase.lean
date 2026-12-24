import ConLecheX86.F2.Prove.F7.KeyNoVar
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.WhnfCoreCode
import ConLecheX86.F2.Prove.F7.WhnfCoreModel
import ConLecheX86.Prove.Store.WordsAt
import X86WP.Loop.Tactic
import X86WP.Heap.Narrow
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.Hand.Prove.Walk.LbrApp
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.WhnfCoreBase

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLeche
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

open ConLecheX86.Hand.Model.ProjLazy
open ConLecheX86.Link.Head (whnfCoreLoopWF2 whnfCoreStepWF2 wmProjHF2 wmPm WmFns)

namespace ConLecheX86.F2.Prove.F7.WhnfCore
open_if_ns ConLecheX86.Prove.F7.WhnfCore
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.WhnfCore

open ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

/-! ## The callees' signatures -/

/-- The caller's fact about the image: the CREC at `R` (list base `base`) is the recursor's record. -/
def IR.xi [XHost] (W : KView) (x : ConLecheX86.Prove.F7.WhnfCore.IR) (xi : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) : Prop :=
  CRecAt xi.env (.recInfo x.cv x.mI x.rP x.isK x.rules) x.R x.base

section Forms

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (L : Lim2)

/-- `kr_wcore_get` in the knot form at `fuelTop`: the whnfCore slot's probe (`whnfCoreLookupH e false`). -/
def wgetC (ng : Nat) : Contract (KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) Handle) :=
  rmC (ConLecheX86.F2.Prove.F7.KView.withEnv W) { regs := ConLecheX86.F2.Prove.F7.keyRegsN, res := ConLecheX86.Prove.F7.resOH, need := ng }
    (fun h fe e => probeU fe e .whnfCore h) fuelTop

/-- `kr_wcore_put` in the knot form at `fuelTop`: the whnfCore slot's put (`putUM`: `kr_fresh` and the policy). -/
def wputC (np : Nat) : Contract (KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) ConLecheX86.Prove.F7.WhnfCore.HV) :=
  rmC (ConLecheX86.F2.Prove.F7.KView.withEnv W) { regs := ConLecheX86.F2.Prove.F7.putRegsN, res := fun _ _ _ => True, need := np }
    (fun p fe e => putUMF2 L fe e .whnfCore p.h p.v) fuelTop

/-- `mk_app_n` in the knot form at `fuelTop`: `Red.mkAppRange f args i j`. -/
def mkAppNK (nm : Nat) : Contract (KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) ConLecheX86.Prove.F7.WhnfCore.MA) :=
  rmC (ConLecheX86.F2.Prove.F7.KView.withEnv W) { regs := ConLecheX86.Prove.F7.WhnfCore.MA.regs, res := resH, xcells := ConLecheX86.Prove.F7.WhnfCore.MA.xcells, xacc := ConLecheX86.Prove.F7.WhnfCore.MA.xacc, need := nm }
    (fun x _ _ => Red.mkAppRangeF2 x.f x.args x.i x.j) fuelTop

/-- `reduce_proj` at rank `f`: `reduceProjCoreH`. It asks nothing of the knot: `_K` is there for the form of its
neighbours. -/
def rpC (_K : EnvV → Nat → Bool → KnotH) (nr f : Nat) : Contract (KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) ConLecheX86.Prove.F7.WhnfCore.RP) :=
  rmC (ConLecheX86.F2.Prove.F7.KView.withEnv W) { regs := ConLecheX86.Prove.F7.WhnfCore.RP.regs, res := ConLecheX86.Prove.F7.resOH, need := nr }
    (fun x fe _ => reduceProjCoreHF2 fe x.sn x.i x.c) f

def irC (ni f : Nat) : Contract (KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) ConLecheX86.Prove.F7.WhnfCore.IR) :=
  rmCX (ConLecheX86.F2.Prove.F7.KView.withEnv W)
    { regs := ConLecheX86.Prove.F7.WhnfCore.IR.regs, res := ConLecheX86.Prove.F7.resOH, xcells := ConLecheX86.Prove.F7.WhnfCore.IR.xcells, xacc := ConLecheX86.Prove.F7.WhnfCore.IR.xacc, need := ni } (IR.xi W)
    (fun x fe e => iotaRecHF2 fe e (K fe f e) x.d x.cv.name x.us x.cv x.mI x.rP x.isK x.rules x.args) f

end Forms

/-! ## The frame -/

/-- **The word of the count** at `fb + 80`: in the cheap mode the counted steps made since the head machine was asked, `4 - r` where `r` of them are left; the full mode does not
use it. -/
def CntC (r : Nat) (c : Bool) (b : BitVec 64) : SepProp :=
  if c = true then ⌜1 ≤ r ∧ r ≤ 4⌝ ∗ ((b + 80#64) ↦₆₄ BitVec.ofNat 64 (4 - r)) else memRegion (b + 80#64) 8

theorem cnt_region (r : Nat) (c : Bool) (b : BitVec 64) : CntC r c b ⊢ memRegion (b + 80#64) 8 := by
  unfold CntC
  cases c
  · exact Entails.refl _
  · exact pure_elim fun _ => pointsTo64_memRegion _ _

/-- The count at the start. -/
theorem cnt_start (c : Bool) (b : BitVec 64) : ((b + 80#64) ↦₆₄ 0#64) ⊢ CntC 4 c b := by
  unfold CntC
  cases c
  · exact pointsTo64_memRegion _ _
  · exact Entails.pure_right ⟨by decide, by decide⟩ (Entails.refl _)

/-- The word in the cheap mode. -/
theorem cnt_cheap (r : Nat) (b : BitVec 64) : CntC r true b = (⌜1 ≤ r ∧ r ≤ 4⌝ ∗ ((b + 80#64) ↦₆₄ BitVec.ofNat 64 (4 - r))) := rfl

def Fr (r : Nat) (ra : Int64) (t : MachineData) (d : Nat) (c : Bool) (l : ConLecheX86.Prove.F7.WhnfCore.Loc) (P : List Handle) : SepProp :=
  ConLecheX86.Prove.F7.WhnfCore.Saved ra t ∗ (ConLecheX86.Prove.F7.WhnfCore.fb t ↦₆₄ BitVec.ofNat 64 d) ∗
    ((ConLecheX86.Prove.F7.WhnfCore.fb t + 8#64) ↦₆₄ BitVec.ofNat 64 c.toNat) ∗ ConLecheX86.Prove.F7.WhnfCore.LocCells (ConLecheX86.Prove.F7.WhnfCore.fb t) l ∗
    CntC r c (ConLecheX86.Prove.F7.WhnfCore.fb t) ∗ ConLecheX86.Prove.F7.WhnfCore.PendAt (ConLecheX86.Prove.F7.WhnfCore.pk t P) P
/-! ## The model after each cut -/

section Model

variable (L : WcL) (fe : EnvV) (e : Bool) (k : KnotH) (d : Nat) (c : Bool)

/-- The run of a β peel to its end, then the loop. -/
noncomputable def peelRest (m : Nat) (P : List Handle) (cur t : Handle) (args : Array Handle) (i : Nat) : RM Handle := do
  let st ← betaPeelHF2 cur t 0 args i
  contK L fe e k d c m P cur true st

/-- The run of the spine `args` against a non-λ head normal form `v`, then the loop. -/
noncomputable def nlRest (m : Nat) (P : List Handle) (cur v : Handle) (args : Array Handle) : RM Handle := do
  let st ← whnfAppHF2 fe e k d cur v args 0
  contK L fe e k d c m P cur true st

end Model

/-! ## The values of a closed application -/

/-- The arguments `ws` of a closed term `cur` are closed. -/
def ShutL (st : Store) (cur : Handle) (ws : List (BitVec 32)) : Prop := st.lbr cur = 0 → ∀ v ∈ ws, st.lbr v.toNat = 0

theorem args_shut {st : Store} (hwf : st.WF) : ∀ (cur : Handle) (acc args : List Handle), Red.appArgsAccS st cur acc = some args → st.lbr cur = 0 →
    (∀ v ∈ acc, st.lbr v = 0) → ∀ v ∈ args, st.lbr v = 0 := by
  intro cur
  induction cur using Nat.strongRecOn with
  | _ cur ih =>
    intro acc args h h0 ha
    rw [Red.appArgsAccS] at h
    split at h
    · rename_i f a hv
      have hm := ConLecheX86.Hand.Prove.Walk.LbrApp.lbr_app hwf hv
      rw [h0] at hm
      split at h
      · rename_i hlt
        exact ih f hlt (a :: acc) args h (by lia) (fun v hv' => by
          rcases List.mem_cons.mp hv' with rfl | hv'
          · lia
          · exact ha v hv')
      · cases h
    · cases h; exact ha
    · cases h

/-- **The arguments as the buffer holds them.** -/
theorem shut_args {st : Store} (hwf : st.WF) {cur : Handle} {args : List Handle} (h : Red.appArgsAccS st cur [] = some args) (h32 : ∀ v ∈ args, v < 2 ^ 32) :
    ShutL st cur (args.map (BitVec.ofNat 32)) := by
  intro h0 v hv
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h32 a ha)]
  exact args_shut hwf cur [] args h h0 (fun _ h => absurd h (List.not_mem_nil)) a ha

/-! ## The cuts -/

inductive Cut (V : KView) where
  | entry
  | loop (σ : RState) (x : KImg V) (φ m : Nat) (P : List Handle) (cur : Handle)
  | app (σ : RState) (x : KImg V) (φ m : Nat) (P : List Handle) (cur : Handle)
  /-- `whnf_core__ns`: the head `h` is not stuck; `k` the spine's length. -/
  | ns (σ : RState) (x : KImg V) (φ m : Nat) (P : List Handle) (cur : Handle) (k h : Nat)
  /-- `whnf_core__peel`: buffer A holds `ws` (the spine's arguments), `t` the λ body after `i` binders. -/
  | peel (σ : RState) (x : KImg V) (φ m : Nat) (P : List Handle) (cur : Handle) (ws : List (BitVec 32))
      (t i : Nat)
  /-- `whnf_core__peel_l`: the peel loop's head after its first tests: as at `peel`, with `i < |ws|` and `t` a λ. -/
  | peel_l (σ : RState) (x : KImg V) (φ m : Nat) (P : List Handle) (cur : Handle) (ws : List (BitVec 32))
      (t i : Nat)
  /-- `whnf_core__peel_end`: the peel's end: as at `peel`, with `i = |ws|` or `t` not a λ. -/
  | pend (σ : RState) (x : KImg V) (φ m : Nat) (P : List Handle) (cur : Handle) (ws : List (BitVec 32))
      (t i : Nat)
  /-- `whnf_core__nl`: `v` the head's head normal form (not a λ), buffer A holds `ws`. -/
  | nl (σ : RState) (x : KImg V) (φ m : Nat) (P : List Handle) (cur : Handle) (ws : List (BitVec 32)) (v : Nat)
  /-- `whnf_core__cont_key`: the step continues with `r` (`eax`). -/
  | contk (σ : RState) (x : KImg V) (φ m : Nat) (P : List Handle) (cur r : Handle)
  /-- `whnf_core__done_key`: an application's step is done with `r` (`eax`). -/
  | donek (σ : RState) (x : KImg V) (φ : Nat) (P : List Handle) (cur r : Handle)
  /-- `whnf_core__done_push`: full mode, `cur` is pushed and the answer is `r` (`r13`). -/
  | donep (σ : RState) (x : KImg V) (φ : Nat) (P : List Handle) (cur r : Handle)
  | proj (σ : RState) (x : KImg V) (φ m : Nat) (P : List Handle) (cur : Handle)
  | lett (σ : RState) (x : KImg V) (φ m : Nat) (P : List Handle) (cur : Handle)
  /-- `whnf_core__finish`: the answer `r` (`r13`), the keys `P` to store. -/
  | finish (σ : RState) (x : KImg V) (φ : Nat) (P : List Handle) (r : Handle)
  /-- `whnf_core__store`: the keys `P` (not empty) still to store, the newest at `rsp`. -/
  | store (σ : RState) (x : KImg V) (φ : Nat) (P : List Handle) (r : Handle)

/-- The rank of a cut inside an iteration (the measure is `S_FUEL · 2^66 + rank`). -/
def rank {V : KView} : Cut V → Nat
  | .entry => 0
  | .loop .. => 0
  | .store _ _ _ P _ => P.length
  | .finish .. => 2 ^ 64
  | .donep .. => 2 ^ 64 + 1
  | .donek .. => 2 ^ 64 + 2
  | .contk .. => 2 ^ 64 + 3
  | .nl .. => 2 ^ 64 + 4
  | .peel _ _ _ _ _ _ ws _ i => 2 ^ 64 + 5 + (ws.length - i)
  | .peel_l _ _ _ _ _ _ ws _ i => 2 ^ 64 + 4 + (ws.length - i)
  | .pend .. => 2 ^ 64 + 4
  | .ns .. => 2 ^ 65
  | .app .. => 2 ^ 65 + 1
  | .proj .. => 2 ^ 65 + 2
  | .lett .. => 2 ^ 65 + 3

/-- The fuel word at a cut. -/
def fuelOf {V : KView} : Cut V → Nat
  | .entry => 0
  | .loop _ _ φ .. | .app _ _ φ .. | .ns _ _ φ .. | .peel _ _ φ .. | .nl _ _ φ .. | .contk _ _ φ .. => φ
  | .peel_l _ _ φ .. | .pend _ _ φ .. => φ
  | .donek _ _ φ .. | .donep _ _ φ .. | .proj _ _ φ .. | .lett _ _ φ .. | .finish _ _ φ .. | .store _ _ φ .. => φ

section Cuts

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (L : WcL)

def Com (n f : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (t : MachineData) (σ : RState) (x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (φ : Nat) (P : List Handle) (sp : BitVec 64) (rest : RM Handle) (s : MachineData) : Prop :=
  t.regs.r14.toBitVec = y.S ∧ t.regs.r15.toBitVec = y.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  StackArea y.lo t.regs.rsp.toBitVec ∧ y.lo.toNat + cStackSlack ≤ y.lim.toNat ∧
  y.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ y.φ ≤ fuelTop ∧
  s.regs.rsp.toBitVec = sp ∧ s.regs.rbp.toBitVec = ConLecheX86.Prove.F7.WhnfCore.fb t ∧ s.regs.r12.toBitVec.toNat = P.length ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  sp.toNat % 16 = 0 ∧ y.lim.toNat ≤ sp.toNat + 120 ∧ sp.toNat ≤ (ConLecheX86.Prove.F7.WhnfCore.pk t P).toNat ∧
  16 * P.length + 120 ≤ t.regs.rsp.toBitVec.toNat ∧
  n = f + 1 ∧ y.φ ≤ n ∧ φ + 1 ≤ y.φ ∧
  ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ.store y.x.img x.img ∧
  (K y.fe n y.e).whnfCore y.a.f y.a.d y.a.i y.σ = rest σ ∧
  KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe x σ ∧ KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x ∧ y.σ.store.Ext σ.store ∧
  KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B x ∧ (∀ p ∈ P, ConLecheX86.F2.Prove.F7.KeyE σ.store p) ∧ (y.a.f = true → P = [])

noncomputable abbrev ML (f : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (m : Nat) : List Handle → Handle → RM Handle :=
  whnfCoreLoopWF2 L.lim L.C y.fe y.e (K y.fe f y.e) y.a.d y.a.f m L.r

/-- How it goes on behind a counted step. -/
noncomputable abbrev NL (f : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) : Nat → List Handle → Handle → RM Handle :=
  nextL L y.fe y.e (K y.fe f y.e) y.a.d y.a.f

/-- The cut table. -/
def cuts (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut (ConLecheX86.F2.Prove.F7.KView.withEnv W)) where
  lab
    | .entry => "whnf_core" | .loop .. => "whnf_core__loop" | .app .. => "whnf_core__app"
    | .ns .. => "whnf_core__ns" | .peel .. => "whnf_core__peel" | .nl .. => "whnf_core__nl"
    | .peel_l .. => "whnf_core__peel_l" | .pend .. => "whnf_core__peel_end"
    | .contk .. => "whnf_core__cont_key" | .donek .. => "whnf_core__done_key"
    | .donep .. => "whnf_core__done_push" | .proj .. => "whnf_core__proj" | .lett .. => "whnf_core__let"
    | .finish .. => "whnf_core__finish" | .store .. => "whnf_core__store"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (whnfCoreC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).args y s ∧
        (whnfCoreC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).acc y s ∧ RdOK s.regs.rsp.toBitVec 8
    | .loop σ x φ m P cur => fun s => ∃ f, Com W K n f y t σ x φ P (ConLecheX86.Prove.F7.WhnfCore.pk t P) (ML W K L f y m P cur) s ∧
        s.regs.rbx.toBitVec.toNat = cur ∧ LiveE σ.store cur ∧ φ ≤ m
    | .app σ x φ m P cur => fun s => ∃ f, Com W K n f y t σ x φ P (ConLecheX86.Prove.F7.WhnfCore.pk t P) (ML W K L f y (m + 1) P cur) s ∧
        s.regs.rbx.toBitVec.toNat = cur ∧ φ ≤ m ∧ ∃ a b, σ.store.viewE? cur = some (.app a b)
    | .ns σ x φ m P cur k h => fun s => ∃ f, Com W K n f y t σ x φ P (ConLecheX86.Prove.F7.WhnfCore.pk t P) (ML W K L f y (m + 1) P cur) s ∧
        s.regs.rbx.toBitVec.toNat = cur ∧ φ ≤ m ∧ (∃ a b, σ.store.viewE? cur = some (.app a b)) ∧
        Red.appFnS σ.store cur = some h ∧ Red.numArgsS σ.store cur 0 = some k ∧
        ∃ hv, σ.store.viewE? h = some hv ∧ Red.isStuckHeadN hv = false
    | .peel σ x φ m P cur ws tb i => fun s => ∃ f,
        Com W K n f y t σ x φ P (ConLecheX86.Prove.F7.WhnfCore.pk t P - BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz ws.length))
          (peelRest L y.fe y.e (K y.fe f y.e) y.a.d y.a.f m P cur tb (ConLecheX86.Prove.F7.WhnfCore.hs ws) i) s ∧
        s.regs.rbx.toBitVec.toNat = cur ∧ ConLecheX86.F2.Prove.F7.KeyE σ.store cur ∧ φ ≤ m ∧
        s.regs.rdi.toBitVec.toNat = tb ∧ s.regs.rsi.toBitVec.toNat = i ∧ s.regs.rcx.toBitVec.toNat = ws.length ∧
        s.regs.r13.toBitVec = ConLecheX86.Prove.F7.WhnfCore.pk t P - BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz ws.length) ∧ 1 ≤ i ∧ i ≤ ws.length ∧
        LiveE σ.store tb ∧ (∀ v ∈ ws, LiveE σ.store v.toNat) ∧ ShutL σ.store cur ws
    | .peel_l σ x φ m P cur ws tb i => fun s => ∃ f,
        Com W K n f y t σ x φ P (ConLecheX86.Prove.F7.WhnfCore.pk t P - BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz ws.length))
          (peelRest L y.fe y.e (K y.fe f y.e) y.a.d y.a.f m P cur tb (ConLecheX86.Prove.F7.WhnfCore.hs ws) i) s ∧
        s.regs.rbx.toBitVec.toNat = cur ∧ ConLecheX86.F2.Prove.F7.KeyE σ.store cur ∧ φ ≤ m ∧
        s.regs.rdi.toBitVec.toNat = tb ∧ s.regs.rsi.toBitVec.toNat = i ∧ s.regs.rcx.toBitVec.toNat = ws.length ∧
        s.regs.r13.toBitVec = ConLecheX86.Prove.F7.WhnfCore.pk t P - BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz ws.length) ∧ 1 ≤ i ∧ i < ws.length ∧
        LiveE σ.store tb ∧ (∀ v ∈ ws, LiveE σ.store v.toNat) ∧ ShutL σ.store cur ws ∧ ∃ ty bd, σ.store.viewE? tb = some (.lam ty bd)
    | .pend σ x φ m P cur ws tb i => fun s => ∃ f,
        Com W K n f y t σ x φ P (ConLecheX86.Prove.F7.WhnfCore.pk t P - BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz ws.length))
          (peelRest L y.fe y.e (K y.fe f y.e) y.a.d y.a.f m P cur tb (ConLecheX86.Prove.F7.WhnfCore.hs ws) i) s ∧
        s.regs.rbx.toBitVec.toNat = cur ∧ ConLecheX86.F2.Prove.F7.KeyE σ.store cur ∧ φ ≤ m ∧
        s.regs.rdi.toBitVec.toNat = tb ∧ s.regs.rsi.toBitVec.toNat = i ∧ s.regs.rcx.toBitVec.toNat = ws.length ∧
        s.regs.r13.toBitVec = ConLecheX86.Prove.F7.WhnfCore.pk t P - BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz ws.length) ∧ 1 ≤ i ∧ i ≤ ws.length ∧
        LiveE σ.store tb ∧ (∀ v ∈ ws, LiveE σ.store v.toNat) ∧ ShutL σ.store cur ws ∧
        (i = ws.length ∨ (i < ws.length ∧ ∃ tv, σ.store.viewE? tb = some tv ∧ (∀ ty bd, tv ≠ .lam ty bd)))
    | .nl σ x φ m P cur ws v => fun s => ∃ f,
        Com W K n f y t σ x φ P (ConLecheX86.Prove.F7.WhnfCore.pk t P - BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz ws.length))
          (nlRest L y.fe y.e (K y.fe f y.e) y.a.d y.a.f m P cur v (ConLecheX86.Prove.F7.WhnfCore.hs ws)) s ∧
        s.regs.rbx.toBitVec.toNat = cur ∧ ConLecheX86.F2.Prove.F7.KeyE σ.store cur ∧ φ ≤ m ∧
        s.regs.rdi.toBitVec.toNat = v ∧ s.regs.r13.toBitVec = ConLecheX86.Prove.F7.WhnfCore.pk t P - BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz ws.length) ∧
        1 ≤ ws.length ∧ LiveE σ.store v ∧ (∀ v ∈ ws, LiveE σ.store v.toNat) ∧
        ∃ vv, σ.store.viewE? v = some vv ∧ (∀ ty bd, vv ≠ .lam ty bd)
    | .contk σ x φ m P cur r => fun s => ∃ f,
        Com W K n f y t σ x φ P (ConLecheX86.Prove.F7.WhnfCore.pk t P) (NL W K L f y m (pushKey (!y.a.f) cur P) r) s ∧
        s.regs.rbx.toBitVec.toNat = cur ∧ s.regs.rax.toBitVec.toNat = r ∧ ConLecheX86.F2.Prove.F7.KeyE σ.store cur ∧ LiveE σ.store r ∧
        φ ≤ m
    | .donek σ x φ P cur r => fun s => ∃ f,
        Com W K n f y t σ x φ P (ConLecheX86.Prove.F7.WhnfCore.pk t P) (finH L y.fe y.e y.a.f (pushKey (!y.a.f && !(r == cur)) cur P) r) s ∧
        s.regs.rbx.toBitVec.toNat = cur ∧ s.regs.rax.toBitVec.toNat = r ∧ ConLecheX86.F2.Prove.F7.KeyE σ.store cur ∧ LiveE σ.store r
    | .donep σ x φ P cur r => fun s => ∃ f,
        Com W K n f y t σ x φ P (ConLecheX86.Prove.F7.WhnfCore.pk t P) (finH L y.fe y.e y.a.f (cur :: P) r) s ∧
        s.regs.rbx.toBitVec.toNat = cur ∧ s.regs.r13.toBitVec.toNat = r ∧ ConLecheX86.F2.Prove.F7.KeyE σ.store cur ∧ LiveE σ.store r ∧
        y.a.f = false
    | .proj σ x φ m P cur => fun s => ∃ f, Com W K n f y t σ x φ P (ConLecheX86.Prove.F7.WhnfCore.pk t P) (ML W K L f y (m + 1) P cur) s ∧
        s.regs.rbx.toBitVec.toNat = cur ∧ φ ≤ m ∧ ∃ sn i pe, σ.store.viewE? cur = some (.proj sn i pe)
    | .lett σ x φ m P cur => fun s => ∃ f, Com W K n f y t σ x φ P (ConLecheX86.Prove.F7.WhnfCore.pk t P) (ML W K L f y (m + 1) P cur) s ∧
        s.regs.rbx.toBitVec.toNat = cur ∧ φ ≤ m ∧ ∃ ty v b, σ.store.viewE? cur = some (.letE ty v b)
    | .finish σ x φ P r => fun s => ∃ f, Com W K n f y t σ x φ P (ConLecheX86.Prove.F7.WhnfCore.pk t P) (finH L y.fe y.e y.a.f P r) s ∧
        s.regs.r13.toBitVec.toNat = r ∧ LiveE σ.store r
    | .store σ x φ P r => fun s => ∃ f, Com W K n f y t σ x φ P (ConLecheX86.Prove.F7.WhnfCore.pk t P) (finH L y.fe y.e y.a.f P r) s ∧
        s.regs.r13.toBitVec.toNat = r ∧ LiveE σ.store r ∧ P ≠ [] ∧ y.a.f = false
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((whnfCoreC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).pre y t.noMem ∗ R))
    | .peel _ x φ _ P _ ws _ _ | .peel_l _ x φ _ P _ ws _ _ | .pend _ x φ _ P _ ws _ _ =>
      fun _ m => ∃ l : ConLecheX86.Prove.F7.WhnfCore.Loc,
        l.w16.toNat = ws.length ∧ l.w24.toNat = ConLecheX86.Prove.F7.WhnfCore.bufSz ws.length ∧
        m ⊨ Fr L.r ra t y.a.d y.a.f l P ∗ ConLecheX86.Prove.F7.WhnfCore.Buf (ConLecheX86.Prove.F7.WhnfCore.pk t P - BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz ws.length)) ws (ConLecheX86.Prove.F7.WhnfCore.bufSz ws.length) ∗
          (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗
            memRegion y.lo ((ConLecheX86.Prove.F7.WhnfCore.pk t P - BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz ws.length)).toNat - y.lo.toNat)) ∗ R
    | .nl _ x φ _ P _ ws v => fun _ m => ∃ l : ConLecheX86.Prove.F7.WhnfCore.Loc,
        l.w16.toNat = ws.length ∧ l.w24.toNat = ConLecheX86.Prove.F7.WhnfCore.bufSz ws.length ∧ l.w32.toNat = v ∧
        m ⊨ Fr L.r ra t y.a.d y.a.f l P ∗ ConLecheX86.Prove.F7.WhnfCore.Buf (ConLecheX86.Prove.F7.WhnfCore.pk t P - BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz ws.length)) ws (ConLecheX86.Prove.F7.WhnfCore.bufSz ws.length) ∗
          (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗
            memRegion y.lo ((ConLecheX86.Prove.F7.WhnfCore.pk t P - BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz ws.length)).toNat - y.lo.toNat)) ∗ R
    | .ns _ x φ _ P _ k h => fun _ m => ∃ l : ConLecheX86.Prove.F7.WhnfCore.Loc, l.w16.toNat = k ∧ l.w32.toNat = h ∧
        m ⊨ Fr L.r ra t y.a.d y.a.f l P ∗ (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗
          memRegion y.lo ((ConLecheX86.Prove.F7.WhnfCore.pk t P).toNat - y.lo.toNat)) ∗ R
    | .loop _ x φ _ P _ | .app _ x φ _ P _ | .contk _ x φ _ P _ _ | .donek _ x φ P _ _ | .donep _ x φ P _ _
    | .proj _ x φ _ P _ | .lett _ x φ _ P _ | .finish _ x φ P _ | .store _ x φ P _ => fun _ m => ∃ l : ConLecheX86.Prove.F7.WhnfCore.Loc,
        m ⊨ Fr L.r ra t y.a.d y.a.f l P ∗ (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗
          memRegion y.lo ((ConLecheX86.Prove.F7.WhnfCore.pk t P).toNat - y.lo.toNat)) ∗ R
  meas
    | .entry => fun _ => 2 ^ 200
    | j => fun _ => fuelOf j * 2 ^ 66 + rank j

end Cuts

end ConLecheX86.F2.Prove.F7.WhnfCore
