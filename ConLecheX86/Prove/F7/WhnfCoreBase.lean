import ConLecheX86.Prove.F7.KCall
import ConLecheX86.Prove.F7.KCallX
import ConLecheX86.Prove.F7.KEnv
import ConLecheX86.Prove.F7.KWalk
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F7.KOut
import ConLecheX86.Prove.F7.OffCycle
import ConLecheX86.Prove.F7.WhnfCoreCode
import ConLecheX86.Prove.F7.WhnfCoreModel
import ConLecheX86.Prove.Store.WordsAt
import X86WP.Loop.Tactic
import X86WP.Heap.Narrow

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLeche

namespace ConLecheX86.Prove.F7.WhnfCore

open ConLecheX86.Prove.F7

/-! ## The callees' signatures -/

/-- `kr_wcore_put(rdi key, rsi r)`. -/
structure HV where
  h : Handle
  v : Handle

/-- `kr_wcore_get(rdi key)`. -/
def keyRegs (σ : RState) (h : Handle) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = h ∧ LiveE σ.store h

def putRegs (σ : RState) (p : HV) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = p.h ∧ t.regs.rsi.toBitVec.toNat = p.v ∧ LiveE σ.store p.h ∧ LiveE σ.store p.v

/-- `mk_app_n(rdi f, rsi base, rdx i, rcx j)`: the caller's u32 buffer `cs` at `base`. -/
structure MA where
  f : Handle
  base : BitVec 64
  cs : List (BitVec 32)
  i : Nat
  j : Nat

/-- The buffer's handles. -/
def MA.args (x : MA) : Array Handle := (x.cs.map BitVec.toNat).toArray

def MA.regs (σ : RState) (x : MA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.f ∧ t.regs.rsi.toBitVec = x.base ∧ t.regs.rdx.toBitVec.toNat = x.i ∧
    t.regs.rcx.toBitVec.toNat = x.j ∧ x.i ≤ x.j ∧ x.j ≤ x.cs.length ∧
    x.base.toNat + 4 * x.cs.length < 2 ^ 64 ∧ LiveE σ.store x.f ∧ ∀ v ∈ x.cs, LiveE σ.store v.toNat

/-- The buffer, read only (handed over and back unchanged). -/
def MA.xcells (x : MA) : SepProp := x.base ↦₃₂* x.cs

def MA.xacc [XHost] (x : MA) : Prop := RdOK x.base (4 * x.cs.length)

structure RP where
  sn : Handle
  i : Nat
  c : Handle
  d : Nat

def RP.regs (σ : RState) (x : RP) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.sn ∧ t.regs.rsi.toBitVec.toNat = x.i ∧ t.regs.rdx.toBitVec.toNat = x.c ∧
    t.regs.rcx.toBitVec.toNat = x.d ∧ (σ.store.decodeN x.sn).isSome ∧ LiveE σ.store x.c

/-- `iota_rec(rdi R, rsi base, rdx us, rcx args, r8 nargs, r9 d)`: the recursor's CREC `R` with its list base, as
`env_find` returned them; ghost: the decoded record; the caller's
u32 buffer `cs` at `buf`. -/
structure IR where
  R : BitVec 64
  base : BitVec 64
  us : Handle
  cv : CValH
  mI : Nat
  rP : Nat
  isK : Bool
  rules : List RecRuleH
  buf : BitVec 64
  cs : List (BitVec 32)
  d : Nat

def IR.args (x : IR) : Array Handle := (x.cs.map BitVec.toNat).toArray

/-- The registers, and the text's precondition (`iota_rec.s`): `count(us) = |lps|`, `nargs ≥ mI + 1`; the buffer
4-aligned, no wrap, fewer than `2^32` cells, every cell live; the recursor's type decodes and its rules' constructors
are name nodes, the recursor's name is a name node and its rules' fire data decode. -/
def IR.regs (σ : RState) (x : IR) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.R ∧ t.regs.rsi.toBitVec = x.base ∧ t.regs.rdx.toBitVec.toNat = x.us ∧
    t.regs.rcx.toBitVec = x.buf ∧ t.regs.r8.toBitVec.toNat = x.cs.length ∧ t.regs.r9.toBitVec.toNat = x.d ∧
    σ.store.lsLen? x.us = some x.cv.lps.length ∧ x.mI + 1 ≤ x.cs.length ∧
    x.buf.toNat + 4 * x.cs.length < 2 ^ 64 ∧ (∀ v ∈ x.cs, LiveE σ.store v.toNat) ∧
    x.buf.toNat % 4 = 0 ∧ x.cs.length < 2 ^ 32 ∧ (σ.store.decodeE x.cv.type).isSome ∧
    (∀ rl ∈ x.rules, IsNameN σ.store rl.ctor) ∧ IsNameN σ.store x.cv.name ∧ ∀ rl ∈ x.rules, FireLive σ.store rl.fire

def IR.xcells (x : IR) : SepProp := x.buf ↦₃₂* x.cs

def IR.xacc [XHost] (x : IR) : Prop := RdOK x.buf (4 * x.cs.length)

/-- The caller's fact about the image: the CREC at `R` (list base `base`) is the recursor's record. -/
def IR.xi [XHost] (W : KView) (x : IR) (xi : KImg (KView.withEnv W)) : Prop :=
  CRecAt xi.env (.recInfo x.cv x.mI x.rP x.isK x.rules) x.R x.base

section Forms

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- `kr_wcore_get` in the knot form at `fuelTop`: the whnfCore slot's probe (`whnfCoreLookupH e false`). -/
def wgetC (ng : Nat) : Contract (KArgs (KView.withEnv W) Handle) :=
  rmC (KView.withEnv W) { regs := keyRegs, res := resOH, need := ng }
    (fun h fe e => probeU fe e .whnfCore h) fuelTop

/-- `kr_wcore_put` in the knot form at `fuelTop`: the whnfCore slot's put (`putUM`: `kr_fresh` and the policy). -/
def wputC (np : Nat) : Contract (KArgs (KView.withEnv W) HV) :=
  rmC (KView.withEnv W) { regs := putRegs, res := fun _ _ _ => True, need := np }
    (fun p fe e => putUM fe e .whnfCore p.h p.v) fuelTop

/-- `mk_app_n` in the knot form at `fuelTop`: `Red.mkAppRange f args i j`. -/
def mkAppNK (nm : Nat) : Contract (KArgs (KView.withEnv W) MA) :=
  rmC (KView.withEnv W) { regs := MA.regs, res := resH, xcells := MA.xcells, xacc := MA.xacc, need := nm }
    (fun x _ _ => Red.mkAppRange x.f x.args x.i x.j) fuelTop

/-- `reduce_proj` at rank `f`: `reduceProjCoreH`. It asks nothing of the knot: `_K` is there for the form of its
neighbours. -/
def rpC (_K : EnvV → Nat → Bool → KnotH) (nr f : Nat) : Contract (KArgs (KView.withEnv W) RP) :=
  rmC (KView.withEnv W) { regs := RP.regs, res := resOH, need := nr }
    (fun x fe _ => reduceProjCoreH fe x.sn x.i x.c) f

def irC (ni f : Nat) : Contract (KArgs (KView.withEnv W) IR) :=
  rmCX (KView.withEnv W)
    { regs := IR.regs, res := resOH, xcells := IR.xcells, xacc := IR.xacc, need := ni } (IR.xi W)
    (fun x fe e => iotaRecH fe e (K fe f e) x.d x.cv.name x.us x.cv x.mI x.rP x.isK x.rules x.args) f

end Forms

/-! ## The frame -/

/-- The base of the locals (`rbp` of the slow path): `t.rsp - 120` (four pushes and 88 bytes). -/
def fb (t : MachineData) : BitVec 64 := t.regs.rsp.toBitVec - 120#64

/-- The eight local words at `fb + 16 .. fb + 72`: `k` (16), the buffer's size (24), `h`/`v`/`fa` (32), the CREC
(40), its list base (48), `mI + 1`/`i`/`j`/`nv` (56), `us`/`H` (64), buffer B's size (72). -/
structure Loc where
  w16 : BitVec 64
  w24 : BitVec 64
  w32 : BitVec 64
  w40 : BitVec 64
  w48 : BitVec 64
  w56 : BitVec 64
  w64 : BitVec 64
  w72 : BitVec 64

def LocCells (b : BitVec 64) (l : Loc) : SepProp :=
  ((b + 16#64) ↦₆₄ l.w16) ∗ ((b + 24#64) ↦₆₄ l.w24) ∗ ((b + 32#64) ↦₆₄ l.w32) ∗ ((b + 40#64) ↦₆₄ l.w40) ∗
    ((b + 48#64) ↦₆₄ l.w48) ∗ ((b + 56#64) ↦₆₄ l.w56) ∗ ((b + 64#64) ↦₆₄ l.w64) ∗ ((b + 72#64) ↦₆₄ l.w72)

def PendAt : BitVec 64 → List Handle → SepProp
  | _, [] => emp
  | a, p :: P => (a ↦₃₂ BitVec.ofNat 32 p) ∗ memRegion (a + 4#64) 12 ∗ PendAt (a + 16#64) P

/-- The return cell and the four saved registers (`t` the entry). -/
def Saved (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec)

def pk (t : MachineData) (P : List Handle) : BitVec 64 := fb t - BitVec.ofNat 64 (16 * P.length)

def Fr (ra : Int64) (t : MachineData) (d : Nat) (c : Bool) (l : Loc) (P : List Handle) : SepProp :=
  Saved ra t ∗ (fb t ↦₆₄ BitVec.ofNat 64 d) ∗ ((fb t + 8#64) ↦₆₄ BitVec.ofNat 64 c.toNat) ∗ LocCells (fb t) l ∗
    memRegion (fb t + 80#64) 8 ∗ PendAt (pk t P) P

/-- A spine buffer of `ws.length` u32 cells at `a`, `sz` bytes in all (the rest unwritten). -/
def Buf (a : BitVec 64) (ws : List (BitVec 32)) (sz : Nat) : SepProp :=
  (a ↦₃₂* ws) ∗ memRegion (a + BitVec.ofNat 64 (4 * ws.length)) (sz - 4 * ws.length)

/-- The size of a spine buffer of `k` u32 cells: `4k` rounded up to 16. -/
def bufSz (k : Nat) : Nat := (4 * k + 15) / 16 * 16

/-- The buffer's handles. -/
def hs (ws : List (BitVec 32)) : Array Handle := (ws.map BitVec.toNat).toArray

/-! ## The model after each cut -/

section Model

variable (fe : EnvV) (e : Bool) (k : KnotH) (d : Nat) (c : Bool)

/-- The run of a β peel to its end, then the loop. -/
def peelRest (m : Nat) (P : List Handle) (cur t : Handle) (args : Array Handle) (i : Nat) : RM Handle := do
  let st ← betaPeelH t 0 args i
  contK fe e k d c m P cur true st

/-- The run of the spine `args` against a non-λ head normal form `v`, then the loop. -/
def nlRest (m : Nat) (P : List Handle) (cur v : Handle) (args : Array Handle) : RM Handle := do
  let st ← whnfAppH fe e k d v args 0
  contK fe e k d c m P cur true st

end Model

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
  | .ns .. => 2 ^ 65
  | .app .. => 2 ^ 65 + 1
  | .proj .. => 2 ^ 65 + 2
  | .lett .. => 2 ^ 65 + 3

/-- The fuel word at a cut. -/
def fuelOf {V : KView} : Cut V → Nat
  | .entry => 0
  | .loop _ _ φ .. | .app _ _ φ .. | .ns _ _ φ .. | .peel _ _ φ .. | .nl _ _ φ .. | .contk _ _ φ .. => φ
  | .donek _ _ φ .. | .donep _ _ φ .. | .proj _ _ φ .. | .lett _ _ φ .. | .finish _ _ φ .. | .store _ _ φ .. => φ

section Cuts

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- What holds at every cut after the entry, besides the cut's own facts: the entry's facts, the frame's
registers (`rsp = sp`), the model state's facts, and the model slot's run equal to `rest` on `σ` (rank `n = f + 1`). -/
def Com (n f : Nat) (y : KArgs (KView.withEnv W) HFD) (t : MachineData) (σ : RState) (x : KImg (KView.withEnv W))
    (φ : Nat) (P : List Handle) (sp : BitVec 64) (rest : RM Handle) (s : MachineData) : Prop :=
  t.regs.r14.toBitVec = y.S ∧ t.regs.r15.toBitVec = y.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  StackArea y.lo t.regs.rsp.toBitVec ∧ y.lo.toNat + cStackSlack ≤ y.lim.toNat ∧
  y.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ y.φ ≤ fuelTop ∧
  s.regs.rsp.toBitVec = sp ∧ s.regs.rbp.toBitVec = fb t ∧ s.regs.r12.toBitVec.toNat = P.length ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  sp.toNat % 16 = 0 ∧ y.lim.toNat ≤ sp.toNat + 120 ∧ sp.toNat ≤ (pk t P).toNat ∧
  16 * P.length + 120 ≤ t.regs.rsp.toBitVec.toNat ∧
  n = f + 1 ∧ y.φ ≤ n ∧ φ + 1 ≤ y.φ ∧
  (K y.fe n y.e).whnfCore y.a.f y.a.d y.a.i y.σ = rest σ ∧
  KRep (KView.withEnv W) y.fe x σ ∧ KGeom (KView.withEnv W) y.x x ∧ y.σ.store.Ext σ.store ∧
  KAcc (KView.withEnv W) y.S y.B x ∧ (∀ p ∈ P, LiveE σ.store p) ∧ (y.a.f = true → P = [])

abbrev ML (f : Nat) (y : KArgs (KView.withEnv W) HFD) : Nat → List Handle → Handle → RM Handle :=
  whnfCoreLoopH y.fe y.e (K y.fe f y.e) y.a.d y.a.f

/-- The cut table. -/
def cuts (n : Nat) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut (KView.withEnv W)) where
  lab
    | .entry => "whnf_core" | .loop .. => "whnf_core__loop" | .app .. => "whnf_core__app"
    | .ns .. => "whnf_core__ns" | .peel .. => "whnf_core__peel" | .nl .. => "whnf_core__nl"
    | .contk .. => "whnf_core__cont_key" | .donek .. => "whnf_core__done_key"
    | .donep .. => "whnf_core__done_push" | .proj .. => "whnf_core__proj" | .lett .. => "whnf_core__let"
    | .finish .. => "whnf_core__finish" | .store .. => "whnf_core__store"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (whnfCoreC (KView.withEnv W) K n).args y s ∧
        (whnfCoreC (KView.withEnv W) K n).acc y s ∧ RdOK s.regs.rsp.toBitVec 8
    | .loop σ x φ m P cur => fun s => ∃ f, Com W K n f y t σ x φ P (pk t P) (ML W K f y m P cur) s ∧
        s.regs.rbx.toBitVec.toNat = cur ∧ LiveE σ.store cur ∧ φ ≤ m
    | .app σ x φ m P cur => fun s => ∃ f, Com W K n f y t σ x φ P (pk t P) (ML W K f y (m + 1) P cur) s ∧
        s.regs.rbx.toBitVec.toNat = cur ∧ φ ≤ m ∧ ∃ a b, σ.store.viewE? cur = some (.app a b)
    | .ns σ x φ m P cur k h => fun s => ∃ f, Com W K n f y t σ x φ P (pk t P) (ML W K f y (m + 1) P cur) s ∧
        s.regs.rbx.toBitVec.toNat = cur ∧ φ ≤ m ∧ (∃ a b, σ.store.viewE? cur = some (.app a b)) ∧
        Red.appFnS σ.store cur = some h ∧ Red.numArgsS σ.store cur 0 = some k ∧
        ∃ hv, σ.store.viewE? h = some hv ∧ Red.isStuckHeadN hv = false
    | .peel σ x φ m P cur ws tb i => fun s => ∃ f,
        Com W K n f y t σ x φ P (pk t P - BitVec.ofNat 64 (bufSz ws.length))
          (peelRest y.fe y.e (K y.fe f y.e) y.a.d y.a.f m P cur tb (hs ws) i) s ∧
        s.regs.rbx.toBitVec.toNat = cur ∧ LiveE σ.store cur ∧ φ ≤ m ∧
        s.regs.rdi.toBitVec.toNat = tb ∧ s.regs.rsi.toBitVec.toNat = i ∧ s.regs.rcx.toBitVec.toNat = ws.length ∧
        s.regs.r13.toBitVec = pk t P - BitVec.ofNat 64 (bufSz ws.length) ∧ 1 ≤ i ∧ i ≤ ws.length ∧
        LiveE σ.store tb ∧ (∀ v ∈ ws, LiveE σ.store v.toNat)
    | .nl σ x φ m P cur ws v => fun s => ∃ f,
        Com W K n f y t σ x φ P (pk t P - BitVec.ofNat 64 (bufSz ws.length))
          (nlRest y.fe y.e (K y.fe f y.e) y.a.d y.a.f m P cur v (hs ws)) s ∧
        s.regs.rbx.toBitVec.toNat = cur ∧ LiveE σ.store cur ∧ φ ≤ m ∧
        s.regs.rdi.toBitVec.toNat = v ∧ s.regs.r13.toBitVec = pk t P - BitVec.ofNat 64 (bufSz ws.length) ∧
        1 ≤ ws.length ∧ LiveE σ.store v ∧ (∀ v ∈ ws, LiveE σ.store v.toNat) ∧
        ∃ vv, σ.store.viewE? v = some vv ∧ (∀ ty bd, vv ≠ .lam ty bd)
    | .contk σ x φ m P cur r => fun s => ∃ f,
        Com W K n f y t σ x φ P (pk t P) (ML W K f y m (pushKey (!y.a.f) cur P) r) s ∧
        s.regs.rbx.toBitVec.toNat = cur ∧ s.regs.rax.toBitVec.toNat = r ∧ LiveE σ.store cur ∧ LiveE σ.store r ∧
        φ ≤ m
    | .donek σ x φ P cur r => fun s => ∃ f,
        Com W K n f y t σ x φ P (pk t P) (finH y.fe y.e y.a.f (pushKey (!y.a.f && !(r == cur)) cur P) r) s ∧
        s.regs.rbx.toBitVec.toNat = cur ∧ s.regs.rax.toBitVec.toNat = r ∧ LiveE σ.store cur ∧ LiveE σ.store r
    | .donep σ x φ P cur r => fun s => ∃ f,
        Com W K n f y t σ x φ P (pk t P) (finH y.fe y.e y.a.f (cur :: P) r) s ∧
        s.regs.rbx.toBitVec.toNat = cur ∧ s.regs.r13.toBitVec.toNat = r ∧ LiveE σ.store cur ∧ LiveE σ.store r ∧
        y.a.f = false
    | .proj σ x φ m P cur => fun s => ∃ f, Com W K n f y t σ x φ P (pk t P) (ML W K f y (m + 1) P cur) s ∧
        s.regs.rbx.toBitVec.toNat = cur ∧ φ ≤ m ∧ ∃ sn i pe, σ.store.viewE? cur = some (.proj sn i pe)
    | .lett σ x φ m P cur => fun s => ∃ f, Com W K n f y t σ x φ P (pk t P) (ML W K f y (m + 1) P cur) s ∧
        s.regs.rbx.toBitVec.toNat = cur ∧ φ ≤ m ∧ ∃ ty v b, σ.store.viewE? cur = some (.letE ty v b)
    | .finish σ x φ P r => fun s => ∃ f, Com W K n f y t σ x φ P (pk t P) (finH y.fe y.e y.a.f P r) s ∧
        s.regs.r13.toBitVec.toNat = r ∧ LiveE σ.store r
    | .store σ x φ P r => fun s => ∃ f, Com W K n f y t σ x φ P (pk t P) (finH y.fe y.e y.a.f P r) s ∧
        s.regs.r13.toBitVec.toNat = r ∧ LiveE σ.store r ∧ P ≠ [] ∧ y.a.f = false
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((whnfCoreC (KView.withEnv W) K n).pre y t.noMem ∗ R))
    | .peel _ x φ _ P _ ws _ _ => fun _ m => ∃ l : Loc,
        l.w16.toNat = ws.length ∧ l.w24.toNat = bufSz ws.length ∧
        m ⊨ Fr ra t y.a.d y.a.f l P ∗ Buf (pk t P - BitVec.ofNat 64 (bufSz ws.length)) ws (bufSz ws.length) ∗
          (KCells (KView.withEnv W) y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗
            memRegion y.lo ((pk t P - BitVec.ofNat 64 (bufSz ws.length)).toNat - y.lo.toNat)) ∗ R
    | .nl _ x φ _ P _ ws v => fun _ m => ∃ l : Loc,
        l.w16.toNat = ws.length ∧ l.w24.toNat = bufSz ws.length ∧ l.w32.toNat = v ∧
        m ⊨ Fr ra t y.a.d y.a.f l P ∗ Buf (pk t P - BitVec.ofNat 64 (bufSz ws.length)) ws (bufSz ws.length) ∗
          (KCells (KView.withEnv W) y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗
            memRegion y.lo ((pk t P - BitVec.ofNat 64 (bufSz ws.length)).toNat - y.lo.toNat)) ∗ R
    | .ns _ x φ _ P _ k h => fun _ m => ∃ l : Loc, l.w16.toNat = k ∧ l.w32.toNat = h ∧
        m ⊨ Fr ra t y.a.d y.a.f l P ∗ (KCells (KView.withEnv W) y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗
          memRegion y.lo ((pk t P).toNat - y.lo.toNat)) ∗ R
    | .loop _ x φ _ P _ | .app _ x φ _ P _ | .contk _ x φ _ P _ _ | .donek _ x φ P _ _ | .donep _ x φ P _ _
    | .proj _ x φ _ P _ | .lett _ x φ _ P _ | .finish _ x φ P _ | .store _ x φ P _ => fun _ m => ∃ l : Loc,
        m ⊨ Fr ra t y.a.d y.a.f l P ∗ (KCells (KView.withEnv W) y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗
          memRegion y.lo ((pk t P).toNat - y.lo.toNat)) ∗ R
  meas
    | .entry => fun _ => 2 ^ 200
    | j => fun _ => fuelOf j * 2 ^ 66 + rank j

end Cuts

end ConLecheX86.Prove.F7.WhnfCore
