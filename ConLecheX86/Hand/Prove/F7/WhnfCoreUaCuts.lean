import ConLecheX86.Hand.Prove.F7.WhnfCoreUaC
import ConLecheX86.F2.Prove.F7.WhnfCoreBase
import ConLecheX86.F2.Prove.Kept.PutView

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F7 (KView KArgs KImg KRep KGeom KCells KAcc KPadsKept)
open ConLecheX86.Prove.F7 (HD HFD LiveE KnotWords)
open ConLecheX86.Prove.F7.WhnfCore (Fr Loc Buf bufSz pk fb hs)
open ConLecheX86.Hand.Prove.F7.WhnfCoreUaC (uaC)
open ConLecheX86.Prove.Env (CRecAt)

namespace ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts

/-- The cuts of `whnf_core_ua`. `σ x φ`: the model state, its image, `S_FUEL`; `A`: the term made; `v`: the
head's value; `ws`: the buffer's cells (`A`'s arguments); `mf`: the fuel of `whnf_core`'s model loop. -/
inductive Cut (V : KView) where
  | entry
  /-- `whnf_core_ua__sl_loop`: `cur` the spine node reached (an application), `n` arguments counted. -/
  | sl (cur n : Nat)
  /-- `whnf_core_ua__sl_done`: the spine walked, `kk` arguments, `hd` the head. -/
  | sd (kk hd : Nat)
  /-- `whnf_core_ua__ef_k`: the head a constant `nm` with the level list `lsu`, `c` its record in ENV (`rax`), `φc`
  the fuel. -/
  | ek (kk hd nm lsu : Nat) (c : CInfoH) (φc : Nat)
  /-- `whnf_core_ua__cv_k`: the head's value `v` in `rax` at the state `σ1`, image `x1`, fuel `φ1`. -/
  | cv (kk v : Nat) (σ1 : RState) (x1 : KImg V) (φ1 : Nat)
  /-- `whnf_core_ua__wm`: `i` cells left to fill, `cur` the node whose argument goes to cell `i - 1`, `ws` the
  cells filled (cells `i ..`), `k` the spine's length. -/
  | wm (σ : RState) (x : KImg V) (φ : Nat) (v k : Nat) (ws : List (BitVec 32)) (i cur : Nat)
  | mk (σ σ1 : RState) (x : KImg V) (φ : Nat) (v : Nat) (ws : List (BitVec 32)) (j a : Nat)
  | kwT2m (σ : RState) (x : KImg V) (φ mf : Nat) (A v : Nat) (ws : List (BitVec 32))
  | kwCall (σ : RState) (x : KImg V) (φ mf : Nat) (A v : Nat) (ws : List (BitVec 32))
  /-- `whnf_core_ua__k0`: no argument, the head's value `v` in `eax`. -/
  | k0 (σ : RState) (x : KImg V) (φ : Nat) (v : Nat)
  /-- `whnf_core_ua__nl`: `A` in `ebx`, its head `v` not a λ, the buffer live. -/
  | nl (σ : RState) (x : KImg V) (φ : Nat) (A v : Nat) (ws : List (BitVec 32))
  | go (σ : RState) (x : KImg V) (φ mf : Nat) (A v : Nat) (ws : List (BitVec 32))
  /-- `whnf_core_ua__kw_hit`: the memo's answer `r` in `eax`. -/
  | hit (σ : RState) (x : KImg V) (φ : Nat) (A r : Nat) (ws : List (BitVec 32))
  /-- `whnf_core_ua__tail`: `a` the term `whnf_core` continues on (`rdi`). -/
  | tail (σ : RState) (x : KImg V) (φ : Nat) (a : Nat)
  | none (σ : RState) (x : KImg V) (φ : Nat)

section Cuts

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (L : Lim2)

/-- The ghost of `whnf_core`'s call on `A` that the function continues as: the call's `S`, `B`, view, tower,
stack bounds and depth, the state `σ`, image `x` and fuel `φ` given, cheap `false`. -/
def yv {V : KView} (y : KArgs V HD) (σ : RState) (x : KImg V) (φ A : Nat) : KArgs V HFD :=
  ⟨y.S, y.B, y.fe, x, σ, φ, y.e, y.lo, y.lim, ⟨A, false, y.a.d⟩⟩

/-- The model facts kept from the entry to `σ`: the image `x` stands for `σ`, the geometry and the store grew,
the pads kept, the fuel `φ` not above the call's. -/
def Stp {V : KView} (y : KArgs V HD) (σ : RState) (x : KImg V) (φ : Nat) : Prop :=
  KRep V y.fe x σ ∧ KGeom V y.x x ∧ y.σ.store.Ext σ.store ∧ KPadsKept y.σ.store σ.store y.x.img x.img ∧ φ ≤ y.φ

/-- `A` was made: `unfold_def`'s model answers `A` at `σ`, with the facts `Stp`. -/
def Made {V : KView} (y : KArgs V HD) (σ : RState) (x : KImg V) (φ A : Nat) : Prop :=
  unfoldDefinitionHF2 y.fe y.a.i y.σ = .ok (some A, σ) ∧ Stp y σ x φ

/-- The head's value is `v` at `σ1`: every application of `v` to the call's arguments at `σ1` is `unfold_def`'s
answer. -/
def HeadK {V : KView} (y : KArgs V HD) (v : Nat) (σ1 : RState) : Prop :=
  ∀ (args : List Handle) (r : Handle) (σ2 : RState), Red.appArgsAccS σ1.store y.a.i [] = some args →
    Red.mkAppNF2 v args σ1 = .ok (r, σ2) → unfoldDefinitionHF2 y.fe y.a.i y.σ = .ok (some r, σ2)

/-- The entry's facts kept at every cut: the contract's arguments and access facts at the entry `t`, the
alignment, the stack guard passed (`rsp ≥ lim`). -/
def Ent (nua n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HD) (t : MachineData) : Prop :=
  t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (uaC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K nua n).args y t ∧
    (uaC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K nua n).acc y t ∧ y.lim.toNat ≤ t.regs.rsp.toBitVec.toNat

/-- The frame's registers: `rsp = sp`, `rbp` the frame's base, `r14`/`r15` as at the entry, DF clear, `Kept`. -/
def FrR (t : MachineData) (sp : BitVec 64) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = sp ∧ s.regs.rbp.toBitVec = fb t ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.df = false ∧ Kept t s

/-- The buffer's base for `k` cells. -/
abbrev bb (t : MachineData) (k : Nat) : BitVec 64 := pk t [] - BitVec.ofNat 64 (bufSz k)

/-- The facts on `A` at the probe and at `go`: an application with the arguments `ws` (at least one) and the
head `v`, a λ. -/
def AppA (σ : RState) (A v : Nat) (ws : List (BitVec 32)) : Prop :=
  LiveE σ.store A ∧ LiveE σ.store v ∧ (∀ c ∈ ws, LiveE σ.store c.toNat) ∧ 1 ≤ ws.length ∧
    Red.numArgsS σ.store A 0 = some ws.length ∧ Red.appFnS σ.store A = some v ∧
    Red.appArgsAccS σ.store A [] = some (ws.map BitVec.toNat) ∧ (∃ a b, σ.store.viewE? A = some (.app a b)) ∧
    ∃ ty b, σ.store.viewE? v = some (.lam ty b)

/-- The state at the probe's cuts, a state of `whnf_core`'s call on `A` at its memo probe (as at `whnf_core`'s
cut `app`): `Com` with the model loop at `A` (fuel `mf + 1`), the buffer live below the frame, `rbx = rdi = A`,
`r13` the buffer, the buffer's room. -/
def Pr (nua n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HD) (t : MachineData) (σ : RState)
    (x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ mf A v : Nat) (ws : List (BitVec 32))
    (s : MachineData) : Prop :=
  ∃ f σ2 x2 φ2, Ent W K nua n y t ∧ Made y σ2 x2 φ2 A ∧ φ + 3 ≤ φ2 ∧
    ConLecheX86.F2.Prove.F7.WhnfCore.Com W K n f (yv y σ2 x2 (φ2 - 1) A) t σ x φ [] (bb t ws.length)
      (ConLecheX86.F2.Prove.F7.WhnfCore.ML W K L f (yv y σ2 x2 (φ2 - 1) A) (mf + 1) [] A) s ∧
    s.regs.rbx.toBitVec.toNat = A ∧ s.regs.rdi.toBitVec.toNat = A ∧ s.regs.r13.toBitVec = bb t ws.length ∧
    φ ≤ mf ∧ AppA σ A v ws ∧ y.lim.toNat + bufSz ws.length ≤ (pk t []).toNat

def MemB (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData)
    (x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ v : Nat) (ws : List (BitVec 32)) : SepProp :=
  ∃∗ l : Loc, ⌜l.w16.toNat = ws.length ∧ l.w24.toNat = bufSz ws.length ∧ l.w32.toNat = v⌝ ∗
    (Fr ra t y.a.d false l [] ∗ Buf (bb t ws.length) ws (bufSz ws.length) ∗
      (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗
        memRegion y.lo ((bb t ws.length).toNat - y.lo.toNat)) ∗ R)

/-- The memory with no buffer: the frame, the knot's cells at `x`, `S_FUEL = φ`, the free stack below the frame. -/
def Mem0 (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData)
    (x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ : Nat) : SepProp :=
  ∃∗ l : Loc, Fr ra t y.a.d false l [] ∗
    (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗
      memRegion y.lo ((pk t []).toNat - y.lo.toNat)) ∗ R

/-- **The cut table of `whnf_core_ua`** at rank `n`, for the call entered at `t` with the ghost `y`. -/
def cuts (nua n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HD) (R : SepProp) (ra : Int64)
    (t : MachineData) : Cuts (Cut (ConLecheX86.F2.Prove.F7.KView.withEnv W)) where
  lab
    | .entry => "whnf_core_ua" | .sl .. => "whnf_core_ua__sl_loop" | .sd .. => "whnf_core_ua__sl_done"
    | .ek .. => "whnf_core_ua__ef_k" | .cv .. => "whnf_core_ua__cv_k" | .wm .. => "whnf_core_ua__wm"
    | .mk .. => "whnf_core_ua__mk" | .kwT2m .. => "whnf_core_ua__kw_t2m" | .kwCall .. => "whnf_core_ua__kw_call"
    | .k0 .. => "whnf_core_ua__k0" | .nl .. => "whnf_core_ua__nl"
    | .go .. => "whnf_core_ua__go" | .hit .. => "whnf_core_ua__kw_hit" | .tail .. => "whnf_core_ua__tail"
    | .none .. => "whnf_core_ua__none"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rdx = t.regs.rdx ∧
        Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (uaC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K nua n).args y s ∧
        (uaC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K nua n).acc y s ∧ RdOK s.regs.rsp.toBitVec 8
    | .sl cur m => fun s => Ent W K nua n y t ∧ FrR t (pk t []) s ∧ s.regs.rbx.toBitVec.toNat = y.a.i ∧
        s.regs.rdx.toBitVec.toNat = cur ∧ s.regs.r12.toBitVec = BitVec.ofNat 64 m ∧
        Red.numArgsS y.σ.store y.a.i 0 = Red.numArgsS y.σ.store cur m ∧
        Red.appFnS y.σ.store y.a.i = Red.appFnS y.σ.store cur ∧ (∃ a b, y.σ.store.viewE? cur = some (.app a b)) ∧
        m + cur ≤ y.a.i
    | .sd kk hd => fun s => Ent W K nua n y t ∧ FrR t (pk t []) s ∧ s.regs.rbx.toBitVec.toNat = y.a.i ∧
        s.regs.rdx.toBitVec.toNat = hd ∧ s.regs.r12.toBitVec = BitVec.ofNat 64 kk ∧
        Red.numArgsS y.σ.store y.a.i 0 = some kk ∧ Red.appFnS y.σ.store y.a.i = some hd ∧
        (y.σ.store.viewE? hd).isSome
    | .ek kk hd nm lsu c φc => fun s => Ent W K nua n y t ∧ FrR t (pk t []) s ∧
        s.regs.rbx.toBitVec.toNat = y.a.i ∧ s.regs.r13.toBitVec.toNat = hd ∧
        s.regs.r12.toBitVec = BitVec.ofNat 64 kk ∧
        Red.numArgsS y.σ.store y.a.i 0 = some kk ∧ Red.appFnS y.σ.store y.a.i = some hd ∧
        y.σ.store.viewE? hd = some (.const nm lsu) ∧ y.fe.findV y.σ.store nm = some c ∧
        CRecAt y.x.env c s.regs.rax.toBitVec s.regs.rdx.toBitVec ∧ φc ≤ y.φ
    | .cv kk v σ1 x1 φ1 => fun s => Ent W K nua n y t ∧ FrR t (pk t []) s ∧
        s.regs.rbx.toBitVec.toNat = y.a.i ∧ s.regs.rax.toBitVec.toNat = v ∧
        s.regs.r12.toBitVec = BitVec.ofNat 64 kk ∧
        Red.numArgsS σ1.store y.a.i 0 = some kk ∧ LiveE σ1.store y.a.i ∧ HeadK y v σ1 ∧ Stp y σ1 x1 φ1 ∧
        KAcc _ y.S y.B x1 ∧ LiveE σ1.store v
    | .wm σ x φ v k ws i cur => fun s => Ent W K nua n y t ∧ FrR t (bb t k) s ∧ Stp y σ x φ ∧ HeadK y v σ ∧
        KAcc _ y.S y.B x ∧ y.lim.toNat + bufSz k ≤ (pk t []).toNat ∧
        s.regs.rbx.toBitVec.toNat = y.a.i ∧ s.regs.rcx.toBitVec.toNat = cur ∧ s.regs.rdx.toBitVec.toNat = i ∧
        s.regs.rsi.toBitVec = bb t k ∧ s.regs.r13.toBitVec = bb t k ∧ s.regs.r12.toBitVec.toNat = k ∧
        Red.numArgsS σ.store cur 0 = some i ∧ 1 ≤ i ∧ i + ws.length = k ∧
        Red.appArgsAccS σ.store cur (ws.map BitVec.toNat) = Red.appArgsAccS σ.store y.a.i [] ∧
        LiveE σ.store v ∧ LiveE σ.store cur
    | .mk σ σ1 x φ v ws j a => fun s => Ent W K nua n y t ∧ FrR t (bb t ws.length) s ∧ Stp y σ x φ ∧
        HeadK y v σ1 ∧ KAcc _ y.S y.B x ∧ y.lim.toNat + bufSz ws.length ≤ (pk t []).toNat ∧
        s.regs.rbx.toBitVec.toNat = j ∧ s.regs.rax.toBitVec.toNat = a ∧
        s.regs.r13.toBitVec = bb t ws.length ∧ s.regs.r12.toBitVec.toNat = ws.length ∧ j < ws.length ∧
        Red.appArgsAccS σ1.store y.a.i [] = some (ws.map BitVec.toNat) ∧
        Red.mkAppNF2 v (ws.map BitVec.toNat) σ1 = Red.mkAppNF2 a ((ws.drop j).map BitVec.toNat) σ ∧
        (∀ c ∈ ws, LiveE σ.store c.toNat) ∧ LiveE σ.store a ∧ LiveE σ.store v ∧ σ1.store.Ext σ.store ∧ LiveE σ1.store v ∧
        (∀ (k0 hd : Nat) (pre : List Handle), Red.numArgsS σ1.store v 0 = some k0 → Red.appFnS σ1.store v = some hd →
          Red.appArgsAccS σ1.store v [] = some pre →
          Red.numArgsS σ.store a 0 = some (k0 + j) ∧ Red.appFnS σ.store a = some hd ∧
          Red.appArgsAccS σ.store a [] = some (pre ++ (ws.take j).map BitVec.toNat))
    | .kwT2m σ x φ mf A v ws => fun s => Pr W K L nua n y t σ x φ mf A v ws s ∧ y.e = false ∧
        ConLecheX86.F2.Prove.Kept.smallU x.img.us A = true
    | .kwCall σ x φ mf A v ws => fun s => Pr W K L nua n y t σ x φ mf A v ws s
    | .k0 σ x φ v => fun s => Ent W K nua n y t ∧ FrR t (pk t []) s ∧ Made y σ x φ v ∧ KAcc _ y.S y.B x ∧
        s.regs.rax.toBitVec.toNat = v ∧ LiveE σ.store v
    | .nl σ x φ A v ws => fun s => Ent W K nua n y t ∧ FrR t (bb t ws.length) s ∧ Made y σ x φ A ∧
        KAcc _ y.S y.B x ∧ s.regs.rbx.toBitVec.toNat = A ∧ s.regs.rdi.toBitVec.toNat = v ∧ LiveE σ.store A ∧
        y.lim.toNat + bufSz ws.length ≤ (pk t []).toNat
    | .go σ x φ mf A v ws => fun s => ∃ f σ2 x2 φ2 ty body, Ent W K nua n y t ∧ Made y σ2 x2 φ2 A ∧
        φ + 3 ≤ φ2 ∧ σ.store.viewE? v = some (.lam ty body) ∧
        ConLecheX86.F2.Prove.F7.WhnfCore.Com W K n f (yv y σ2 x2 (φ2 - 1) A) t σ x φ [] (bb t ws.length)
          (ConLecheX86.F2.Prove.F7.WhnfCore.peelRest L y.fe y.e (K y.fe f y.e) y.a.d false mf [] A body (hs ws) 1)
          s ∧
        s.regs.rbx.toBitVec.toNat = A ∧ s.regs.r13.toBitVec = bb t ws.length ∧ φ ≤ mf ∧ AppA σ A v ws ∧
        y.lim.toNat + bufSz ws.length ≤ (pk t []).toNat
    | .hit σ x φ A r ws => fun s => ∃ f σ2 x2 φ2, Ent W K nua n y t ∧ Made y σ2 x2 φ2 A ∧ φ + 3 ≤ φ2 ∧
        ConLecheX86.F2.Prove.F7.WhnfCore.Com W K n f (yv y σ2 x2 (φ2 - 1) A) t σ x φ [] (bb t ws.length)
          (ConLecheX86.F2.Prove.F7.WhnfCore.finH L y.fe y.e false [] r) s ∧
        s.regs.rax.toBitVec.toNat = r ∧ LiveE σ.store r ∧ 1 ≤ ws.length ∧ y.lim.toNat + bufSz ws.length ≤ (pk t []).toNat
    | .tail σ x φ a => fun s => Ent W K nua n y t ∧ FrR t (pk t []) s ∧ Made y σ x φ a ∧ KAcc _ y.S y.B x ∧
        s.regs.rdi.toBitVec.toNat = a ∧ LiveE σ.store a
    | .none σ x φ => fun s => Ent W K nua n y t ∧ FrR t (pk t []) s ∧
        unfoldDefinitionHF2 y.fe y.a.i y.σ = .ok (none, σ) ∧ Stp y σ x φ ∧ KAcc _ y.S y.B x
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
          ((uaC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K nua n).pre y t.noMem ∗ R))
    | .sl .. | .sd .. => fun _ => SepProp.Satisfies (Mem0 W y R ra t y.x y.φ)
    | .ek _ _ _ _ _ φc => fun _ => SepProp.Satisfies (Mem0 W y R ra t y.x φc)
    | .cv _ _ _ x1 φ1 => fun _ => SepProp.Satisfies (Mem0 W y R ra t x1 φ1)
    | .wm _ x φ v k ws i _ => fun _ => SepProp.Satisfies (∃∗ l : Loc,
        ⌜l.w16.toNat = k ∧ l.w24.toNat = bufSz k ∧ l.w32.toNat = v⌝ ∗
        (Fr ra t y.a.d false l [] ∗
          (memRegion (bb t k) (4 * i) ∗ Buf (bb t k + BitVec.ofNat 64 (4 * i)) ws (bufSz k - 4 * i)) ∗
          (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗
            memRegion y.lo ((bb t k).toNat - y.lo.toNat)) ∗ R))
    | .mk _ _ x φ v ws _ _ => fun _ => SepProp.Satisfies (MemB W y R ra t x φ v ws)
    | .kwT2m _ x φ _ _ v ws | .kwCall _ x φ _ _ v ws | .go _ x φ _ _ v ws
    | .nl _ x φ _ v ws => fun _ => SepProp.Satisfies (MemB W y R ra t x φ v ws)
    | .hit _ x φ _ _ ws => fun _ => SepProp.Satisfies (∃∗ l : Loc, ⌜l.w24.toNat = bufSz ws.length⌝ ∗
        (Fr ra t y.a.d false l [] ∗ Buf (bb t ws.length) ws (bufSz ws.length) ∗
          (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗
            memRegion y.lo ((bb t ws.length).toNat - y.lo.toNat)) ∗ R))
    | .k0 _ x φ _ | .tail _ x φ _ | .none _ x φ => fun _ => SepProp.Satisfies (Mem0 W y R ra t x φ)
  meas
    | .entry => fun _ => 2 ^ 200
    | .sl cur _ => fun _ => 2 ^ 190 + cur
    | .sd .. => fun _ => 2 ^ 189
    | .ek .. => fun _ => 2 ^ 188
    | .cv .. => fun _ => 2 ^ 187
    | .wm _ _ _ _ _ _ i _ => fun _ => 2 ^ 180 + i
    | .mk _ _ _ _ _ ws j _ => fun _ => 2 ^ 170 + (ws.length - j)
    | .kwT2m .. => fun _ => 2 ^ 160
    | .kwCall .. => fun _ => 2 ^ 140
    | .k0 .. | .nl .. => fun _ => 2 ^ 130
    | .go .. | .hit .. | .tail .. | .none .. => fun _ => 0

end Cuts

end ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts
