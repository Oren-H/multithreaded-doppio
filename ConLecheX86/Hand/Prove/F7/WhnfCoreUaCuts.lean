import ConLecheX86.Hand.Prove.F7.WhnfCoreUaC
import ConLecheX86.F2.Prove.F7.WhnfCoreBase
import ConLecheX86.F2.Prove.Kept.PutView

open Kraken.X64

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
  /-- `whnf_core_ua__none0`: `unfold_def` is none, the frame not made. -/
  | none0
  /-- `whnf_core_ua__fr_k`: the head a constant `nm` with the level list `lsu`, its record a definition with as many
  level parameters, `φc` the fuel, the frame made. -/
  | fr (kk hd nm lsu : Nat) (cv : CValH) (av : Nat) (bv : ReducibilityHint) (φc : Nat)
  /-- `whnf_core_ua__cv_k`: the head's value `v` in `rax` at the state `σ1`, image `x1`, fuel `φ1`. -/
  | cv (kk v : Nat) (σ1 : RState) (x1 : KImg V) (φ1 : Nat)
  /-- `whnf_core_ua__wm`: `i` cells left to fill, `cur` the node whose argument goes to cell `i - 1`, `ws` the
  cells filled (cells `i ..`), `k` the spine's length. -/
  | wm (σ : RState) (x : KImg V) (φ : Nat) (v k : Nat) (ws : List (BitVec 32)) (i cur : Nat)
  /-- `whnf_core_ua__peel_l`: `i` binders of `v` peeled, `tb` the body reached, a λ with arguments left. -/
  | pl (σ : RState) (x : KImg V) (φ v : Nat) (ws : List (BitVec 32)) (tb i : Nat)
  /-- `whnf_core_ua__peel_end`: the same, no argument left or `tb` not a λ. -/
  | pe (σ : RState) (x : KImg V) (φ v : Nat) (ws : List (BitVec 32)) (tb i : Nat)
  /-- `whnf_core_ua__peel_done`: the peel's term `a` in `eax`, the buffer live. -/
  | pd (σ : RState) (x : KImg V) (φ a : Nat) (ws : List (BitVec 32))
  /-- `whnf_core_ua__k0`: no argument, the head's value `v` in `eax`. -/
  | k0 (σ : RState) (x : KImg V) (φ : Nat) (v : Nat)
  /-- `whnf_core_ua__nl`: the head's value `v` not a λ, nothing applied yet, the buffer live. -/
  | nl (σ : RState) (x : KImg V) (φ v : Nat) (ws : List (BitVec 32))
  /-- `whnf_core_ua__tail`: `a` the term `whnf_core` continues on (`rdi`). -/
  | tail (σ : RState) (x : KImg V) (φ : Nat) (a : Nat)
  | none (σ : RState) (x : KImg V) (φ : Nat)

section Cuts

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- The ghost of `whnf_core`'s call on `A` that the function continues as: the call's `S`, `B`, view, tower,
stack bounds and depth, the state `σ`, image `x` and fuel `φ` given, cheap `false`. -/
def yv {V : KView} (y : KArgs V HD) (σ : RState) (x : KImg V) (φ A : Nat) : KArgs V HFD :=
  ⟨y.S, y.B, y.fe, x, σ, φ, y.e, y.lo, y.lim, ⟨A, false, y.a.d⟩⟩

/-- The model facts kept from the entry to `σ`: the image `x` stands for `σ`, the geometry and the store grew,
the pads kept, the fuel `φ` not above the call's. -/
def Stp {V : KView} (y : KArgs V HD) (σ : RState) (x : KImg V) (φ : Nat) : Prop :=
  KRep V y.fe x σ ∧ KGeom V y.x x ∧ y.σ.store.Ext σ.store ∧ KPadsKept y.σ.store σ.store y.x.img x.img ∧ φ ≤ y.φ

/-- `A` was made: the fused unfolding answers `A` at `σ`, with the facts `Stp`. -/
def Made {V : KView} (y : KArgs V HD) (σ : RState) (x : KImg V) (φ A : Nat) : Prop :=
  unfoldFusedHF2 y.fe y.a.i y.σ = .ok (some A, σ) ∧ Stp y σ x φ

/-- The head's value is `v` at `σ1`: the fused term of `v` and the call's arguments at `σ1` is the unfolding's answer. -/
def HeadK {V : KView} (y : KArgs V HD) (v : Nat) (σ1 : RState) : Prop :=
  ∀ (args : List Handle) (r : Handle) (σ2 : RState), Red.appArgsAccS σ1.store y.a.i [] = some args →
    fusedTermHF2 y.a.i v args σ1 = .ok (r, σ2) → unfoldFusedHF2 y.fe y.a.i y.σ = .ok (some r, σ2)

/-- The entry's facts kept at every cut: the contract's arguments and access facts at the entry `t`, the
alignment, the stack guard passed (`rsp ≥ lim`). -/
def Ent (nua n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HD) (t : MachineData) : Prop :=
  t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (uaC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K nua n).args y t ∧
    (uaC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K nua n).acc y t ∧ y.lim.toNat ≤ t.regs.rsp.toBitVec.toNat

/-- The frame's registers: `rsp = sp`, `rbp` the frame's base, `r14`/`r15` as at the entry, DF clear, `Kept`. -/
def FrR (t : MachineData) (sp : BitVec 64) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = sp ∧ s.regs.rbp.toBitVec = fb t ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.df = false ∧ Kept t s

/-- The registers before the frame is made: every one the walk does not use as at the entry (`rdi = e`, `rdx = d`). -/
def Pre0 (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rdx = t.regs.rdx ∧ Kraken.X64.SysV.SavedRegs t s ∧
    s.df = false ∧ Kept t s

/-- The buffer's base for `k` cells. -/
abbrev bb (t : MachineData) (k : Nat) : BitVec 64 := pk t [] - BitVec.ofNat 64 (bufSz k)

/-- The state of the peel after `i` binders of the λ `v` (as at `whnf_core`'s own peel): `rdi = tb` the body reached,
`rsi = i`, `rbx` the application, `r12` the arguments' count, `r13` the buffer; the peel of `v`'s body from 1 is the peel of `tb` from `i`; the
fuel is 4 below the one at which `v` was found. -/
def PlP (nua n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HD) (t : MachineData) (σ : RState)
    (x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ v : Nat) (ws : List (BitVec 32)) (tb i : Nat)
    (s : MachineData) : Prop :=
  ∃ φ2 ty b, Ent W K nua n y t ∧ FrR t (bb t ws.length) s ∧ Stp y σ x φ2 ∧ φ + 4 ≤ φ2 ∧ HeadK y v σ ∧
    KAcc _ y.S y.B x ∧ y.lim.toNat + bufSz ws.length ≤ (pk t []).toNat ∧ s.regs.rdi.toBitVec.toNat = tb ∧
    s.regs.rsi.toBitVec.toNat = i ∧ s.regs.r13.toBitVec = bb t ws.length ∧ s.regs.r12.toBitVec.toNat = ws.length ∧
    1 ≤ i ∧ i ≤ ws.length ∧ LiveE σ.store tb ∧ (∀ c ∈ ws, LiveE σ.store c.toNat) ∧
    Red.appArgsAccS σ.store y.a.i [] = some (ws.map BitVec.toNat) ∧ σ.store.viewE? v = some (.lam ty b) ∧
    betaPeelHF2 y.a.i b 0 (ws.map BitVec.toNat).toArray 1 σ = betaPeelHF2 y.a.i tb 0 (ws.map BitVec.toNat).toArray i σ ∧
    s.regs.rbx.toBitVec.toNat = y.a.i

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

/-- The memory before the frame is made: the return address, the knot's cells and `S_FUEL` as at the entry, the free
stack below `t`'s `rsp`. -/
def Mem00 (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData) :
    SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗
      memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R

/-- **The cut table of `whnf_core_ua`** at rank `n`, for the call entered at `t` with the ghost `y`. -/
def cuts (nua n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HD) (R : SepProp) (ra : Int64)
    (t : MachineData) : Cuts (Cut (ConLecheX86.F2.Prove.F7.KView.withEnv W)) where
  lab
    | .entry => "whnf_core_ua" | .sl .. => "whnf_core_ua__sl_loop" | .sd .. => "whnf_core_ua__sl_done"
    | .none0 => "whnf_core_ua__none0" | .fr .. => "whnf_core_ua__fr_k" | .cv .. => "whnf_core_ua__cv_k" | .wm .. => "whnf_core_ua__wm"
    | .pl .. => "whnf_core_ua__peel_l" | .pe .. => "whnf_core_ua__peel_end" | .pd .. => "whnf_core_ua__peel_done"
    | .k0 .. => "whnf_core_ua__k0" | .nl .. => "whnf_core_ua__nl"
    | .tail .. => "whnf_core_ua__tail"
    | .none .. => "whnf_core_ua__none"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rdx = t.regs.rdx ∧
        Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (uaC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K nua n).args y s ∧
        (uaC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K nua n).acc y s ∧ RdOK s.regs.rsp.toBitVec 8
    | .sl cur m => fun s => Ent W K nua n y t ∧ Pre0 t s ∧
        s.regs.r8.toBitVec.toNat = cur ∧ s.regs.r9.toBitVec = BitVec.ofNat 64 m ∧
        Red.numArgsS y.σ.store y.a.i 0 = Red.numArgsS y.σ.store cur m ∧
        Red.appFnS y.σ.store y.a.i = Red.appFnS y.σ.store cur ∧ (∃ a b, y.σ.store.viewE? cur = some (.app a b)) ∧
        m + cur ≤ y.a.i
    | .sd kk hd => fun s => Ent W K nua n y t ∧ Pre0 t s ∧
        s.regs.r8.toBitVec.toNat = hd ∧ s.regs.r9.toBitVec = BitVec.ofNat 64 kk ∧
        Red.numArgsS y.σ.store y.a.i 0 = some kk ∧ Red.appFnS y.σ.store y.a.i = some hd ∧
        (y.σ.store.viewE? hd).isSome
    | .none0 => fun s => Ent W K nua n y t ∧ Pre0 t s ∧ unfoldFusedHF2 y.fe y.a.i y.σ = .ok (none, y.σ)
    | .fr kk hd nm lsu cv av bv φc => fun s => Ent W K nua n y t ∧ FrR t (pk t []) s ∧
        s.regs.rbx.toBitVec.toNat = y.a.i ∧ s.regs.r13.toBitVec.toNat = hd ∧
        s.regs.r12.toBitVec = BitVec.ofNat 64 kk ∧
        Red.numArgsS y.σ.store y.a.i 0 = some kk ∧ Red.appFnS y.σ.store y.a.i = some hd ∧
        y.σ.store.viewE? hd = some (.const nm lsu) ∧ y.fe.findV y.σ.store nm = some (.defnInfo cv av bv) ∧
        y.σ.store.lsLen? lsu = some cv.lps.length ∧ φc ≤ y.φ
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
    | .pl σ x φ v ws tb i => fun s => PlP W K nua n y t σ x φ v ws tb i s ∧ i < ws.length ∧
        ∃ ty b, σ.store.viewE? tb = some (.lam ty b)
    | .pe σ x φ v ws tb i => fun s => PlP W K nua n y t σ x φ v ws tb i s ∧
        (i = ws.length ∨ (i < ws.length ∧ ∃ tv, σ.store.viewE? tb = some tv ∧ ∀ ty b, tv ≠ .lam ty b))
    | .pd σ x φ a ws => fun s => ∃ φ2, Ent W K nua n y t ∧ FrR t (bb t ws.length) s ∧ Made y σ x φ2 a ∧ φ + 4 ≤ φ2 ∧
        KAcc _ y.S y.B x ∧ s.regs.rax.toBitVec.toNat = a ∧ LiveE σ.store a ∧
        y.lim.toNat + bufSz ws.length ≤ (pk t []).toNat
    | .k0 σ x φ v => fun s => Ent W K nua n y t ∧ FrR t (pk t []) s ∧ Made y σ x φ v ∧ KAcc _ y.S y.B x ∧
        s.regs.rax.toBitVec.toNat = v ∧ LiveE σ.store v
    | .nl σ x φ v ws => fun s => Ent W K nua n y t ∧ FrR t (bb t ws.length) s ∧ Stp y σ x φ ∧ HeadK y v σ ∧
        KAcc _ y.S y.B x ∧ s.regs.rdi.toBitVec.toNat = v ∧ s.regs.r13.toBitVec = bb t ws.length ∧
        s.regs.r12.toBitVec.toNat = ws.length ∧ 1 ≤ ws.length ∧ (∀ c ∈ ws, LiveE σ.store c.toNat) ∧
        Red.appArgsAccS σ.store y.a.i [] = some (ws.map BitVec.toNat) ∧
        (∃ tv, σ.store.viewE? v = some tv ∧ ∀ ty b, tv ≠ .lam ty b) ∧
        y.lim.toNat + bufSz ws.length ≤ (pk t []).toNat
    | .tail σ x φ a => fun s => Ent W K nua n y t ∧ FrR t (pk t []) s ∧ Made y σ x φ a ∧ KAcc _ y.S y.B x ∧
        s.regs.rdi.toBitVec.toNat = a ∧ LiveE σ.store a
    | .none σ x φ => fun s => Ent W K nua n y t ∧ FrR t (pk t []) s ∧
        unfoldFusedHF2 y.fe y.a.i y.σ = .ok (none, σ) ∧ Stp y σ x φ ∧ KAcc _ y.S y.B x
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
          ((uaC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K nua n).pre y t.noMem ∗ R))
    | .sl .. | .sd .. | .none0 => fun _ => SepProp.Satisfies (Mem00 W y R ra t)
    | .fr _ _ _ _ _ _ _ φc => fun _ => SepProp.Satisfies (Mem0 W y R ra t y.x φc)
    | .cv _ _ _ x1 φ1 => fun _ => SepProp.Satisfies (Mem0 W y R ra t x1 φ1)
    | .wm _ x φ v k ws i _ => fun _ => SepProp.Satisfies (∃∗ l : Loc,
        ⌜l.w16.toNat = k ∧ l.w24.toNat = bufSz k ∧ l.w32.toNat = v⌝ ∗
        (Fr ra t y.a.d false l [] ∗
          (memRegion (bb t k) (4 * i) ∗ Buf (bb t k + BitVec.ofNat 64 (4 * i)) ws (bufSz k - 4 * i)) ∗
          (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗
            memRegion y.lo ((bb t k).toNat - y.lo.toNat)) ∗ R))
    | .pl _ x φ v ws _ _ | .pe _ x φ v ws _ _ | .nl _ x φ v ws => fun _ => SepProp.Satisfies (MemB W y R ra t x φ v ws)
    | .pd _ x φ _ ws => fun _ => SepProp.Satisfies (∃∗ l : Loc, ⌜l.w24.toNat = bufSz ws.length⌝ ∗
        (Fr ra t y.a.d false l [] ∗ Buf (bb t ws.length) ws (bufSz ws.length) ∗
          (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗
            memRegion y.lo ((bb t ws.length).toNat - y.lo.toNat)) ∗ R))
    | .k0 _ x φ _ | .tail _ x φ _ | .none _ x φ => fun _ => SepProp.Satisfies (Mem0 W y R ra t x φ)
  meas
    | .entry => fun _ => 2 ^ 200
    | .sl cur _ => fun _ => 2 ^ 190 + cur
    | .sd .. => fun _ => 2 ^ 189
    | .none0 => fun _ => 0
    | .fr .. => fun _ => 2 ^ 188
    | .cv .. => fun _ => 2 ^ 187
    | .wm _ _ _ _ _ _ i _ => fun _ => 2 ^ 180 + i
    | .pl _ _ _ _ ws _ i => fun _ => 2 ^ 170 + (ws.length - i)
    | .pe .. => fun _ => 2 ^ 160
    | .pd .. => fun _ => 2 ^ 140
    | .k0 .. | .nl .. => fun _ => 2 ^ 130
    | .tail .. | .none .. => fun _ => 0

end Cuts

end ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts
