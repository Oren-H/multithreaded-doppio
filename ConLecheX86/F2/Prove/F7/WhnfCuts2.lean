import ConLecheX86.F2.Prove.F7.WhnfBase2
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.Prove.Store.WordsAt
import X86WP.Loop.Tactic
import X86WP.Heap.Narrow
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.Hand.Prove.F7.WhnfUaCall
import ConLecheX86.F2.Prove.F7.ReduceNatBase
import ConLecheX86.F2.Prove.F7.ReduceNatBinBase
import ConLecheX86.F2.Prove.F7.NatTest
import ConLecheX86.Hand.Prove.F7.ProjLazyAppBase
import ConLecheX86.F2.Models.Head.Machine
import ConLecheX86.F2.Prove.F7.Infer.AppMem

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche

namespace ConLecheX86.F2.Prove.F7.Whnf
open_if_ns ConLecheX86.Prove.F7.Whnf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

open_if_ns ConLecheX86.F2.Prove.F7

variable (V : KView) (K : EnvV → Nat → Bool → KnotH) [XHost]

/-! ## The cut table -/

/-- **`whnf`'s body**: a closed term is run by `run`; an open one, or one for which `run` has no room, goes through the loop. -/
noncomputable def bodyR (run : Handle → RM (Option (Handle × Bool))) (k : KnotH) (fe : EnvV) (d : Nat) (i : Handle) : RM Handle := do
  let loop : RM Handle := M3c.whnfLoopFHF2 k fe d ConLecheX86.Link.RoundBudget.ownRounds i
  if (← ConLecheX86.Link.Head.lbrM i) = 0 then
    match ← run i with
    | some (v, _) => pure v
    | none => loop
  else loop

section BodyR

variable {run : Handle → RM (Option (Handle × Bool))} {probe : Handle → RM (Option Handle)} {put : Handle → Handle → RM Unit} {k : KnotH} {fe : EnvV}
  {d : Nat} {i : Handle} {σ σ₁ σ₂ : RState}

omit [XHost] in
theorem slot_miss (h : σ.store.isWhnfEasy i = false) (hp : probe i σ = .ok (none, σ₁)) :
    slotH probe put (bodyR run k fe d) i σ = (do let r ← bodyR run k fe d i; put i r; pure r : RM Handle) σ₁ := by
  simp [slotH, h, hp, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.pure, Except.bind]

omit [XHost] in
/-- An open term: the loop. -/
theorem slot_open (h : σ.store.isWhnfEasy i = false) (hp : probe i σ = .ok (none, σ₁)) (hl : σ₁.store.lbr i ≠ 0) :
    slotH probe put (bodyR run k fe d) i σ = tailH k fe d put i ConLecheX86.Link.RoundBudget.ownRounds i σ₁ := by
  rw [slot_miss h hp]
  simp [bodyR, ConLecheX86.Link.Head.lbrM, hl, tailH, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.pure, Except.bind]

omit [XHost] in
theorem slot_noroom (h : σ.store.isWhnfEasy i = false) (hp : probe i σ = .ok (none, σ₁)) (hl : σ₁.store.lbr i = 0) (hr : run i σ₁ = .ok (none, σ₂)) :
    slotH probe put (bodyR run k fe d) i σ = tailH k fe d put i ConLecheX86.Link.RoundBudget.ownRounds i σ₂ := by
  rw [slot_miss h hp]
  simp [bodyR, ConLecheX86.Link.Head.lbrM, hl, hr, tailH, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.pure,
    Except.bind]

omit [XHost] in
theorem slot_run {v : Handle} {b : Bool} (h : σ.store.isWhnfEasy i = false) (hp : probe i σ = .ok (none, σ₁)) (hl : σ₁.store.lbr i = 0)
    (hr : run i σ₁ = .ok (some (v, b), σ₂)) : slotH probe put (bodyR run k fe d) i σ = putRet put i v σ₂ := by
  rw [slot_miss h hp]
  simp [bodyR, ConLecheX86.Link.Head.lbrM, hl, hr, putRet, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.pure,
    Except.bind]

end BodyR

structure WR where
  t : Handle
  d : Nat

def resWR (v : Option (Handle × Bool)) (σ' : RState) (s : MachineData) : Prop :=
  match v with
  | none => s.regs.rax.toBitVec.toNat = 0
  | some (h, _) => s.regs.rax.toBitVec.toNat = h ∧ LiveE σ'.store h

/-- **The run of a closed term**, as `whnf` calls it: `rdx` = 0, no field is wanted. -/
def runC (m : EnvV → Bool → Nat → Handle → RM (Option (Handle × Bool))) (nw f : Nat) : Contract (KArgs V WR) :=
  rmC V { regs := fun σ x t => t.regs.rdi.toBitVec.toNat = x.t ∧ t.regs.rsi.toBitVec.toNat = x.d ∧ t.regs.rdx.toBitVec.toNat = 0 ∧ LiveE σ.store x.t ∧
            σ.store.lbr x.t = 0,
          res := resWR, need := nw } (fun x fe e => m fe e x.d x.t) f

omit [XHost] in
/-- A node's stored range, as the 16-bit test reads it. -/
theorem lbr_test {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hl : LiveE st h) :
    (BitVec.setWidth 16 (img.us.getD h 0#32 >>> 16) = 0#16 ↔ st.lbr h = 0) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hl
  have h1 := ConLecheX86.F2.Prove.F7.Infer.Body.App.rng_lbr hok hv
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth] at h1
  have h2 := (img.us.getD h 0#32 >>> 16).isLt
  constructor
  · intro hz
    have := congrArg BitVec.toNat hz
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this; lia
  · intro h0
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia

inductive Cut (V : KView) where
  | entry
  /-- `whnf__full`: the term is not easy, `S_FUEL` is one below the entry's value -/
  | full
  /-- the loop head: rank `f + 1`, the model state, the image, `S_FUEL`, the model loop's fuel, the current
  handle -/
  | loop (f : Nat) (σc : RState) (xc : KImg V) (φc mf cur : Nat)
  /-- `whnf__wc`, after a `whnf_core` answer `v1` on `cur` at the model state `σc` (from the loop head or from
  `whnf_core_ua`): rank `f + 1`, the model loop's fuel `mf + 1` at `cur`, the state, image and `S_FUEL` after the
  answer -/
  | wc (f : Nat) (σc : RState) (cur mf : Nat) (σ1 : RState) (x1 : KImg V) (φ1 v1 : Nat)
  /-- `whnf__rn`: the same ghost as at `whnf__wc`, the answer `v1` in `r13` -/
  | rn (f : Nat) (σc : RState) (cur mf : Nat) (σ1 : RState) (x1 : KImg V) (φ1 v1 : Nat)
  /-- `whnf__unfold`: after `reduceNatHMkF2`'s `none` on `v1` at `σ1`, the state, image and `S_FUEL` after it -/
  | unf (f : Nat) (σc : RState) (cur mf : Nat) (σ1 : RState) (v1 : Nat) (σ2 : RState) (x2 : KImg V) (φ2 : Nat)
  /-- `whnf__put`: the model state, the image, `S_FUEL`, the answer (in `eax`) -/
  | put (σp : RState) (xp : KImg V) (φp v : Nat)

/-- What holds at the loop head besides the memory. -/
def LoopPre (probeW : EnvV → Bool → Handle → RM (Option Handle))
    (putW : EnvV → Bool → Handle → Handle → RM Unit) (n : Nat) (y : KArgs V HD) (t : MachineData)
    (f : Nat) (σc : RState) (xc : KImg V) (φc mf cur : Nat) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.regs.rbx.toBitVec.toNat = y.a.i ∧ s.regs.r12.toBitVec.toNat = y.a.d ∧ s.regs.rbp.toBitVec.toNat = cur ∧
  t.regs.r14.toBitVec = y.S ∧ t.regs.r15.toBitVec = y.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  y.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea y.lo t.regs.rsp.toBitVec ∧
  y.lo.toNat + cStackSlack ≤ y.lim.toNat ∧ y.φ ≤ fuelTop ∧
  n = f + 1 ∧
  (K y.fe n y.e).whnf y.a.d y.a.i y.σ =
    tailH (K y.fe f y.e) y.fe y.a.d (putW y.fe y.e) y.a.i mf cur σc ∧
  KRep V y.fe xc σc ∧ KGeom V y.x xc ∧ y.σ.store.Ext σc.store ∧ φc + 1 ≤ y.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σc.store y.x.img xc.img ∧ φc ≤ 2 * mf ∧
  LiveE σc.store cur ∧ LiveE σc.store y.a.i ∧ KAcc V y.S y.B xc ∧ φc ≤ f

/-- What holds at `whnf__wc` besides the memory. -/
def WcPre (putW : EnvV → Bool → Handle → Handle → RM Unit) (n : Nat) (y : KArgs V HD) (t : MachineData)
    (f : Nat) (σc : RState) (cur mf : Nat) (σ1 : RState) (x1 : KImg V) (φ1 v1 : Nat) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.regs.rbx.toBitVec.toNat = y.a.i ∧ s.regs.r12.toBitVec.toNat = y.a.d ∧ s.regs.rax.toBitVec.toNat = v1 ∧
  t.regs.r14.toBitVec = y.S ∧ t.regs.r15.toBitVec = y.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  y.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea y.lo t.regs.rsp.toBitVec ∧
  y.lo.toNat + cStackSlack ≤ y.lim.toNat ∧ y.φ ≤ fuelTop ∧
  n = f + 1 ∧
  (K y.fe n y.e).whnf y.a.d y.a.i y.σ =
    tailH (K y.fe f y.e) y.fe y.a.d (putW y.fe y.e) y.a.i (mf + 1) cur σc ∧
  (K y.fe f y.e).whnfCore false y.a.d cur σc = .ok (v1, σ1) ∧
  KRep V y.fe x1 σ1 ∧ KGeom V y.x x1 ∧ y.σ.store.Ext σ1.store ∧ φ1 + 1 ≤ y.φ ∧
  ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ1.store y.x.img x1.img ∧ φ1 ≤ 2 * mf ∧
  LiveE σ1.store v1 ∧ LiveE σ1.store y.a.i ∧ KAcc V y.S y.B x1 ∧ φ1 ≤ f

/-- What holds at `whnf__rn` besides the memory: `WcPre` with the answer in `r13`. -/
def RnPre (putW : EnvV → Bool → Handle → Handle → RM Unit) (n : Nat) (y : KArgs V HD) (t : MachineData)
    (f : Nat) (σc : RState) (cur mf : Nat) (σ1 : RState) (x1 : KImg V) (φ1 v1 : Nat) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.regs.rbx.toBitVec.toNat = y.a.i ∧ s.regs.r12.toBitVec.toNat = y.a.d ∧ s.regs.r13.toBitVec.toNat = v1 ∧
  t.regs.r14.toBitVec = y.S ∧ t.regs.r15.toBitVec = y.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  y.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea y.lo t.regs.rsp.toBitVec ∧
  y.lo.toNat + cStackSlack ≤ y.lim.toNat ∧ y.φ ≤ fuelTop ∧
  n = f + 1 ∧
  (K y.fe n y.e).whnf y.a.d y.a.i y.σ =
    tailH (K y.fe f y.e) y.fe y.a.d (putW y.fe y.e) y.a.i (mf + 1) cur σc ∧
  (K y.fe f y.e).whnfCore false y.a.d cur σc = .ok (v1, σ1) ∧
  KRep V y.fe x1 σ1 ∧ KGeom V y.x x1 ∧ y.σ.store.Ext σ1.store ∧ φ1 + 1 ≤ y.φ ∧
  ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ1.store y.x.img x1.img ∧ φ1 ≤ 2 * mf ∧
  LiveE σ1.store v1 ∧ LiveE σ1.store y.a.i ∧ KAcc V y.S y.B x1 ∧ φ1 ≤ f

/-- What holds at `whnf__unfold` besides the memory: the answer `v1` in `r13`, and `reduceNatHMkF2`'s `none` on it. -/
def UnfPre (putW : EnvV → Bool → Handle → Handle → RM Unit) (n : Nat) (y : KArgs V HD) (t : MachineData)
    (f : Nat) (σc : RState) (cur mf : Nat) (σ1 : RState) (v1 : Nat) (σ2 : RState) (x2 : KImg V) (φ2 : Nat)
    (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.regs.rbx.toBitVec.toNat = y.a.i ∧ s.regs.r12.toBitVec.toNat = y.a.d ∧ s.regs.r13.toBitVec.toNat = v1 ∧
  t.regs.r14.toBitVec = y.S ∧ t.regs.r15.toBitVec = y.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  y.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea y.lo t.regs.rsp.toBitVec ∧
  y.lo.toNat + cStackSlack ≤ y.lim.toNat ∧ y.φ ≤ fuelTop ∧
  n = f + 1 ∧
  (K y.fe n y.e).whnf y.a.d y.a.i y.σ =
    tailH (K y.fe f y.e) y.fe y.a.d (putW y.fe y.e) y.a.i (mf + 1) cur σc ∧
  (K y.fe f y.e).whnfCore false y.a.d cur σc = .ok (v1, σ1) ∧
  M3c.reduceNatHMkF2 (K y.fe f y.e) y.fe y.a.d v1 σ1 = .ok (none, σ2) ∧
  KRep V y.fe x2 σ2 ∧ KGeom V y.x x2 ∧ y.σ.store.Ext σ2.store ∧ φ2 + 1 ≤ y.φ ∧
  ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ2.store y.x.img x2.img ∧ φ2 ≤ 2 * mf ∧
  LiveE σ2.store v1 ∧ LiveE σ2.store y.a.i ∧ KAcc V y.S y.B x2 ∧ φ2 ≤ f

/-- What holds at `whnf__put` besides the memory. -/
def PutPre (putW : EnvV → Bool → Handle → Handle → RM Unit) (n : Nat) (y : KArgs V HD) (t : MachineData)
    (σp : RState) (xp : KImg V) (φp v : Nat) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.regs.rbx.toBitVec.toNat = y.a.i ∧ s.regs.rax.toBitVec.toNat = v ∧
  t.regs.r14.toBitVec = y.S ∧ t.regs.r15.toBitVec = y.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  y.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea y.lo t.regs.rsp.toBitVec ∧
  y.lo.toNat + cStackSlack ≤ y.lim.toNat ∧ y.φ ≤ fuelTop ∧
  (K y.fe n y.e).whnf y.a.d y.a.i y.σ = putRet (putW y.fe y.e) y.a.i v σp ∧
  KRep V y.fe xp σp ∧ KGeom V y.x xp ∧ y.σ.store.Ext σp.store ∧ φp ≤ y.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σp.store y.x.img xp.img ∧
  LiveE σp.store v ∧ LiveE σp.store y.a.i ∧ KAcc V y.S y.B xp

def cuts (probeW : EnvV → Bool → Handle → RM (Option Handle))
    (putW : EnvV → Bool → Handle → Handle → RM Unit) (n : Nat) (y : KArgs V HD) (R : SepProp) (ra : Int64)
    (t : MachineData) : Cuts (Cut V) where
  lab
    | .entry => "whnf" | .full => "whnf__full" | .loop .. => "whnf__loop" | .wc .. => "whnf__wc"
    | .rn .. => "whnf__rn" | .unf .. => "whnf__unfold" | .put .. => "whnf__put"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (whnfC V K n).args y s ∧ (whnfC V K n).acc y s ∧
        RdOK s.regs.rsp.toBitVec 8
    | .full => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (whnfC V K n).args y s ∧ (whnfC V K n).acc y s ∧
        RdOK s.regs.rsp.toBitVec 8 ∧ 1 ≤ y.φ ∧ y.σ.store.isWhnfEasy y.a.i = false
    | .loop f σc xc φc mf cur => LoopPre V K probeW putW n y t f σc xc φc mf cur
    | .wc f σc cur mf σ1 x1 φ1 v1 => WcPre V K putW n y t f σc cur mf σ1 x1 φ1 v1
    | .rn f σc cur mf σ1 x1 φ1 v1 => RnPre V K putW n y t f σc cur mf σ1 x1 φ1 v1
    | .unf f σc cur mf σ1 v1 σ2 x2 φ2 => UnfPre V K putW n y t f σc cur mf σ1 v1 σ2 x2 φ2
    | .put σp xp φp v => PutPre V K putW n y t σp xp φp v
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((whnfC V K n).pre y t.noMem ∗ R))
    | .full => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells V y.S y.B y.x ∗ KnotWords y.S y.lim (y.φ - 1) y.e ∗
          memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R))
    | .loop _ _ xc φc _ _ => fun _ => SepProp.Satisfies (FrameW ra t y.σ.hm.w.deepSeen ∗
        ((KCells V y.S y.B xc ∗ KnotWords y.S y.lim φc y.e ∗
          memRegion y.lo ((t.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat)) ∗ R))
    | .wc _ _ _ _ _ x1 φ1 _ => fun _ => SepProp.Satisfies (FrameW ra t y.σ.hm.w.deepSeen ∗
        ((KCells V y.S y.B x1 ∗ KnotWords y.S y.lim φ1 y.e ∗
          memRegion y.lo ((t.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat)) ∗ R))
    | .rn _ _ _ _ _ x1 φ1 _ => fun _ => SepProp.Satisfies (FrameW ra t y.σ.hm.w.deepSeen ∗
        ((KCells V y.S y.B x1 ∗ KnotWords y.S y.lim φ1 y.e ∗
          memRegion y.lo ((t.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat)) ∗ R))
    | .unf _ _ _ _ _ _ _ x2 φ2 => fun _ => SepProp.Satisfies (FrameW ra t y.σ.hm.w.deepSeen ∗
        ((KCells V y.S y.B x2 ∗ KnotWords y.S y.lim φ2 y.e ∗
          memRegion y.lo ((t.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat)) ∗ R))
    | .put _ xp φp _ => fun _ => SepProp.Satisfies (FrameW ra t y.σ.hm.w.deepSeen ∗
        ((KCells V y.S y.B xp ∗ KnotWords y.S y.lim φp y.e ∗
          memRegion y.lo ((t.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 65
    | .full => fun _ => 2 ^ 64
    | .loop _ _ _ φc _ _ => fun _ => 3 * φc + 1
    | .wc _ _ _ _ _ _ φ1 _ => fun _ => 3 * φ1 + 3
    | .rn _ _ _ _ _ _ φ1 _ => fun _ => 3 * φ1 + 2
    | .unf _ _ _ _ _ _ _ _ φ2 => fun _ => 3 * φ2 + 1
    | .put .. => fun _ => 0

end ConLecheX86.F2.Prove.F7.Whnf
