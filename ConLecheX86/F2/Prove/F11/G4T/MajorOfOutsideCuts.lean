import ConLecheX86.F2.Prove.F11.G4T.MajorOfOutModel
import ConLecheX86.F2.Prove.F11.G4T.MajorOfMem
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorOf
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F7.KFacts
import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.MSpec
import ConLecheX86.F2.Prove.F11.G4T.MajorOfModel
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf.Out
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.IbTargetMajorOf ConLecheX86.Prove.F11.G4T.IbTargetMajorOf.Out

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf
open ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorOf (code code_eq_text)

/-- A give-up's memory: the frame `R` beside anything. -/
theorem any_rest {P Q R : SepProp} {m : DataMem} (h : P ⊢ R ∗ Q) (hm : m ⊨ P) : m ⊨ anyHeap ∗ R := by
  have h1 := SepProp.Satisfies.mono h hm
  rw [SepProp.sepConj_comm] at h1
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) h1

/-! ## The ghosts and the cuts -/

/-- What `ib_nest_container` answered: the parameter count `n`, the constructors `cs`, the CTS record at `cA`, the
room's top `rt1` after it, the state `σ1` it left. -/
structure NCG where
  n : Nat
  cs : List (CValH × Nat)
  cA : BitVec 64
  rt1 : BitVec 64
  σ1 : RState

/-- The reduction state at a cut: the image, the model state, the fuel. -/
structure KSt (T : TierI) where
  x : KImg T.V
  σ : RState
  φ : Nat

inductive OCut (T : TierI)
  | outside
  | closed (c : NCG) (k : KSt T)
  | names (c : NCG) (k : KSt T) (old : List (BitVec 32))
  | any (c : NCG) (k : KSt T) (σ2 : RState)

variable [XHost] (T : TierI)

/-- The stack frame and the slots at `b` after `ib_nest_container` (`40(b)` = `nPc`, `56(b)` = the CTS; `32(b)` is
`w32`: free, then the names list `N`). -/
def Slots (a : IArgs T Args) (ra : Int64) (t : MachineData) (g : Sp) (c : NCG) (w32 : SepProp) (b : BitVec 64) :
    SepProp :=
  FrameF ra t b ∗ ((b + 56#64) ↦₆₄ c.cA) ∗ ((b + 48#64) ↦₆₄ BitVec.ofNat 64 a.a.mty) ∗
    ((b + 40#64) ↦₆₄ BitVec.ofNat 64 c.n) ∗ w32 ∗ ((b + 24#64) ↦₆₄ BitVec.ofNat 64 g.hd) ∗
    ((b + 16#64) ↦₆₄ a.a.fvA) ∗ ((b + 8#64) ↦₆₄ BitVec.ofNat 64 a.a.pfvs.length) ∗ (b ↦₆₄ a.a.pfA) ∗
    memRegion a.lo (b.toNat - a.lo.toNat)

/-- The records after `ib_nest_container`: the argument records, the TMAJ's 64 bytes, the list `A` and its pad, the
bytes `ib_nest_container` made (its CTS at `cA`), the caller's frame. -/
def Recs (a : IArgs T Args) (g : Sp) (c : NCG) (R : SepProp) : SepProp :=
  cells a.a ∗ memRegion a.rt 64 ∗ IbList (a.rt + 64#64) (g.args.map (BitVec.ofNat 32)) ∗
    memRegion (a.rt + 64#64 + BitVec.ofNat 64 (4 * g.args.length))
      (round8 (4 * g.args.length) - 4 * g.args.length) ∗
    ConLecheX86.F2.Prove.F11.Nest.CtsOut (ConLecheX86.F2.Prove.F11.Nest.LpsEnv a.a.E) (topA a.rt g.args.length) c.rt1 c.cA c.cs ∗ R

def CMem (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (g : Sp) (c : NCG) (k : KSt T)
    (b : BitVec 64) : SepProp :=
  Slots T a ra t g c (memRegion (b + 32#64) 8) b ∗ F7.KCells T.V a.S a.B k.x ∗ KnotWords a.S a.lim k.φ false ∗
    IbRoom a.S a.rb c.rt1 a.rl ∗ Recs T a g c R

/-- The names list's top: `N = rt1`, `round8 (4 k)` bytes. -/
abbrev topN (c : NCG) (kk : Nat) : BitVec 64 := c.rt1 + BitVec.ofNat 64 (round8 (4 * kk))

def NMem (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (g : Sp) (c : NCG) (k : KSt T)
    (vs : List (BitVec 32)) (b : BitVec 64) : SepProp :=
  Slots T a ra t g c ((b + 32#64) ↦₆₄ c.rt1) b ∗ F7.KCells T.V a.S a.B k.x ∗ KnotWords a.S a.lim k.φ false ∗
    IbRoom a.S a.rb (topN c a.a.p.k) a.rl ∗ IbList c.rt1 vs ∗
    memRegion (c.rt1 + BitVec.ofNat 64 (4 * a.a.p.k)) (round8 (4 * a.a.p.k) - 4 * a.a.p.k) ∗ Recs T a g c R

def Fix (a : IArgs T Args) (g : Sp) : Prop :=
  g.I < 2 ^ 32 ∧ SpOK a.σ.store a.a.mty g ∧ IbRoomOK a.rb (topA a.rt g.args.length) a.rl ∧
    (topA a.rt g.args.length).toNat = a.rt.toNat + 64 + round8 (4 * g.args.length) ∧
    model T a.a a.fe a.σ = @outsideM RState T.I a.a.mode a.fe a.a.p a.a.pfvs g.args g.I g.us a.σ

def NcOK (a : IArgs T Args) (g : Sp) (c : NCG) : Prop :=
  (∃ q, a.σ.store.decodeN q = some ConLeche.quotName ∧ g.I ≠ q) ∧
    @nestContainer RState T.I a.fe g.I a.σ = .ok (some (c.n, c.cs), c.σ1) ∧ c.n ≤ g.args.length ∧
    c.n < 2 ^ 32 ∧ IbRoomOK a.rb c.rt1 a.rl ∧ (topA a.rt g.args.length).toNat ≤ c.rt1.toNat ∧
    a.σ.store.Ext c.σ1.store ∧ c.cs.length < 2 ^ 32 ∧ (∀ c' ∈ c.cs, 3 * c'.2 < 2 ^ 32)

/-- The reduction state at a cut stands for its model state, and grew from the entry's; next to `IGeom`, the env image is the entry's (`majorOfC`'s exit fact `x'.env = a.x.env`). -/
def KOK (a : IArgs T Args) (k : KSt T) : Prop :=
  KRep T.V a.fe k.x k.σ ∧ (IGeom T a.x k.x ∧ k.x.env = a.x.env) ∧ KAcc T.V a.S a.B k.x ∧ a.σ.store.Ext k.σ.store ∧
    k.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store k.σ.store a.x.img k.x.img

def CRegs (a : IArgs T Args) (g : Sp) (c : NCG) (k : KSt T) (s : MachineData) : Prop :=
  s.regs.rbx.toBitVec = a.a.pA ∧ s.regs.rbp.toBitVec = a.rt ∧ s.regs.r12.toBitVec = a.rt + 64#64 ∧
    s.regs.r13.toBitVec.toNat ≤ c.n ∧
    ((g.args.take c.n).take s.regs.r13.toBitVec.toNat).allM (@closedF RState T.I a.a.p.nP) c.σ1 = .ok (true, k.σ)

/-- The names the function writes: `MS_NAME` of each member (the low half of word `5 t` of the member array). -/
def nmw (a : IArgs T Args) : List (BitVec 32) := (List.range a.a.p.k).map fun j => lo32 a.a.mw (5 * j)

def NRegs (a : IArgs T Args) (g : Sp) (c : NCG) (k : KSt T) (old : List (BitVec 32)) (s : MachineData) : Prop :=
  s.regs.rbx.toBitVec = a.a.pA ∧ s.regs.rbp.toBitVec = a.rt ∧ s.regs.r12.toBitVec = a.rt + 64#64 ∧
    s.regs.rax.toBitVec = c.rt1 ∧ s.regs.rdi.toBitVec.toNat = a.a.p.k ∧ s.regs.rcx.toBitVec.toNat ≤ a.a.p.k ∧
    s.regs.rsi.toBitVec = shMembers a.a.hdr + BitVec.ofNat 64 (40 * s.regs.rcx.toBitVec.toNat) ∧
    old.length = a.a.p.k ∧ IbRoomOK a.rb (topN c a.a.p.k) a.rl ∧
    (topN c a.a.p.k).toNat = c.rt1.toNat + round8 (4 * a.a.p.k) ∧
    (g.args.take c.n).allM (@closedF RState T.I a.a.p.nP) c.σ1 = .ok (true, k.σ)

def ARegs (a : IArgs T Args) (g : Sp) (c : NCG) (k : KSt T) (σ2 : RState) (s : MachineData) : Prop :=
  s.regs.rbx.toBitVec = a.a.pA ∧ s.regs.rbp.toBitVec = a.rt ∧ s.regs.r12.toBitVec = a.rt + 64#64 ∧
    s.regs.r13.toBitVec.toNat ≤ c.n ∧ IbRoomOK a.rb (topN c a.a.p.k) a.rl ∧
    (topN c a.a.p.k).toNat = c.rt1.toNat + round8 (4 * a.a.p.k) ∧
    (g.args.take c.n).allM (@closedF RState T.I a.a.p.nP) c.σ1 = .ok (true, σ2) ∧
    ((g.args.take c.n).take s.regs.r13.toBitVec.toNat).anyM (@nestOcc RState T.I a.a.p.memberNames 0 0) σ2 =
      .ok (false, k.σ) ∧ a.σ.store.Ext σ2.store

variable (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)

/-- **The cut table of the outside arm.** -/
def cuts (nd : Nat) (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (g : Sp) : Cuts (OCut T) where
  lab
    | .outside => "ib_target_major_of__outside"
    | .closed _ _ => "ib_target_major_of__closed"
    | .names _ _ _ => "ib_target_major_of__names"
    | .any _ _ _ => "ib_target_major_of__any"
  pre
    | .outside => fun s => OutPre T L nd a t g s
    | .closed c k => fun s => Base T L nd a t s ∧ Fix T a g ∧ NcOK T a g c ∧ KOK T a k ∧ CRegs T a g c k s
    | .names c k old => fun s => Base T L nd a t s ∧ Fix T a g ∧ NcOK T a g c ∧ KOK T a k ∧ NRegs T a g c k old s
    | .any c k σ2 => fun s => Base T L nd a t s ∧ Fix T a g ∧ NcOK T a g c ∧ KOK T a k ∧ ARegs T a g c k σ2 s
  mem
    | .outside => fun s => OutMem T a R ra t g s
    | .closed c k => fun s => SepProp.Satisfies (CMem T a R ra t g c k s.regs.rsp.toBitVec)
    | .names c k old => fun s => SepProp.Satisfies (NMem T a R ra t g c k
        ((nmw T a).take s.regs.rcx.toBitVec.toNat ++ old.drop s.regs.rcx.toBitVec.toNat) s.regs.rsp.toBitVec)
    | .any c k _ => fun s => SepProp.Satisfies (NMem T a R ra t g c k (nmw T a) s.regs.rsp.toBitVec)
  meas
    | .outside => fun _ => 2 ^ 70
    | .closed c _ => fun s => 2 ^ 68 + (c.n - s.regs.r13.toBitVec.toNat)
    | .names _ _ _ => fun s => 2 ^ 67 + (a.a.p.k - s.regs.rcx.toBitVec.toNat)
    | .any c _ _ => fun s => 2 ^ 66 + (c.n - s.regs.r13.toBitVec.toNat)

/-- `FindMem` with the knot's base `S` an argument (so that it can be put as `r14` by one small rewrite). -/
def FindMemS (a : IArgs T Args) (ra : Int64) (t : MachineData) (g : Sp) (R : SepProp) (S b : BitVec 64) : SepProp :=
  FrameF ra t b ∗ memRegion (b + 56#64) 8 ∗ ((b + 48#64) ↦₆₄ BitVec.ofNat 64 a.a.mty) ∗
    memRegion (b + 40#64) 8 ∗ memRegion (b + 32#64) 8 ∗ ((b + 24#64) ↦₆₄ BitVec.ofNat 64 g.hd) ∗
    ((b + 16#64) ↦₆₄ a.a.fvA) ∗ ((b + 8#64) ↦₆₄ BitVec.ofNat 64 a.a.pfvs.length) ∗ (b ↦₆₄ a.a.pfA) ∗
    memRegion a.lo (b.toNat - a.lo.toNat) ∗
    F7.KCells T.V S a.B a.x ∗ KnotWords S a.lim a.φ false ∗ IbRoom S a.rb (topA a.rt g.args.length) a.rl ∗
    cells a.a ∗ memRegion a.rt 64 ∗ IbList (a.rt + 64#64) (g.args.map (BitVec.ofNat 32)) ∗
    memRegion (a.rt + 64#64 + BitVec.ofNat 64 (4 * g.args.length))
      (round8 (4 * g.args.length) - 4 * g.args.length) ∗ R

theorem outMem_eq (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (g : Sp) (s : MachineData) :
    OutMem T a R ra t g s = SepProp.Satisfies (FindMemS T a ra t g R a.S s.regs.rsp.toBitVec) := rfl

/-! ## The segments: one region per cut -/

def SegOutside (nd : Nat) : Prop :=
  ∀ (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (g : Sp),
    (cuts T L nd a R ra t g).Region ((majorOfC T L nd).Outcome 0 a R ra t) .outside

def SegClosed (nd : Nat) : Prop :=
  ∀ (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (g : Sp) (c : NCG) (k : KSt T),
    (cuts T L nd a R ra t g).Region ((majorOfC T L nd).Outcome 0 a R ra t) (.closed c k)

def SegNames (nd : Nat) : Prop :=
  ∀ (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (g : Sp) (c : NCG) (k : KSt T)
    (old : List (BitVec 32)),
    (cuts T L nd a R ra t g).Region ((majorOfC T L nd).Outcome 0 a R ra t) (.names c k old)

def SegAny (nd : Nat) : Prop :=
  ∀ (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (g : Sp) (c : NCG) (k : KSt T) (σ2 : RState),
    (cuts T L nd a R ra t g).Region ((majorOfC T L nd).Outcome 0 a R ra t) (.any c k σ2)

/-- **The outside arm from its four segments** (the fixpoint of the cut table). -/
theorem outside_of_segs (nd : Nat) (h1 : SegOutside T L nd) (h2 : SegClosed T L nd) (h3 : SegNames T L nd)
    (h4 : SegAny T L nd) : OutsideRegion T L nd := by
  intro a R ra t g s hpre hmem
  refine (cuts T L nd a R ra t g).runs_label (post := (majorOfC T L nd).Outcome 0 a R ra t) ?_ .outside rfl
    (s := s) hpre hmem
  intro i
  cases i with
  | outside => exact h1 a R ra t g
  | closed c k => exact h2 a R ra t g c k
  | names c k old => exact h3 a R ra t g c k old
  | any c k σ2 => exact h4 a R ra t g c k σ2

end ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf.Out
