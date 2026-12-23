import ConLecheX86.Prove.F11.Nest.ROForms
import ConLecheX86.F2.Prove.F11.Nest.PosFileCode
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.Prove.F11.G4T.MajorOfModel
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KArm
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F11.Nest.Cont
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.Cont

open ConLecheX86.F2.Prove.F11.Nest.PosFileCode
open_if_ns ConLecheX86.F2.Prove.F11.Nest

/-! ## The code: the eight blocks of `ib_nest_cont` inside the file -/

/-- `ib_nest_pos` (the blocks before). -/
def preCode : Program :=
  b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14

def contCode : Program := b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22

/-- `ib_nest_cont_key` and the rest of the file. -/
def postCode : Program :=
  b23 ++ b24 ++ b25 ++ b26 ++ b27 ++ b28 ++ b29 ++ b30 ++ b31 ++ b32 ++ b33 ++ b34 ++ b35 ++ b36 ++ b37 ++
    b38 ++ b39 ++ b40 ++ b41 ++ b42 ++ b43 ++ b44 ++ b45 ++ b46 ++ b47 ++ b48 ++ b49 ++ b50 ++ b51 ++ b52 ++ b53

theorem code_split : code = preCode ++ (contCode ++ postCode) := by
  simp only [code, fnIbNestPos, fnIbNestCont, fnIbNestContKey, fnIbNestContNew, fnIbNestFrame,
    fnIbNestCtors, fnIbNestFields, preCode, contCode, postCode, List.append_assoc]

/-- `ib_nest_occ(rdi L, rsi n, rdx lo, rcx hi, r8d e)`: the names list at `L`, its length, the holes' bounds, the
term. -/
structure NoccA where
  L : BitVec 64
  names : List Handle
  lo : Nat
  hi : Nat
  e : Handle

section Callees

variable [XHost] (T : TierI)

/-- Its registers: the list's address and length, two numbers, a live expression node. -/
def NoccA.regs (σ : RState) (x : NoccA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.L ∧ t.regs.rsi.toBitVec.toNat = x.names.length ∧
    t.regs.rdx.toBitVec.toNat = x.lo ∧ t.regs.rcx.toBitVec.toNat = x.hi ∧
    t.regs.r8.toBitVec.toNat = x.e ∧ LiveE σ.store x.e ∧
    x.names.length < 2 ^ 60

def nestOccKn (nd : Nat) : Contract (KArgs T.V NoccA) :=
  rmC T.V { regs := NoccA.regs, res := resB, xcells := fun x => HsRO x.L x.names, need := nd }
    (fun x _ _ => @nestOcc RState T.I x.names x.lo x.hi x.e) fuelTop

end Callees

/-! ## The model's two folds, named -/

section Model

variable (T : TierI)

/-- The model's test of one index argument (`nestCont` :1169). -/
def occStep (names : List Handle) (nP hp : Nat) (y : Handle) : RM Bool :=
  @nestOcc RState T.I names nP hp y

/-- The model's test of one parameter (`nestCont` :1175-1180): no loose bound variable, and the free-variable
range at most `hp`. -/
def pcStep (hp : Nat) (y : Handle) : RM Bool := do
  let bb ← @bvarB RState T.I coreWalkFuel y
  if bb != 0 then pure false
  else do
    let fb ← @fvarB RState T.I coreWalkFuel y
    pure (decide (fb ≤ hp))

end Model

/-! ## Folds: a prefix that answered `false` (resp. `true`) is dropped -/

theorem anyM_append_false {α σ ε : Type} (f : α → StateT σ (Except ε) Bool) :
    ∀ (l₁ l₂ : List α) {s s1 : σ}, l₁.anyM f s = .ok (false, s1) →
      (l₁ ++ l₂).anyM f s = l₂.anyM f s1
  | [], _, s, s1, h => by
      simp only [List.anyM, Pure.pure, StateT.pure] at h
      cases h; rfl
  | a :: l₁, l₂, s, s1, h => by
      simp only [List.cons_append, List.anyM, bind, StateT.bind, Except.bind] at h ⊢
      split at h
      · exact absurd h (by simp)
      · rename_i p hp
        obtain ⟨b, s'⟩ := p
        cases b
        · simp only [Bool.false_eq_true, if_false, reduceIte] at h ⊢
          exact anyM_append_false f l₁ l₂ h
        · simp only [if_true, Pure.pure, StateT.pure] at h
          first | cases h | simp at h | exact absurd h (by simp)

theorem allM_append_true {α σ ε : Type} (f : α → StateT σ (Except ε) Bool) :
    ∀ (l₁ l₂ : List α) {s s1 : σ}, l₁.allM f s = .ok (true, s1) →
      (l₁ ++ l₂).allM f s = l₂.allM f s1
  | [], _, s, s1, h => by
      simp only [List.allM, Pure.pure, StateT.pure] at h
      cases h; rfl
  | a :: l₁, l₂, s, s1, h => by
      simp only [List.cons_append, List.allM, bind, StateT.bind, Except.bind] at h ⊢
      split at h
      · exact absurd h (by simp)
      · rename_i p hp
        obtain ⟨b, s'⟩ := p
        cases b
        · simp only [Bool.false_eq_true, if_false, reduceIte, Pure.pure, StateT.pure] at h
          first | cases h | simp at h | exact absurd h (by simp)
        · simp only [if_true, reduceIte] at h ⊢
          exact allM_append_true f l₁ l₂ h

/-! ## The cut table -/

variable (T : TierI)

structure Mid where
  nPc : Nat
  cs : List (CValH × Nat)
  σi : RState
  xi : KImg T.V
  φi : Nat
  rti : BitVec 64
  /-- the arguments' u32 array, read from the descriptor at the entry -/
  A : BitVec 64

variable [XHost]

inductive Cut
  | entry
  | idx (g : Mid T) (i : Nat)
  | quot (g : Mid T)
  | pc (g : Mid T) (j : Nat)
  | fv (g : Mid T) (j : Nat)
  | key (g : Mid T)
  | copy (g : Mid T) (K : BitVec 64) (m : Nat)
  | inst (g : Mid T) (K : BitVec 64)

/-! ## The frame, the slots and the records -/

/-- The holes' bound of this call (`nestCont` :1165: `ctx.hiAt prog.length`), which the text computes from the
NCTX's first two words and the PROG's count. -/
def hpOf (x : IArgs T NCA) : Nat := x.a.ctx.hiAt x.a.prog.length

/-- The arguments' record with its address `A` taken out of `ArgsOwn`'s existential: the two descriptor words and
the `|args|` u32 handles (the two loops index them). -/
def ArgsOpen (x : IArgs T NCA) (A : BitVec 64) : SepProp :=
  (x.a.D ↦₆₄* [A, BitVec.ofNat 64 x.a.args.length]) ∗
    X86WP.Heap.pointsToWords32 A (x.a.args.map (BitVec.ofNat 32))

/-- Its facts, exactly `ArgsOwn`'s pure part and nothing
more.  It does NOT
carry `4 |args| ≤ 2 ^ 64`: `RdOK a n` is `∀ j < n, XHost.rd ((a.toNat + j) % 2 ^ 64)`, which bounds `n` not at
all, so an access fact cannot be read as a size bound.  Nothing in this table needs such a bound — the entry's
measure is `2 ^ 63 + |args| + 1`, written so that the step into the index loop falls without one. -/
def ArgsFix (x : IArgs T NCA) (A : BitVec 64) : Prop :=
  x.a.args.length < 2 ^ 64 ∧ (∀ y ∈ x.a.args, y < 2 ^ 32) ∧ RdOK x.a.D 16 ∧
    RdOK A (4 * x.a.args.length)

/-- What the function keeps of its entry's facts (unchanged through the whole body). -/
structure Fix (nd : Nat) (x : IArgs T NCA) (t : MachineData) : Prop where
  S : t.regs.r14.toBitVec = x.S
  B : t.regs.r15.toBitVec = x.B
  regs : (ncSig nd).regs x.σ x.a t
  rep : KRep T.V x.fe x.x x.σ
  top : x.φ ≤ fuelTop
  slack : x.lo.toNat + cStackSlack ≤ x.lim.toNat
  need : x.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat
  room : IbRoomOK x.rb x.rt x.rl
  acc : KAcc T.V x.S x.B x.x
  racc : IbRoomAcc x.S x.rt x.rl
  nsacc : NsAcc x.a.C
  area : StackArea x.lo t.regs.rsp.toBitVec
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  saved : Kraken.X64.SysV.SavedRegs t t
  /-- The contract's `wargs` (`ncC`'s `nestW`: `0 < rb` and the room bounds the NFS count), kept for the tail
  call's own `wargs`. -/
  w : nestW T (·.ns) x

theorem lsLen_of_regs {nd : Nat} {x : IArgs T NCA} {t : MachineData}
    (h : (ncSig nd).regs x.σ x.a t) : (x.σ.store.lsLen? x.a.us).isSome := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hls⟩ := h
  exact hls

/-- The facts of `Mid`: the container's answer from the entry's state, the image at the state reached, the room
grown, the arguments' array in place. -/
structure MidOK (x : IArgs T NCA) (g : Mid T) : Prop where
  cont : @nestContainer RState T.I x.fe x.a.n x.σ = .ok (some (g.nPc, g.cs), g.σi)
  len : g.nPc ≤ x.a.args.length
  nPc32 : g.nPc < 2 ^ 32
  rep : KRep T.V x.fe g.xi g.σi
  geom : IGeom T x.x g.xi
  acc : KAcc T.V x.S x.B g.xi
  ext : x.σ.store.Ext g.σi.store
  φle : g.φi ≤ x.φ
  ext_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store g.σi.store x.x.img g.xi.img
  rtle : x.rt.toNat ≤ g.rti.toNat
  room : IbRoomOK x.rb g.rti x.rl
  live : ∀ y ∈ x.a.args, LiveE g.σi.store y
  args : ArgsFix T x g.A
  n32 : x.a.n < 2 ^ 32
  us32 : x.a.us < 2 ^ 32
  env : g.xi.env = x.x.env
  A : g.A = x.a.A

/-- The model's partial fold at the head of the index loop: the first `i - nPc` index arguments answered `false`
(no member and no hole occurs in them), the state reached being `g.σi`. -/
def IdxOK (x : IArgs T NCA) (g : Mid T) (i : Nat) (σ1 : RState) : Prop :=
  g.nPc ≤ i ∧ i ≤ x.a.args.length ∧
    ((x.a.args.drop g.nPc).take (i - g.nPc)).anyM
      (occStep T x.a.ctx.names x.a.ctx.nP (hpOf T x)) σ1 = .ok (false, g.σi)

/-- The model's partial fold at the head of the parameter loop: the first `j` parameters answered `true`. -/
def PcOK (x : IArgs T NCA) (g : Mid T) (j : Nat) (σ2 : RState) : Prop :=
  j ≤ g.nPc ∧
    ((x.a.args.take g.nPc).take j).allM (pcStep T (hpOf T x)) σ2 = .ok (true, g.σi)

def QOK (x : IArgs T NCA) (g : Mid T) : Prop :=
  (x.a.args.drop g.nPc).anyM (occStep T x.a.ctx.names x.a.ctx.nP (hpOf T x)) g.σi = .ok (false, g.σi) ∧
    ∃ q, @pinQuotF2 RState T.I g.σi = .ok (q, g.σi) ∧ (x.a.n == q) = false

def BvOK (x : IArgs T NCA) (g : Mid T) (j : Nat) : Prop :=
  @bvarB RState T.I coreWalkFuel ((x.a.args.take g.nPc).getD j 0) g.σi = .ok (0, g.σi)

/-- The registers common to every cut inside the body: the frame, `rbx` the NCTX, the saved globals. -/
def BodyRegs (x : IArgs T NCA) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 104#64 ∧ s.regs.rbp.toBitVec = t.regs.rsp.toBitVec - 104#64 ∧
    s.regs.rbx.toBitVec = x.a.C ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.df = false ∧ Kept t s

/-- The eight slot words the prologue and the entry write, read by every later block: `0` the fuel, `8` the PROG,
`16` `kb`, `24` the head node, `32` the arguments' address, `40` their count, `48` `nPc`, `56` `hp`. -/
def Slots (x : IArgs T NCA) (F A : BitVec 64) (nPc hp : Nat) : SepProp :=
  (F ↦₆₄ BitVec.ofNat 64 x.a.fuel) ∗ ((F + 8#64) ↦₆₄ x.a.P) ∗ ((F + 16#64) ↦₆₄ BitVec.ofNat 64 x.a.kb) ∗
    ((F + 24#64) ↦₆₄ BitVec.ofNat 64 x.a.hd) ∗ ((F + 32#64) ↦₆₄ A) ∗
    ((F + 40#64) ↦₆₄ BitVec.ofNat 64 x.a.args.length) ∗ ((F + 48#64) ↦₆₄ BitVec.ofNat 64 nPc) ∗
    ((F + 56#64) ↦₆₄ BitVec.ofNat 64 hp)

/-- The four words the prologue pushes, at the entry's `rsp`. -/
def Saved (t : MachineData) : SepProp :=
  ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec)

/-- The records the function is lent and hands back, with the state words it keeps: `NctxFix`, `ProgRO`, the
arguments' record opened, and the model state in the NCTX (unchanged until the tail call). -/
def Lent (x : IArgs T NCA) (A : BitVec 64) : SepProp :=
  NctxFix x.a.C x.a.ctx x.a.nh ∗ ProgRO x.a.P x.a.prog ∗ ArgsOpen T x A ∗ NsCells x.a.C x.a.ns

/-- **The memory at a cut inside the body**: the state at the image `g.xi` and fuel `g.φi`, the room at its top
`g.rti`, the records lent, the eight slot words, the still-free `cty` slot, `extra` (what the block has built:
nothing, or the KEY), the four saved words, the area below the frame. -/
def BodyMem (nd : Nat) (x : IArgs T NCA) (t : MachineData) (ra : Int64) (R : SepProp) (g : Mid T)
    (extra : SepProp) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗
    ((KCells T.V x.S x.B g.xi ∗ KnotWords x.S x.lim g.φi false ∗ IbRoom x.S x.rb g.rti x.rl ∗
      Lent T x g.A ∗
      Slots T x (t.regs.rsp.toBitVec - 104#64) g.A g.nPc (hpOf T x) ∗
      memRegion (t.regs.rsp.toBitVec - 40#64) 8 ∗ extra ∗ Saved t ∗
      memRegion x.lo ((t.regs.rsp.toBitVec - 104#64).toNat - x.lo.toNat)) ∗ R)

def KeyRoom (x : IArgs T NCA) (g : Mid T) (K : BitVec 64) : Prop :=
  x.rt.toNat ≤ K.toNat ∧ K.toNat + round8 (24 + 4 * g.nPc) = g.rti.toNat

def Spent (x : IArgs T NCA) (a b : BitVec 64) : SepProp :=
  memRegion a (b.toNat - a.toNat)

def KeyPart (x : IArgs T NCA) (K : BitVec 64) (nPc m : Nat) : SepProp :=
  (K ↦₆₄* [ConLecheX86.Prove.Store.pack x.a.n x.a.us, K + 24#64,
      ConLecheX86.Prove.Store.pack nPc nPc]) ∗
    X86WP.Heap.pointsToWords32 (K + 24#64) (((x.a.args.take nPc).take m).map (BitVec.ofNat 32)) ∗
    memRegion (K + 24#64 + BitVec.ofNat 64 (4 * m)) (round8 (24 + 4 * nPc) - 24 - 4 * m)

def cuts2 (nd : Nat) (x : IArgs T NCA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab
    | .entry => "ib_nest_cont"
    | .idx .. => "ib_nest_cont__idx"
    | .quot .. => "ib_nest_cont__quot"
    | .pc .. => "ib_nest_cont__pc"
    | .fv .. => "ib_nest_cont__fv"
    | .key .. => "ib_nest_cont__key"
    | .copy .. => "ib_nest_cont__copy"
    | .inst .. => "ib_nest_cont__inst"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (ncC T nd).args x s ∧ (ncC T nd).acc x s ∧
        StackAt 0 s.regs.rsp.toBitVec ∧ (ncSig nd).regs x.σ x.a t
    | .idx g i => fun s => BodyRegs T x t s ∧ s.regs.r12.toBitVec.toNat = i ∧ MidOK T x g ∧
        IdxOK T x g i g.σi ∧ Fix T nd x t
    | .quot g => fun s => BodyRegs T x t s ∧ MidOK T x g ∧
        (x.a.args.drop g.nPc).anyM (occStep T x.a.ctx.names x.a.ctx.nP (hpOf T x)) g.σi =
          .ok (false, g.σi) ∧ Fix T nd x t
    | .pc g j => fun s => BodyRegs T x t s ∧ s.regs.r12.toBitVec.toNat = j ∧ MidOK T x g ∧
        (PcOK T x g j g.σi ∧ QOK T x g) ∧ Fix T nd x t
    | .fv g j => fun s => BodyRegs T x t s ∧ s.regs.r12.toBitVec.toNat = j ∧
        s.regs.rdi.toBitVec.toNat = (x.a.args.take g.nPc).getD j 0 ∧ MidOK T x g ∧
        (PcOK T x g j g.σi ∧ QOK T x g) ∧ j < g.nPc ∧ BvOK T x g j ∧ Fix T nd x t
    | .key g => fun s => BodyRegs T x t s ∧ MidOK T x g ∧
        ((x.a.args.take g.nPc).allM (pcStep T (hpOf T x)) g.σi = .ok (true, g.σi) ∧ QOK T x g) ∧
        Fix T nd x t
    | .copy g K m => fun s => BodyRegs T x t s ∧ KeyRoom T x g K ∧
        s.regs.r13.toBitVec = K ∧ s.regs.rdx.toBitVec.toNat = m ∧
        s.regs.rcx.toBitVec = g.A ∧ m ≤ g.nPc ∧ MidOK T x g ∧
        ((x.a.args.take g.nPc).allM (pcStep T (hpOf T x)) g.σi = .ok (true, g.σi) ∧ QOK T x g) ∧ Fix T nd x t
    | .inst g K => fun s => BodyRegs T x t s ∧ KeyRoom T x g K ∧ s.regs.r13.toBitVec = K ∧ MidOK T x g ∧
        ((x.a.args.take g.nPc).allM (pcStep T (hpOf T x)) g.σi = .ok (true, g.σi) ∧ QOK T x g) ∧ Fix T nd x t
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((ncC T nd).pre x t.noMem ∗ R))
    | .idx g _ => fun _ => SepProp.Satisfies (BodyMem T nd x t ra R g (Spent T x x.rt g.rti))
    | .quot g => fun _ => SepProp.Satisfies (BodyMem T nd x t ra R g (Spent T x x.rt g.rti))
    | .pc g _ => fun _ => SepProp.Satisfies (BodyMem T nd x t ra R g (Spent T x x.rt g.rti))
    | .fv g _ => fun _ => SepProp.Satisfies (BodyMem T nd x t ra R g (Spent T x x.rt g.rti))
    | .key g => fun _ => SepProp.Satisfies (BodyMem T nd x t ra R g (Spent T x x.rt g.rti))
    | .copy g K m => fun _ => SepProp.Satisfies (BodyMem T nd x t ra R g (Spent T x x.rt K ∗ KeyPart T x K g.nPc m))
    | .inst g K => fun _ => SepProp.Satisfies (BodyMem T nd x t ra R g (Spent T x x.rt K ∗ KeyPart T x K g.nPc g.nPc))
  meas
    | .entry => fun _ => 2 ^ 63 + x.a.args.length + 1
    | .idx g i => fun _ => 2 ^ 63 + (x.a.args.length - i)
    | .quot _ => fun _ => 2 ^ 62
    | .pc g j => fun _ => 2 ^ 40 + 2 * (g.nPc - j)
    | .fv g j => fun _ => 2 ^ 40 + 2 * (g.nPc - j) - 1
    | .key _ => fun _ => 2 ^ 39
    | .copy g _ m => fun _ => 2 ^ 20 + (g.nPc - m)
    | .inst .. => fun _ => 0

end ConLecheX86.F2.Prove.F11.Nest.Cont
