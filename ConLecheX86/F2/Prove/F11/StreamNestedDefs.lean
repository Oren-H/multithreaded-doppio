import ConLecheX86.F2.Prove.F11.StreamNestedModel
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.Prove.F11.StreamRO
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F11.StreamNestedOkCode
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F11.StreamRecsCheck
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.StreamNested
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.StreamNested

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.StreamNestedOkCode (code code_eq_text)

/-! ## The model at the tier's context -/

section ModelT

variable {σ : Type} [IndCtx σ]

/-- The lift of the pins (`lift_loose(pin, n, 0)`). -/
noncomputable abbrev liftF (n : Nat) : Handle → AM σ Handle := liftLooseBVarsFastF2 coreWalkFuel n 0

/-- The bvars (`st_mk_bvar(n - 1 - i)`). -/
noncomputable abbrev bvF (n : Nat) : Nat → AM σ Handle := fun i => internBVarEF2 (n - 1 - i)

/-- The model after the level comparison: the two `mapM`s and the answer. -/
noncomputable abbrev tailG (pins args : List Handle) (n : Nat) : AM σ Bool := do
  let ps ← pins.mapM (liftF n)
  let bs ← (List.range n).mapM (bvF n)
  pure (args == ps ++ bs)

/-- The model after the pins: the bvars and the answer. -/
noncomputable abbrev bvTailG (ps args : List Handle) (n : Nat) : AM σ Bool := do
  let bs ← (List.range n).mapM (bvF n)
  pure (args == ps ++ bs)

theorem tailG_run {pins args ps : List Handle} {n : Nat} {s sp : σ}
    (hp : (pins.mapM (liftF n) : AM σ (List Handle)) s = .ok (ps, sp)) :
    (tailG pins args n : AM σ Bool) s = (bvTailG ps args n : AM σ Bool) sp := by
  show ((pins.mapM (liftF n) : AM σ (List Handle)) >>= _) s = _
  rw [am_bind_ok hp]

theorem bvTailG_run {ps args bs : List Handle} {n : Nat} {s sb : σ}
    (hb : ((List.range n).mapM (bvF n) : AM σ (List Handle)) s = .ok (bs, sb)) :
    (bvTailG ps args n : AM σ Bool) s = .ok (args == ps ++ bs, sb) := by
  show (((List.range n).mapM (bvF n) : AM σ (List Handle)) >>= _) s = _
  rw [am_bind_ok hb]; rfl

end ModelT

variable (T : TierI)

/-- The model of `ib_stream_nested_ok` at the tier's context (the contract's `m`). -/
noncomputable abbrev mdl (x : NestedArgs) : RM Bool := @nestedModel RState T.I x.M x.rc.cvR.type x.rc.mI x.rc.rP

/-- `n = mI - rP` (Nat subtraction, the text's `jae` / `xorl`). -/
abbrev nB (x : NestedArgs) : Nat := x.rc.mI - x.rc.rP

theorem T_sets : @SetsStore RState T.I := by
  intro s st
  show T.I.store (T.I.setStore s st) = st
  rw [T.store_eq, T.setStore_eq]

/-! ## The ghost of the cuts after the entry -/

structure G (T : TierI) where
  e : List (BitVec 64)
  tw : List (BitVec 64)
  /-- the model state, the image, the fuel word, the room's top -/
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64
  /-- the FIRE record -/
  fire : BitVec 64
  fw : List (BitVec 64)
  lvls : List Handle
  pins : List Handle
  /-- the state after `spine_len` (the pins are lifted from it) -/
  σ3 : RState
  /-- the domain, its arguments -/
  dom : Handle
  args : List Handle
  /-- the head's level list -/
  us : Handle
  l : List Handle
  /-- the loop counter -/
  i : Nat
  /-- the lifted pins, the state after them, the bvars -/
  ps : List Handle
  σp : RState
  bs : List Handle
  /-- the spine node at the comparison -/
  cur : Handle
  /-- the answer -/
  b : Bool

/-! ## The entry facts -/

variable [XHost] (FR : Store → RO → BitVec 64 → TargetMajor → Nat → Prop)

/-- The contract. -/
abbrev C (nd : Nat) := nestedOkIC T FR nd

/-- What the entry gives and every later cut keeps. -/
structure EF (nd : Nat) (a : IArgs T NestedArgs) (t : MachineData) (e tw : List (BitVec 64)) : Prop where
  h14 : t.regs.r14.toBitVec = a.S
  h15 : t.regs.r15.toBitVec = a.B
  hrs : InRO a.a.R a.a.rs e
  hel : e.length = rsWords
  hty : RsType a.a.rc e
  hmi : RsMI a.a.rc e
  hrp : RsRP a.a.rc e
  htm : InRO a.a.R a.a.m tw
  hmem : a.a.M.member = none
  hlim : a.lo.toNat + cStackSlack ≤ a.lim.toNat
  hneed : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat
  harea : StackArea a.lo t.regs.rsp.toBitVec
  hal : t.regs.rsp.toBitVec.toNat % 16 = 8
  hracc : IbRoomAcc a.S a.rt a.rl
  hrsacc : RdOK a.a.rs (8 * e.length)
  hφt : a.φ ≤ fuelTop
  hroom0 : IbRoomOK a.rb a.rt a.rl
  hxacc : ROAcc a.a.R

/-- The state facts of every cut after the entry: the entry facts, the image of the model state, the FIRE record
in the room. -/
def Bs (nd : Nat) (a : IArgs T NestedArgs) (t s : MachineData) (g : G T) : Prop :=
  s.df = false ∧ Kept t s ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ EF T nd a t g.e g.tw ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧
    a.rt.toNat ≤ g.fire.toNat ∧ g.fire.toNat + 8 * g.fw.length ≤ g.rt.toNat ∧ IbRoomOK a.rb g.rt a.rl ∧
    FireAt (.nested g.lvls g.pins) g.fw

/-- The u32 index of the pin count in the FIRE record. -/
abbrev qF (lvls : List Handle) : Nat := 2 + 2 * ((lvls.length + 1) / 2)

/-- The buffer's size: 32 header bytes and `4 (nPc + n)` rounded up to 16. -/
abbrev bsz (g : G T) (x : NestedArgs) : Nat := 16 * ((4 * (g.pins.length + nB x) + 47) / 16)

/-- The buffer's address (the `rsp` of the buffer phase). -/
abbrev bp (g : G T) (a : IArgs T NestedArgs) (t : MachineData) : BitVec 64 :=
  t.regs.rsp.toBitVec - BitVec.ofNat 64 (40 + bsz T g a.a)

abbrev RoomB (a : IArgs T NestedArgs) (t : MachineData) (g : G T) : Prop :=
  a.lim.toNat + 40 + bsz T g a.a ≤ t.regs.rsp.toBitVec.toNat

/-- The answer of the tail after the levels (`K1`): every run of `tailG` from `σ3` is a run of the model. -/
def K1 (a : IArgs T NestedArgs) (g : G T) : Prop :=
  ∀ b σ', (@tailG RState T.I g.pins g.args (nB a.a)) g.σ3 = .ok (b, σ') → mdl T a.a a.σ = .ok (b, σ')

/-- After the pins (`K2`). -/
def K2 (a : IArgs T NestedArgs) (g : G T) : Prop :=
  ∀ b σ', (@bvTailG RState T.I g.ps g.args (nB a.a)) g.σp = .ok (b, σ') → mdl T a.a a.σ = .ok (b, σ')

/-! ## The spine -/

/-- **`as` are the arguments of the application spine at `c`**, outermost last. -/
inductive SpineAt (st : Store) : Handle → List Handle → Prop
  | nil (c : Handle) : SpineAt st c []
  | snoc {c f a : Handle} {as : List Handle} : st.viewE? c = some (.app f a) → SpineAt st f as →
      SpineAt st c (as ++ [a])

/-! ## The memory -/

/-- The frame after the four pushes and `subq $8`: the return address, the saved registers, the reduction state
at the image `g.x`, the room at the top `g.rt`, the chunks with the two copies, the FIRE record and the junk
around it, the caller's frame `R`. -/
def FrM (a : IArgs T NestedArgs) (t : MachineData) (R : SepProp) (ra : Int64) (g : G T) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 40#64) 8 ∗
    KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗ ROCells a.a.R ∗
    (a.a.rs ↦₆₄ᵣ* g.e) ∗ (a.a.m ↦₆₄ᵣ* g.tw) ∗ memRegion a.rt (g.fire.toNat - a.rt.toNat) ∗ (g.fire ↦₆₄* g.fw) ∗
    memRegion (g.fire + BitVec.ofNat 64 (8 * g.fw.length)) (g.rt.toNat - (g.fire.toNat + 8 * g.fw.length)) ∗ R

/-- The buffer: the header (size, domain, pins left, a free word), the u32 values written, the rest free. -/
def BufM (a : IArgs T NestedArgs) (t : MachineData) (g : G T) (left : Nat) (vs : List Handle) : SepProp :=
  (bp T g a t ↦₆₄ BitVec.ofNat 64 (bsz T g a.a)) ∗ ((bp T g a t + 8#64) ↦₆₄ BitVec.ofNat 64 g.dom) ∗
    ((bp T g a t + 16#64) ↦₆₄ BitVec.ofNat 64 left) ∗ memRegion (bp T g a t + 24#64) 8 ∗
    ((bp T g a t + 32#64) ↦₃₂* vs.map (BitVec.ofNat 32)) ∗
    memRegion (bp T g a t + BitVec.ofNat 64 (32 + 4 * vs.length)) (bsz T g a.a - (32 + 4 * vs.length))

/-! ## The cuts -/

inductive Cut (T : TierI)
  | entry
  | lev (g : G T)
  | levok (g : G T)
  | pin (g : G T)
  | pinsdone (g : G T)
  | bv (g : G T)
  | bvdone (g : G T)
  | cmp (g : G T)
  | rel (g : G T)
  | fls (g : G T)
  | ret (g : G T)

/-- The registers of the frame phase (after the pushes, before the buffer). -/
def RegsF (a : IArgs T NestedArgs) (t s : MachineData) (g : G T) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.regs.rbx.toBitVec = a.a.rs ∧
    s.regs.r12.toBitVec = g.fire ∧ s.regs.r13.toBitVec.toNat = g.dom ∧ s.regs.rbp.toBitVec.toNat = g.args.length ∧
    g.dom < 2 ^ 32

def PLev (nd : Nat) (a : IArgs T NestedArgs) (t s : MachineData) (g : G T) : Prop :=
  Bs T nd a t s g ∧ RegsF T a t s g ∧
    s.regs.rsi.toBitVec = a.B + BitVec.ofNat 64 (4 * g.us + 16 + 4 * g.i) ∧
    s.regs.rdi.toBitVec = g.fire + BitVec.ofNat 64 (8 + 4 * g.i) ∧
    s.regs.rcx.toBitVec.toNat = g.l.length - g.i ∧ g.i < g.l.length ∧ g.l.length = g.lvls.length ∧
    (∀ j (h1 : j < g.l.length) (h2 : j < g.lvls.length), j < g.i → g.l[j] = g.lvls[j]) ∧
    g.σ.store.viewLs? g.us = some g.l ∧ g.σ3 = g.σ ∧ SpineAt g.σ.store g.dom g.args ∧
    (∀ p ∈ g.pins, LiveE g.σ.store p) ∧ (g.l = g.lvls → K1 T a g) ∧
    (g.l ≠ g.lvls → mdl T a.a a.σ = .ok (false, g.σ))

def PLevok (nd : Nat) (a : IArgs T NestedArgs) (t s : MachineData) (g : G T) : Prop :=
  Bs T nd a t s g ∧ RegsF T a t s g ∧ g.σ3 = g.σ ∧ SpineAt g.σ.store g.dom g.args ∧
    (∀ p ∈ g.pins, LiveE g.σ.store p) ∧ K1 T a g

def PPin (nd : Nat) (a : IArgs T NestedArgs) (t s : MachineData) (g : G T) : Prop :=
  Bs T nd a t s g ∧ s.regs.rsp.toBitVec = bp T g a t ∧ RoomB T a t g ∧ s.regs.rbx.toBitVec.toNat = nB a.a ∧
    s.regs.r12.toBitVec = g.fire + BitVec.ofNat 64 (4 * (qF g.lvls + 1 + g.i)) ∧
    s.regs.r13.toBitVec = bp T g a t + BitVec.ofNat 64 (32 + 4 * g.i) ∧ s.regs.rbp.toBitVec.toNat = g.args.length ∧
    g.i < g.pins.length ∧ g.ps.length = g.i ∧
    (@List.mapM (AM RState) _ _ _ (@liftF RState T.I (nB a.a)) (g.pins.take g.i)) g.σ3 = .ok (g.ps, g.σ) ∧
    K1 T a g ∧ SpineAt g.σ3.store g.dom g.args ∧ (∀ p ∈ g.pins, LiveE g.σ3.store p) ∧
    g.σ3.store.Ext g.σ.store ∧ (∀ v ∈ g.ps, v < 2 ^ 32) ∧ g.dom < 2 ^ 32

def PPinsdone (nd : Nat) (a : IArgs T NestedArgs) (t s : MachineData) (g : G T) : Prop :=
  Bs T nd a t s g ∧ s.regs.rsp.toBitVec = bp T g a t ∧ RoomB T a t g ∧ s.regs.rbx.toBitVec.toNat = nB a.a ∧
    s.regs.r13.toBitVec = bp T g a t + BitVec.ofNat 64 (32 + 4 * g.pins.length) ∧
    s.regs.rbp.toBitVec.toNat = g.args.length ∧ g.ps.length = g.pins.length ∧ g.σp = g.σ ∧ K2 T a g ∧
    SpineAt g.σ3.store g.dom g.args ∧ g.σ3.store.Ext g.σ.store ∧ (∀ v ∈ g.ps, v < 2 ^ 32) ∧ g.dom < 2 ^ 32

def PBv (nd : Nat) (a : IArgs T NestedArgs) (t s : MachineData) (g : G T) : Prop :=
  Bs T nd a t s g ∧ s.regs.rsp.toBitVec = bp T g a t ∧ RoomB T a t g ∧ s.regs.r12.toBitVec.toNat = nB a.a - g.i ∧
    g.i < nB a.a ∧ s.regs.r13.toBitVec = bp T g a t + BitVec.ofNat 64 (32 + 4 * (g.pins.length + g.i)) ∧
    s.regs.rbp.toBitVec.toNat = g.args.length ∧ g.ps.length = g.pins.length ∧ g.bs.length = g.i ∧
    (@List.mapM (AM RState) _ _ _ (@bvF RState T.I (nB a.a)) ((List.range (nB a.a)).take g.i)) g.σp =
      .ok (g.bs, g.σ) ∧
    K2 T a g ∧ SpineAt g.σ3.store g.dom g.args ∧ g.σ3.store.Ext g.σ.store ∧ (∀ v ∈ g.ps ++ g.bs, v < 2 ^ 32) ∧
    g.dom < 2 ^ 32

def PBvdone (nd : Nat) (a : IArgs T NestedArgs) (t s : MachineData) (g : G T) : Prop :=
  Bs T nd a t s g ∧ s.regs.rsp.toBitVec = bp T g a t ∧ RoomB T a t g ∧
    s.regs.r13.toBitVec = bp T g a t + BitVec.ofNat 64 (32 + 4 * (g.pins.length + nB a.a)) ∧
    s.regs.rbp.toBitVec.toNat = g.args.length ∧ g.ps.length = g.pins.length ∧ g.bs.length = nB a.a ∧
    mdl T a.a a.σ = .ok (g.args == g.ps ++ g.bs, g.σ) ∧ SpineAt g.σ.store g.dom g.args ∧
    (∀ v ∈ g.ps ++ g.bs, v < 2 ^ 32) ∧ g.dom < 2 ^ 32

def PCmp (nd : Nat) (a : IArgs T NestedArgs) (t s : MachineData) (g : G T) : Prop :=
  Bs T nd a t s g ∧ s.regs.rsp.toBitVec = bp T g a t ∧ RoomB T a t g ∧
    s.regs.rcx.toBitVec.toNat = g.args.length - g.i ∧ g.i < g.args.length ∧
    g.args.length = g.pins.length + nB a.a ∧
    s.regs.r13.toBitVec = bp T g a t + BitVec.ofNat 64 (32 + 4 * (g.args.length - g.i)) ∧
    s.regs.rsi.toBitVec.toNat = g.cur ∧ s.regs.rax.toBitVec = 0#64 ∧
    g.ps.length = g.pins.length ∧ g.bs.length = nB a.a ∧
    SpineAt g.σ.store g.cur (g.args.take (g.args.length - g.i)) ∧
    (∀ j, g.args.length - g.i ≤ j → j < g.args.length → g.args[j]? = (g.ps ++ g.bs)[j]?) ∧
    mdl T a.a a.σ = .ok (g.args == g.ps ++ g.bs, g.σ) ∧ (∀ v ∈ g.ps ++ g.bs, v < 2 ^ 32)

def PRel (nd : Nat) (a : IArgs T NestedArgs) (t s : MachineData) (g : G T) : Prop :=
  Bs T nd a t s g ∧ s.regs.rsp.toBitVec = bp T g a t ∧ RoomB T a t g ∧ s.regs.rax.toBitVec.toNat = g.b.toNat ∧
    g.ps.length = g.pins.length ∧ g.bs.length = nB a.a ∧ mdl T a.a a.σ = .ok (g.b, g.σ)

def PFls (nd : Nat) (a : IArgs T NestedArgs) (t s : MachineData) (g : G T) : Prop :=
  Bs T nd a t s g ∧ s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ mdl T a.a a.σ = .ok (false, g.σ)

def PRet (nd : Nat) (a : IArgs T NestedArgs) (t s : MachineData) (g : G T) : Prop :=
  Bs T nd a t s g ∧ s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧
    s.regs.rax.toBitVec.toNat = g.b.toNat ∧ mdl T a.a a.σ = .ok (g.b, g.σ)

/-- The memory of the frame phase. -/
def MF (a : IArgs T NestedArgs) (t : MachineData) (R : SepProp) (ra : Int64) (g : G T) : SepProp :=
  FrM T a t R ra g ∗ memRegion a.lo ((t.regs.rsp.toBitVec - 40#64).toNat - a.lo.toNat)

/-- The memory of the buffer phase. -/
def MB (a : IArgs T NestedArgs) (t : MachineData) (R : SepProp) (ra : Int64) (g : G T) (left : Nat)
    (vs : List Handle) : SepProp :=
  FrM T a t R ra g ∗ BufM T a t g left vs ∗ memRegion a.lo ((bp T g a t).toNat - a.lo.toNat)

def cuts (nd : Nat) (a : IArgs T NestedArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab
    | .entry => "ib_stream_nested_ok"
    | .lev _ => "ib_stream_nested_ok__lev"
    | .levok _ => "ib_stream_nested_ok__levok"
    | .pin _ => "ib_stream_nested_ok__pin"
    | .pinsdone _ => "ib_stream_nested_ok__pinsdone"
    | .bv _ => "ib_stream_nested_ok__bv"
    | .bvdone _ => "ib_stream_nested_ok__bvdone"
    | .cmp _ => "ib_stream_nested_ok__cmp"
    | .rel _ => "ib_stream_nested_ok__release"
    | .fls _ => "ib_stream_nested_ok__false"
    | .ret _ => "ib_stream_nested_ok__ret"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (C T FR nd).args a s ∧ (C T FR nd).acc a s
    | .lev g => fun s => PLev T nd a t s g
    | .levok g => fun s => PLevok T nd a t s g
    | .pin g => fun s => PPin T nd a t s g
    | .pinsdone g => fun s => PPinsdone T nd a t s g
    | .bv g => fun s => PBv T nd a t s g
    | .bvdone g => fun s => PBvdone T nd a t s g
    | .cmp g => fun s => PCmp T nd a t s g
    | .rel g => fun s => PRel T nd a t s g
    | .fls g => fun s => PFls T nd a t s g
    | .ret g => fun s => PRet T nd a t s g
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((C T FR nd).pre a t.noMem ∗ R))
    | .lev g => fun _ => SepProp.Satisfies (MF T a t R ra g)
    | .levok g => fun _ => SepProp.Satisfies (MF T a t R ra g)
    | .pin g => fun _ => SepProp.Satisfies (MB T a t R ra g (g.pins.length - g.i) g.ps)
    | .pinsdone g => fun _ => SepProp.Satisfies (MB T a t R ra g 0 g.ps)
    | .bv g => fun _ => SepProp.Satisfies (MB T a t R ra g 0 (g.ps ++ g.bs))
    | .bvdone g => fun _ => SepProp.Satisfies (MB T a t R ra g 0 (g.ps ++ g.bs))
    | .cmp g => fun _ => SepProp.Satisfies (MB T a t R ra g 0 (g.ps ++ g.bs))
    | .rel g => fun _ => SepProp.Satisfies (MB T a t R ra g 0 (g.ps ++ g.bs))
    | .fls g => fun _ => SepProp.Satisfies (MF T a t R ra g)
    | .ret g => fun _ => SepProp.Satisfies (MF T a t R ra g)
  meas
    | .entry => fun _ => 11 * 2 ^ 64
    | .lev g => fun _ => 10 * 2 ^ 64 + (g.l.length - g.i)
    | .levok _ => fun _ => 9 * 2 ^ 64
    | .pin g => fun _ => 8 * 2 ^ 64 + (g.pins.length - g.i)
    | .pinsdone _ => fun _ => 7 * 2 ^ 64
    | .bv g => fun _ => 6 * 2 ^ 64 + (nB a.a - g.i)
    | .bvdone _ => fun _ => 5 * 2 ^ 64
    | .cmp g => fun _ => 4 * 2 ^ 64 + (g.args.length - g.i)
    | .rel _ => fun _ => 3 * 2 ^ 64
    | .fls _ => fun _ => 3 * 2 ^ 64
    | .ret _ => fun _ => 2 ^ 64

end ConLecheX86.F2.Prove.F11.StreamNested
