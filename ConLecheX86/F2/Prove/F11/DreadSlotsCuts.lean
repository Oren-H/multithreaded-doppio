import ConLecheX86.F2.Prove.F11.DreadSlotsCall
import ConLecheX86.F2.Prove.F11.Code.IbClassReadSlots
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F11.ClassOfMotiveVar
import ConLecheX86.Prove.Store.GenMakers
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.Code.IbClassReadMinor
import ConLecheX86.F2.Prove.F11.DreadCallees
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.DreadSlotsCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open ConLecheX86.Prove.F11.G4T.MinorSlot (u32s ihWords SlotFits)

namespace ConLecheX86.F2.Prove.F11.Dread.SlotsProof
open_if_ns ConLecheX86.Prove.F11.Dread.SlotsProof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dread

open_if_ns ConLecheX86.Prove.F11.Dread.SlotsModel
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Dread

set_option linter.unusedVariables false

/-! ## Small lemmas -/

/-- A live expression node is not handle 0 and lies below `2^32`, inside the arena. -/
theorem sl_live {st : Store} {img : ConLecheX86.Prove.Store.StoreImg2} (hok : ConLecheX86.Prove.Store.StoreImgOK2 st img)
    {h : Nat} (hl : LiveE st h) :
    h ≠ 0 ∧ h + 3 ≤ img.us.length ∧ img.us.length ≤ 2 ^ 32 ∧ h < img.us.length ∧ h < 2 ^ 32 := by
  obtain ⟨e, hv⟩ := Option.isSome_iff_exists.1 hl
  obtain ⟨-, -, h2, hu, h32⟩ := ConLecheX86.Prove.Store.live_facts2 hok hv
  have h3 : 3 ≤ (Node.e e).units := by
    unfold Node.units; split
    · omega
    · have := ConLecheX86.Prove.F11.words_e_ge e; omega
  have := hok.wf2.cap_le
  have := hok.arena.len
  refine ⟨by omega, by omega, by omega, by omega, h32⟩

/-- The zero-extended low byte of a live expression node's header unit is its tag. -/
theorem sl_tag {st : Store} {us : List (BitVec 32)} (har : ConLecheX86.Prove.Store.ArenaOK2 st us) {h : Nat}
    {e : NodeE} (hv : st.viewE? h = some e) :
    BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) =
      BitVec.ofNat 32 (ConLecheX86.Prove.Store.tagOf (.e e)) := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, hn, he⟩ := hn
  have ht := (har.node h ent hn).1.tag
  rw [he] at ht
  have hlt : ConLecheX86.Prove.Store.tagOf (.e e) < 256 := by
    cases e <;> simp [ConLecheX86.Prove.Store.tagOf]
  exact ConLecheX86.Prove.Store.tagXu ht hlt

/-- The store's and the view's cells besides the arena. -/
def KRestW (V : ConLecheX86.F2.Prove.F7.KView) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    ConLecheX86.Prove.Store.HotCellsApp2 S x.img.tapp ∗
    ConLecheX86.Prove.Store.HotCellsLam2 S x.img.tlam ∗
    ConLecheX86.Prove.Store.HotCellsPi2 S x.img.tpi ∗
    V.T.cells S x.tv ∗ V.envCells S B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    V.keptCells S B x.kept

theorem KCells_arena (V : ConLecheX86.F2.Prove.F7.KView) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V) :
    ConLecheX86.F2.Prove.F7.KCells V S B x = (B ↦₃₂* x.img.us) ∗ KRestW V S B x := by
  simp only [ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.Store.StoreCells2, KRestW, sepConj_assoc]

theorem IGeom.refl' (T : TierI) (x : ConLecheX86.F2.Prove.F7.KImg T.V) : IGeom T x x :=
  ConLecheX86.F2.Prove.F11.IGeom.refl T x

theorem IGeom.trans' (T : TierI) {a b c : ConLecheX86.F2.Prove.F7.KImg T.V} (h1 : IGeom T a b) (h2 : IGeom T b c) :
    IGeom T a c :=
  ConLecheX86.F2.Prove.F11.IGeom.trans T h1 h2

/-! ## The cut table -/

variable (T : TierI)

/-- The state at slot `j`: the slots made `sls` with their payload addresses `Ps`, the model state, the image, the
fuel word, the room's top, the residual `e`. -/
structure It where
  j : Nat
  sls : List ClassSlot
  Ps : List (BitVec 64)
  σ : RState
  x : KImg T.V
  φ : Nat
  top : BitVec 64
  e : Handle

inductive Cut where
  | entry
  | loop (i : It T) (g : ConLecheX86.Prove.F11.Dread.SlotsProof.VC)
  | pr (i : It T) (dom body h : Handle) (g : ConLecheX86.Prove.F11.Dread.SlotsProof.VC)
  | lb (i : It T) (dom body h : Handle) (g : ConLecheX86.Prove.F11.Dread.SlotsProof.VC)
  | ms (i : It T) (dom body mdom nm us : Handle) (q : Nat) (g : ConLecheX86.Prove.F11.Dread.SlotsProof.VC)
  | npc (i : It T) (dom body mdom nm us : Handle) (npc : Nat) (g : ConLecheX86.Prove.F11.Dread.SlotsProof.VC)
  | filled (i : It T) (dom body mdom nm us : Handle) (npc : Nat) (g : ConLecheX86.Prove.F11.Dread.SlotsProof.VC)
  | next (i : It T) (dom body : Handle) (g : ConLecheX86.Prove.F11.Dread.SlotsProof.VC)
  | none (σ : RState) (x : KImg T.V) (φ : Nat) (top : BitVec 64) (g : ConLecheX86.Prove.F11.Dread.SlotsProof.VC)

variable [XHost]

/-- The frame's fixed words (the body's `rsp` is `t.rsp - 136`): the return address, the four saved registers, the
saved room top, `p`, `nP`, `A`, `M`, `n`. -/
def Fr (ra : Int64) (t : MachineData) (a : IArgs T SlotsArgs) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
  ((t.regs.rsp.toBitVec - 136#64 + 128#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
  ((t.regs.rsp.toBitVec - 136#64 + 120#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
  ((t.regs.rsp.toBitVec - 136#64 + 112#64) ↦₆₄ t.regs.r12.toBitVec) ∗
  ((t.regs.rsp.toBitVec - 136#64 + 104#64) ↦₆₄ t.regs.r13.toBitVec) ∗
  ((t.regs.rsp.toBitVec - 136#64) ↦₆₄ a.rt) ∗
  ((t.regs.rsp.toBitVec - 136#64 + 8#64) ↦₆₄ a.a.pa) ∗
  ((t.regs.rsp.toBitVec - 136#64 + 16#64) ↦₆₄ BitVec.ofNat 64 a.a.p.nP) ∗
  ((t.regs.rsp.toBitVec - 136#64 + 24#64) ↦₆₄ a.rt) ∗
  ((t.regs.rsp.toBitVec - 136#64 + 32#64) ↦₆₄ (a.rt + BitVec.ofNat 64 (24 * a.a.n))) ∗
  ((t.regs.rsp.toBitVec - 136#64 + 40#64) ↦₆₄ BitVec.ofNat 64 a.a.n)

/-- The knot's cells, the room's state words and free bytes from `top`, the argument records, the stack area below
the frame. -/
def Core (a : IArgs T SlotsArgs) (t : MachineData) (x : KImg T.V) (φ : Nat) (top : BitVec 64) : SepProp :=
  KCells T.V a.S a.B x ∗ KnotWords a.S a.lim φ false ∗ IbRoom a.S a.rb top a.rl ∗
  ((a.a.pa ↦₆₄ᵣ* a.a.hdr) ∗ (shMembers a.a.hdr ↦₆₄ᵣ* a.a.mws)) ∗
  memRegion a.lo ((t.regs.rsp.toBitVec - 136#64).toNat - a.lo.toNat)

/-- The SLOT array's and the motive positions' addresses. -/
abbrev sA (a : IArgs T SlotsArgs) : BitVec 64 := a.rt
abbrev sM (a : IArgs T SlotsArgs) : BitVec 64 := a.rt + BitVec.ofNat 64 (24 * a.a.n)

/-- The memory at a cut of slot `i.j`. -/
def MemI (ra : Int64) (t : MachineData) (a : IArgs T SlotsArgs) (R : SepProp) (i : It T) (g : ConLecheX86.Prove.F11.Dread.SlotsProof.VC) : SepProp :=
  Fr T ra t a ∗ ConLecheX86.Prove.F11.Dread.SlotsProof.Vars t g ∗ Core T a t i.x i.φ i.top ∗
    ConLecheX86.Prove.F11.Dread.SlotsProof.RoomS (sA T a) (sM T a) a.a.n i.j i.sls i.Ps i.top ∗ R

def MemF (ra : Int64) (t : MachineData) (a : IArgs T SlotsArgs) (R : SepProp) (i : It T) (g : ConLecheX86.Prove.F11.Dread.SlotsProof.VC)
    (args : List Handle) : SepProp :=
  Fr T ra t a ∗ ConLecheX86.Prove.F11.Dread.SlotsProof.Vars t g ∗ Core T a t i.x i.φ (i.top + BitVec.ofNat 64 (round8 (4 * args.length))) ∗
    ConLecheX86.Prove.F11.Dread.SlotsProof.RoomS (sA T a) (sM T a) a.a.n i.j i.sls i.Ps i.top ∗
    (IbList i.top (u32s args) ∗
      memRegion (i.top + BitVec.ofNat 64 (4 * args.length)) (round8 (4 * args.length) - 4 * args.length)) ∗ R

def MemN (ra : Int64) (t : MachineData) (a : IArgs T SlotsArgs) (R : SepProp) (x : KImg T.V) (φ : Nat)
    (top : BitVec 64) (g : ConLecheX86.Prove.F11.Dread.SlotsProof.VC) : SepProp :=
  Fr T ra t a ∗ ConLecheX86.Prove.F11.Dread.SlotsProof.Vars t g ∗ Core T a t x φ top ∗ memRegion a.rt (top.toNat - a.rt.toNat) ∗ R

/-- What holds from the entry on. -/
structure Fix (nd : Nat) (a : IArgs T SlotsArgs) (t : MachineData) : Prop where
  S : t.regs.r14.toBitVec = a.S
  B : t.regs.r15.toBitVec = a.B
  hdr : a.a.hdr.length = shWords
  shk : ShK a.a.p a.a.hdr
  shnp : ShNP a.a.p a.a.hdr
  ms : MsNames a.a.p a.a.mws
  n32 : a.a.n < 2 ^ 32
  npn : a.a.p.nP + a.a.n ≤ 2 ^ 32
  top : a.φ ≤ fuelTop
  slack : a.lo.toNat + cStackSlack ≤ a.lim.toNat
  need : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat
  room : IbRoomOK a.rb a.rt a.rl
  room2 : a.rt.toNat + 24 * a.a.n + round8 (4 * a.a.n) ≤ a.rl.toNat
  racc : IbRoomAcc a.S a.rt a.rl
  xa1 : RdOK a.a.pa (8 * a.a.hdr.length)
  xa2 : RdOK (shMembers a.a.hdr) (8 * a.a.mws.length)
  area : StackArea a.lo t.regs.rsp.toBitVec
  al : t.regs.rsp.toBitVec.toNat % 16 = 8

/-- The registers in the body at slot `j`. -/
def Regs (a : IArgs T SlotsArgs) (t s : MachineData) (j : Nat) (sls : List ClassSlot) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 136#64 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.regs.rbx.toBitVec.toNat = j ∧ s.regs.r12.toBitVec.toNat = (motPosOf sls).length ∧
  s.regs.r13.toBitVec = a.rt + BitVec.ofNat 64 (24 * j)

structure ItOK (a : IArgs T SlotsArgs) (i : It T) : Prop where
  len : i.sls.length = i.j
  plen : i.Ps.length = i.j
  rep : KRep T.V a.fe i.x i.σ
  geo : IGeom T a.x i.x
  acc : KAcc T.V a.S a.B i.x
  ext : a.σ.store.Ext i.σ.store
  φle : i.φ ≤ a.φ
  ext_pk : ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store i.σ.store a.x.img i.x.img
  room : IbRoomOK a.rb i.top a.rl
  top : a.rt.toNat + 24 * a.a.n + round8 (4 * a.a.n) ≤ i.top.toNat

abbrev InvI (a : IArgs T SlotsArgs) (i : It T) : Prop :=
  @ConLecheX86.F2.Prove.F11.Dread.SlotsModel.Inv RState T.I a.a.p a.fe a.a.p.nP a.a.n a.a.e a.σ i.j i.sls i.e i.σ

def Bind (a : IArgs T SlotsArgs) (i : It T) (dom body : Handle) (g : ConLecheX86.Prove.F11.Dread.SlotsProof.VC) : Prop :=
  i.j < a.a.n ∧ InvI T a i ∧ i.σ.store.viewE? i.e = some (.forallE dom body) ∧
  g.c48 = BitVec.ofNat 64 dom ∧ g.c56 = BitVec.ofNat 64 body

/-- The binder's domain is a telescope ending in a sort, its last binder's domain `mdom` an application spine of
the constant `nm.{us}` with `k` arguments; the variables `64`, `72`, `80`. -/
def Head (a : IArgs T SlotsArgs) (i : It T) (dom mdom nm us : Handle) (g : ConLecheX86.Prove.F11.Dread.SlotsProof.VC) : Prop :=
  (∃ u, i.σ.store.viewE? (piResP i.σ.store dom) = some (.sort u)) ∧
  (piTysP i.σ.store dom).getLast? = some mdom ∧ LiveE i.σ.store mdom ∧
  i.σ.store.viewE? (appFnP i.σ.store mdom) = some (.const nm us) ∧
  g.c64 = BitVec.ofNat 64 mdom ∧ g.c72 = BitVec.ofNat 64 (appArgsP i.σ.store mdom).length ∧
  g.c80 = BitVec.ofNat 64 (nm + us * 2 ^ 32)

def NextInv (a : IArgs T SlotsArgs) (i : It T) (dom body : Handle) : Prop :=
  ∀ (fv b2 : Handle) (σ2 σ3 : RState),
    (@internFVarEF2 RState T.I (a.a.p.nP + (i.j - 1)) dom).run i.σ = .ok (fv, σ2) →
    (@instantiate1FastF2 RState T.I coreWalkFuel body fv 0).run σ2 = .ok (b2, σ3) →
    @ConLecheX86.F2.Prove.F11.Dread.SlotsModel.Inv RState T.I a.a.p a.fe a.a.p.nP a.a.n a.a.e a.σ i.j i.sls b2 σ3

def cuts (nd : Nat) (a : IArgs T SlotsArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab
    | .entry => "ib_class_read_slots"
    | .loop .. => "ib_class_read_slots__loop"
    | .pr .. => "ib_class_read_slots__pr"
    | .lb .. => "ib_class_read_slots__lb"
    | .ms .. => "ib_class_read_slots__ms"
    | .npc .. => "ib_class_read_slots__npc"
    | .filled .. => "ib_class_read_slots__filled"
    | .next .. => "ib_class_read_slots__next"
    | .none .. => "ib_class_read_slots__none"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (slotsC T nd).args a s ∧ (slotsC T nd).acc a s ∧
        StackAt 0 s.regs.rsp.toBitVec
    | .loop i g => fun s => Regs T a t s i.j i.sls ∧ s.regs.rbp.toBitVec.toNat = i.e ∧ ItOK T a i ∧
        Fix T nd a t ∧ i.j ≤ a.a.n ∧ InvI T a i ∧ LiveE i.σ.store i.e
    | .pr i dom body h g => fun s => Regs T a t s i.j i.sls ∧ ItOK T a i ∧ Fix T nd a t ∧
        Bind T a i dom body g ∧ s.regs.rax.toBitVec.toNat = dom ∧ s.regs.rcx.toBitVec.toNat = h ∧
        LiveE i.σ.store h ∧ piResP i.σ.store h = piResP i.σ.store dom
    | .lb i dom body h g => fun s => Regs T a t s i.j i.sls ∧ ItOK T a i ∧ Fix T nd a t ∧
        Bind T a i dom body g ∧ s.regs.rcx.toBitVec.toNat = h ∧
        (∃ u, i.σ.store.viewE? (piResP i.σ.store dom) = some (.sort u)) ∧
        (∃ th bh, i.σ.store.viewE? h = some (.forallE th bh)) ∧
        (piTysP i.σ.store dom).getLast? = (piTysP i.σ.store h).getLast?
    | .ms i dom body mdom nm us q g => fun s => Regs T a t s i.j i.sls ∧ ItOK T a i ∧ Fix T nd a t ∧
        Bind T a i dom body g ∧ Head T a i dom mdom nm us g ∧
        s.regs.rdi.toBitVec.toNat = nm ∧ s.regs.rcx.toBitVec.toNat = q ∧ q ≤ a.a.p.k ∧
        s.regs.r8.toBitVec = shMembers a.a.hdr + BitVec.ofNat 64 (40 * (a.a.p.k - q)) ∧
        ∀ t', t' < a.a.p.k - q → a.a.p.memberNames.getD t' 0 ≠ nm
    | .npc i dom body mdom nm us npc g => fun s => Regs T a t s i.j i.sls ∧ ItOK T a i ∧ Fix T nd a t ∧
        Bind T a i dom body g ∧ Head T a i dom mdom nm us g ∧
        s.regs.rax.toBitVec.toNat = npc ∧
        (@classNPcOf RState T.I a.a.p a.fe nm).run i.σ = .ok (npc, i.σ)
    | .filled i dom body mdom nm us npc g => fun s => Regs T a t s i.j i.sls ∧ ItOK T a i ∧ Fix T nd a t ∧
        Bind T a i dom body g ∧ Head T a i dom mdom nm us g ∧
        g.c88.toNat = npc ∧ g.c96 = i.top ∧
        (@classNPcOf RState T.I a.a.p a.fe nm).run i.σ = .ok (npc, i.σ) ∧
        IbRoomOK a.rb (i.top + BitVec.ofNat 64 (round8 (4 * (appArgsP i.σ.store mdom).length))) a.rl ∧
        i.top.toNat + round8 (4 * (appArgsP i.σ.store mdom).length) ≤ a.rl.toNat
    | .next i dom body g => fun s => Regs T a t s (i.j - 1) i.sls ∧ ItOK T a i ∧ Fix T nd a t ∧
        0 < i.j ∧ i.j ≤ a.a.n ∧ NextInv T a i dom body ∧ LiveE i.σ.store dom ∧ LiveE i.σ.store body ∧
        g.c48 = BitVec.ofNat 64 dom ∧ g.c56 = BitVec.ofNat 64 body
    | .none σ x φ top g => fun s => s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 136#64 ∧ s.df = false ∧
        Kept t s ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ Fix T nd a t ∧
        (@classReadSlotsF2 RState T.I a.a.p a.fe a.a.p.nP a.a.n [] a.a.p.nP a.a.e).run a.σ = .ok (none, σ) ∧
        KRep T.V a.fe x σ ∧ IGeom T a.x x ∧ KAcc T.V a.S a.B x ∧ a.σ.store.Ext σ.store ∧ φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ.store a.x.img x.img ∧
        IbRoomOK a.rb top a.rl ∧ a.rt.toNat ≤ top.toNat
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((slotsC T nd).pre a t.noMem ∗ R))
    | .loop i g | .pr i _ _ _ g | .lb i _ _ _ g | .ms i _ _ _ _ _ _ g | .npc i _ _ _ _ _ _ g | .next i _ _ g =>
        fun _ => SepProp.Satisfies (MemI T ra t a R i g)
    | .filled i _ _ mdom _ _ _ g => fun _ => SepProp.Satisfies (MemF T ra t a R i g (appArgsP i.σ.store mdom))
    | .none _ x φ top g => fun _ => SepProp.Satisfies (MemN T ra t a R x φ top g)
  meas
    | .entry => fun _ => a.a.n * ConLecheX86.Prove.F11.Dread.SlotsProof.wK + 8 * ConLecheX86.Prove.F11.Dread.SlotsProof.wW
    | .loop i _ => fun _ => (a.a.n - i.j) * ConLecheX86.Prove.F11.Dread.SlotsProof.wK + 7 * ConLecheX86.Prove.F11.Dread.SlotsProof.wW
    | .pr i _ _ h _ => fun _ => (a.a.n - i.j) * ConLecheX86.Prove.F11.Dread.SlotsProof.wK + 6 * ConLecheX86.Prove.F11.Dread.SlotsProof.wW + h
    | .lb i _ _ h _ => fun _ => (a.a.n - i.j) * ConLecheX86.Prove.F11.Dread.SlotsProof.wK + 5 * ConLecheX86.Prove.F11.Dread.SlotsProof.wW + h
    | .ms i _ _ _ _ _ q _ => fun _ => (a.a.n - i.j) * ConLecheX86.Prove.F11.Dread.SlotsProof.wK + 4 * ConLecheX86.Prove.F11.Dread.SlotsProof.wW + q
    | .npc i .. => fun _ => (a.a.n - i.j) * ConLecheX86.Prove.F11.Dread.SlotsProof.wK + 3 * ConLecheX86.Prove.F11.Dread.SlotsProof.wW
    | .filled i .. => fun _ => (a.a.n - i.j) * ConLecheX86.Prove.F11.Dread.SlotsProof.wK + 2 * ConLecheX86.Prove.F11.Dread.SlotsProof.wW
    | .next i .. => fun _ => (a.a.n - (i.j - 1)) * ConLecheX86.Prove.F11.Dread.SlotsProof.wK + ConLecheX86.Prove.F11.Dread.SlotsProof.wW
    | .none .. => fun _ => 0

end ConLecheX86.F2.Prove.F11.Dread.SlotsProof
