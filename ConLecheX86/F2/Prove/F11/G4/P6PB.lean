import ConLecheX86.F2.Prove.F11.G4.P6Spec
import ConLecheX86.F2.Prove.F11.G4.P6Model
import ConLecheX86.F2.Prove.F11.G4.P6Read
import ConLecheX86.Prove.F11.G4.P6RO
import ConLecheX86.Prove.F11.G4T.MajorNfs
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorNfs
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenLemmas
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Gen.HideBV

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P6.PB
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P6

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4.P6
open ConLecheX86.F2.Prove.F11.G4.P6.PrefixBinders (code)
open ConLecheX86.Prove.F11.G4T.MajorNfs (wpS_sat_ex wpS_sat_pure roomOK_alloc callEntry_r14' end_any')
open ConLecheX86.Prove.F11.G4T.MinorSlot (RdRO RdCellsRO RdFits)
open ConLecheX86.Prove.F11.Dread (fvarTyP)

/-! ## The G's eight words as single cells -/

theorem words8 [XHost] (a : BitVec 64) (gw : List (BitVec 64)) (h : gw.length = 8) :
    (a ↦₆₄ᵣ* gw) = ((a ↦₆₄ᵣ gw.getD 0 0#64) ∗ ((a + 8#64) ↦₆₄ᵣ gw.getD 1 0#64) ∗
      ((a + 16#64) ↦₆₄ᵣ gw.getD 2 0#64) ∗ ((a + 24#64) ↦₆₄ᵣ gw.getD 3 0#64) ∗
      ((a + 32#64) ↦₆₄ᵣ gw.getD 4 0#64) ∗ ((a + 40#64) ↦₆₄ᵣ gw.getD 5 0#64) ∗
      ((a + 48#64) ↦₆₄ᵣ gw.getD 6 0#64) ∗ ((a + 56#64) ↦₆₄ᵣ gw.getD 7 0#64)) := by
  match gw, h with
  | [w0, w1, w2, w3, w4, w5, w6, w7], _ =>
    simp only [pointsToWords64RO_cons, pointsToWords64RO_nil, sepConj_emp, List.getD_cons_zero,
      List.getD_cons_succ, BitVec.add_assoc]
    rfl

/-! ## Address forms, the arena's words `i` and `i + 1`, the answer's u32 cells -/

variable [XHost] (T : TierI)

/-! ## The cuts -/

/-- The answer's count: the parameters and the slots. -/
abbrev nN (a : IArgs T PbA) : Nat := a.a.g.nP + a.a.g.slots.length

/-- The room's top after the function's own allocation (`round8 (4 nN)` bytes). -/
abbrev top1 (a : IArgs T PbA) : BitVec 64 := a.rt + BitVec.ofNat 64 (round8 (4 * nN T a))

/-- The parameters' binders (M4b's `pbs`): `fvarTypeD` of each, at the entry's store. -/
def pbs (a : IArgs T PbA) : List Handle := a.a.g.params.map (fvarTyP a.σ.store)

/-- Handles as u32 cells. -/
abbrev u32s (l : List Handle) : List (BitVec 32) := l.map (BitVec.ofNat 32)

omit [XHost] in
theorem u32s_snoc (rt : BitVec 64) (l : List Handle) (j : Nat) (hj : j < l.length) :
    X86WP.Heap.pointsToWords32 rt (u32s (l.take (j + 1))) =
      X86WP.Heap.pointsToWords32 rt (u32s (l.take j)) ∗
        ((rt + BitVec.ofNat 64 (4 * j)) ↦₃₂ BitVec.ofNat 32 (l[j]'hj)) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, u32s, List.map_append,
    X86WP.Heap.WordList.words32_append]
  simp only [List.length_map, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj), List.map_cons, List.map_nil,
    X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil, sepConj_emp]

structure GL where
  s : Nat
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64
  acc : List Handle

structure GF where
  g : GL T
  as : List (BitVec 64)
  c : Nat
  C : Nat
  j : Nat

structure GT where
  g : GL T
  σn : RState
  v : Option Handle

inductive Cut (T : TierI) | entry | par (j : Nat) | loop (g : GL T) | find (f : GF T) | ty (y : GT T) | none (g : GL T)

/-- The measures' weight of one slot (a scan of a CCTL is shorter than `2 ^ 64`). -/
abbrev Wt : Nat := 2 ^ 66

/-- The frame: the return address, the four saved registers, the alignment slot. -/
def frameMem (ra : Int64) (t s : MachineData) : SepProp :=
  ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion s.regs.rsp.toBitVec 8

/-- The facts every cut after the entry keeps. -/
def Common (nd : Nat) (a : IArgs T PbA) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧ s.regs.rbx.toBitVec = a.a.G ∧
    s.regs.r12.toBitVec = a.rt ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (pbC T nd).args a s0 ∧ (pbC T nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ a.rt.toNat + round8 (4 * nN T a) ≤ a.rl.toNat ∧
    IbRoomOK a.rb (top1 T a) a.rl ∧ (top1 T a).toNat = a.rt.toNat + round8 (4 * nN T a) ∧
    a.a.g.params.length = a.a.g.nP

def ParRegs (nd : Nat) (a : IArgs T PbA) (t s : MachineData) (j : Nat) : Prop :=
  Common T nd a t s ∧ s.regs.r8.toBitVec = gParams a.a.q.gw ∧ s.regs.rcx.toBitVec.toNat = j ∧ j ≤ a.a.g.nP

def parMem (a : IArgs T PbA) (R : SepProp) (ra : Int64) (t s : MachineData) (j : Nat) : SepProp :=
  frameMem ra t s ∗ KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb (top1 T a) a.rl ∗
    GRO a.a.G a.a.g a.a.q ∗ X86WP.Heap.pointsToWords32 a.rt (u32s ((pbs T a).take j)) ∗
    memRegion (a.rt + BitVec.ofNat 64 (4 * j)) (round8 (4 * nN T a) - 4 * j) ∗
    memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

def LoopRegs (nd : Nat) (a : IArgs T PbA) (t s : MachineData) (g : GL T) : Prop :=
  Common T nd a t s ∧ s.regs.rbp.toBitVec.toNat = g.s ∧
    s.regs.r13.toBitVec.toNat = ((a.a.g.slots.take g.s).filter isMot).length ∧ g.s ≤ a.a.g.slots.length ∧
    g.acc.length = g.s ∧ (∀ h ∈ g.acc, h < 2 ^ 32) ∧ (∀ h ∈ g.acc, LiveE g.σ.store h) ∧
    @SDone RState T.I a.a.g a.σ g.s g.σ g.acc ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧
    (top1 T a).toNat ≤ g.rt.toNat ∧ IbRoomOK a.rb g.rt a.rl

def loopMem (a : IArgs T PbA) (R : SepProp) (ra : Int64) (t s : MachineData) (g : GL T) : SepProp :=
  frameMem ra t s ∗ KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗
    GRO a.a.G a.a.g a.a.q ∗ X86WP.Heap.pointsToWords32 a.rt (u32s (pbs T a ++ g.acc)) ∗
    memRegion (a.rt + BitVec.ofNat 64 (4 * (a.a.g.nP + g.s))) (round8 (4 * nN T a) - 4 * (a.a.g.nP + g.s)) ∗
    memRegion (top1 T a) (g.rt.toNat - (top1 T a).toNat) ∗
    memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

def FindRegs (nd : Nat) (a : IArgs T PbA) (t s : MachineData) (f : GF T) : Prop :=
  LoopRegs T nd a t s f.g ∧ f.g.s < a.a.g.slots.length ∧
    (∃ ihs, a.a.g.slots[f.g.s]? = some (.minor f.c f.C ihs)) ∧ f.c < a.a.g.ctors.length ∧ f.C < 2 ^ 32 ∧
    s.regs.rsi.toBitVec.toNat = f.c ∧ s.regs.r11.toBitVec.toNat = f.C ∧
    s.regs.rdx.toBitVec.toNat = a.a.g.nP + f.g.s ∧ f.as.length = a.a.g.ctors.length ∧
    RdOK (gCtors a.a.q.gw) (8 * f.as.length) ∧
    s.regs.r10.toBitVec.toNat = (a.a.g.ctors.getD f.c []).length ∧ s.regs.r8.toBitVec = cctAt f.as f.c f.j ∧
    s.regs.rcx.toBitVec.toNat = f.j ∧ f.j ≤ (a.a.g.ctors.getD f.c []).length ∧
    ∀ i (hl : i < (a.a.g.ctors.getD f.c []).length), i < f.j → ((a.a.g.ctors.getD f.c [])[i]).cv.name ≠ f.C

def findMem (a : IArgs T PbA) (R : SepProp) (ra : Int64) (t s : MachineData) (f : GF T) : SepProp :=
  (gCtors a.a.q.gw ↦₆₄ᵣ* f.as) ∗ CctlRO (f.as.getD f.c 0#64) (a.a.g.ctors.getD f.c []) ∗ loopMem T a R ra t s f.g

def TyRegs (nd : Nat) (a : IArgs T PbA) (t s : MachineData) (y : GT T) : Prop :=
  Common T nd a t s ∧ s.regs.rbp.toBitVec.toNat = y.g.s ∧
    s.regs.r13.toBitVec.toNat = ((a.a.g.slots.take (y.g.s + 1)).filter isMot).length ∧
    y.g.s < a.a.g.slots.length ∧ y.g.acc.length = y.g.s ∧ (∀ h ∈ y.g.acc, h < 2 ^ 32) ∧
    (∀ h ∈ y.g.acc, LiveE y.g.σ.store h) ∧ @SDone RState T.I a.a.g a.σ y.g.s y.σn y.g.acc ∧
    (∃ sl, a.a.g.slots[y.g.s]? = some sl ∧ (@slotTy RState T.I a.a.g y.g.s sl).run y.σn = .ok (y.v, y.g.σ)) ∧
    resOH y.v y.g.σ s ∧ KRep T.V a.fe y.g.x y.g.σ ∧ IGeom T a.x y.g.x ∧ KAcc T.V a.S a.B y.g.x ∧
    a.σ.store.Ext y.g.σ.store ∧ y.g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store y.g.σ.store a.x.img y.g.x.img ∧ (top1 T a).toNat ≤ y.g.rt.toNat ∧ IbRoomOK a.rb y.g.rt a.rl

def NoneRegs (nd : Nat) (a : IArgs T PbA) (t s : MachineData) (g : GL T) : Prop :=
  Common T nd a t s ∧ g.s ≤ a.a.g.slots.length ∧ g.acc.length = g.s ∧
    (@ClassGen.prefixBindersF2 RState T.I a.a.g) a.σ = .ok (Option.none, g.σ) ∧ KRep T.V a.fe g.x g.σ ∧
    IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧
    (top1 T a).toNat ≤ g.rt.toNat ∧ IbRoomOK a.rb g.rt a.rl

def cuts (nd : Nat) (a : IArgs T PbA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab | .entry => "ib_class_prefix_binders" | .par _ => "ib_class_prefix_binders__par"
      | .loop _ => "ib_class_prefix_binders__loop" | .find _ => "ib_class_prefix_binders__find"
      | .ty _ => "ib_class_prefix_binders__ty" | .none _ => "ib_class_prefix_binders__none"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (pbC T nd).args a s ∧ (pbC T nd).acc a s
    | .par j => fun s => ParRegs T nd a t s j
    | .loop g => fun s => LoopRegs T nd a t s g
    | .find f => fun s => FindRegs T nd a t s f
    | .ty y => fun s => TyRegs T nd a t s y
    | .none g => fun s => NoneRegs T nd a t s g
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((pbC T nd).pre a t.noMem ∗ R))
    | .par j => fun s => SepProp.Satisfies (parMem T a R ra t s j)
    | .loop g => fun s => SepProp.Satisfies (loopMem T a R ra t s g)
    | .find f => fun s => SepProp.Satisfies (findMem T a R ra t s f)
    | .ty y => fun s => SepProp.Satisfies (loopMem T a R ra t s y.g)
    | .none g => fun s => SepProp.Satisfies (loopMem T a R ra t s g)
  meas
    | .entry => fun _ => a.a.g.slots.length * Wt + a.a.g.nP + 2
    | .par j => fun _ => a.a.g.slots.length * Wt + (a.a.g.nP - j) + 1
    | .loop g => fun _ => (a.a.g.slots.length - g.s) * Wt
    | .find f => fun _ => (a.a.g.slots.length - f.g.s - 1) * Wt + 3 + ((a.a.g.ctors.getD f.c []).length - f.j)
    | .ty y => fun _ => (a.a.g.slots.length - y.g.s - 1) * Wt + 1
    | .none _ => fun _ => 0

omit [XHost] in
theorem live_factsU {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hl : LiveE st h) :
    h ≠ 0 ∧ h + 3 ≤ img.us.length ∧ img.us.length ≤ 2 ^ 32 ∧ h < img.us.length ∧ h < 2 ^ 32 := by
  obtain ⟨e, hv⟩ := Option.isSome_iff_exists.1 hl
  obtain ⟨-, -, h2, hu, h32⟩ := ConLecheX86.Prove.Store.live_facts2 hok hv
  have h3 : 3 ≤ (Node.e e).units := by
    unfold Node.units; split
    · lia
    · have := ConLecheX86.Prove.F11.words_e_ge e; lia
  have := hok.wf2.cap_le
  have := hok.arena.len
  refine ⟨by lia, by lia, by lia, by lia, h32⟩

omit [XHost] in
/-- The tag byte of a live expression node (the low byte of unit `h`, `movzbl 0(%r15,%rdx,4)`), zero-extended. -/
theorem tag32U {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) :
    BitVec.setWidth 32 (BitVec.setWidth 8 (img.us.getD h 0#32)) =
      BitVec.ofNat 32 (ConLecheX86.Prove.Store.tagOf (.e e)) := by
  have ht := ConLecheX86.F2.Prove.F11.viewE_tag hok.arena hv
  have hlt : ConLecheX86.Prove.Store.tagOf (.e e) < 256 := by
    cases e <;> simp [ConLecheX86.Prove.Store.tagOf]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have h0 : (img.us.getD h 0#32).toNat % 256 = ConLecheX86.Prove.Store.tagOf (.e e) := ht
  lia

omit [XHost] in
/-- An fvar (tag byte 2) lies in at least four units of the arena: its type unit `h + 3` is inside. -/
theorem fvar_spanU {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) (ht : BitVec.ofNat 32 (ConLecheX86.Prove.Store.tagOf (.e e)) = 2#32) :
    h + 4 ≤ img.us.length := by
  have hs := (ConLecheX86.F2.Prove.F11.viewE_span hok.wf2 hok.arena hv).2
  cases e with
  | fvar i ty =>
    simp [Node.units, Node.small, Node.words] at hs
    exact Nat.le_trans (Nat.add_le_add_left (by decide : 4 ≤ 6) h) hs
  | _ => simp [ConLecheX86.Prove.Store.tagOf] at ht

def KRestU (S B : BitVec 64) (x : KImg T.V) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 S x.img.tapp ∗
    HotCellsLam2 S x.img.tlam ∗
    HotCellsPi2 S x.img.tpi ∗
    T.V.T.cells S x.tv ∗ T.V.envCells S B x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ T.V.keptCells S B x.kept

omit [XHost] in
theorem kcells_eqU (S B : BitVec 64) (x : KImg T.V) :
    ConLecheX86.F2.Prove.F7.KCells T.V S B x = (X86WP.Heap.pointsToWords32 B x.img.us) ∗ KRestU T S B x := by
  simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2, KRestU, sepConj_assoc]

/-! ## The exits' pieces: the model's answer, the bounds, the answer's room -/

omit [XHost] in
/-- `fvarTypeD` of a live handle is a u32. -/
theorem fvarTyP_lt {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} (hl : LiveE st h) :
    fvarTyP st h < 2 ^ 32 := by
  obtain ⟨_, _, _, _, hi32⟩ := live_factsU hok hl
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hl
  unfold fvarTyP; rw [hv]
  cases v with
  | fvar i ty =>
    have hfb : FixBounds (.e (.fvar i ty)) := fixBounds_of_live hok.wf (ConLecheX86.Link.node?_of_viewE hv) rfl
    simp only [FixBounds] at hfb
    exact hfb.2
  | _ => exact hi32

omit [XHost] in
/-- The parameters' binders are u32s. -/
theorem pbs_lt (a : IArgs T PbA) (hrep : KRep T.V a.fe a.x a.σ) (hlive : P2.GLive a.σ.store a.a.g) :
    ∀ h ∈ pbs T a, h < 2 ^ 32 := by
  intro h hh
  simp only [pbs, List.mem_map] at hh
  obtain ⟨x, hx, rfl⟩ := hh
  exact fvarTyP_lt hrep.1 (hlive.params x hx)

omit [XHost] in
/-- The type of a live `fvar` node is a live expression node (`WF.decodes`). -/
theorem fvar_ty_live {st : Store} (hwf : st.WF) {h i ty : Nat} (hv : st.viewE? h = some (.fvar i ty)) :
    LiveE st ty := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hs
  have hd : (st.decodeE ty).isSome := by simpa using hs
  rw [Store.decodeE.eq_def] at hd
  show (st.viewE? ty).isSome = true
  cases hvb : st.viewE? ty with
  | none => rw [hvb] at hd; simp at hd
  | some _ => rfl

omit [XHost] in
/-- `fvarTypeD` of a live handle is live. -/
theorem fvarTyP_live {st : Store} (hwf : st.WF) {h : Handle} (hl : LiveE st h) : LiveE st (fvarTyP st h) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hl
  unfold fvarTyP; rw [hv]
  cases v with
  | fvar i ty => exact fvar_ty_live hwf hv
  | _ => exact hl

omit [XHost] in
/-- The parameters' binders are live. -/
theorem pbs_live (a : IArgs T PbA) (hrep : KRep T.V a.fe a.x a.σ) (hlive : P2.GLive a.σ.store a.a.g) :
    ∀ h ∈ pbs T a, LiveE a.σ.store h := by
  intro h hh
  simp only [pbs, List.mem_map] at hh
  obtain ⟨x, hx, rfl⟩ := hh
  exact fvarTyP_live hrep.1.wf (hlive.params x hx)

omit [XHost] in
theorem pbs_length (a : IArgs T PbA) (hn : a.a.g.params.length = a.a.g.nP) : (pbs T a).length = a.a.g.nP := by
  simp only [pbs, List.length_map, hn]

omit [XHost] in
/-- **The model's `some` answer** after every slot: the parameters' binders, then the slots' types. -/
theorem pb_model_some (a : IArgs T PbA) {σ' : RState} {acc : List Handle} (hlive : P2.GLive a.σ.store a.a.g)
    (hd : @SDone RState T.I a.a.g a.σ a.a.g.slots.length σ' acc) :
    (@ClassGen.prefixBindersF2 RState T.I a.a.g) a.σ = .ok (some (pbs T a ++ acc), σ') := by
  have hp : ∀ x ∈ a.a.g.params, ((@IndCtx.store RState T.I a.σ).viewE? x).isSome := by
    rw [T.store_eq]; exact hlive.params
  have := @prefixBinders_run RState T.I a.a.g a.σ σ' (some acc) hp (@ConLecheX86.F2.Prove.F11.G4.P6.SDone.last RState T.I _ _ _ _ hd)
  rw [T.store_eq] at this
  exact this

omit [XHost] in
/-- **The model's `none` answer** at a slot whose type is `none`. -/
theorem pb_model_none (a : IArgs T PbA) {σn σ' : RState} {n : Nat} {acc : List Handle}
    (hlive : P2.GLive a.σ.store a.a.g) (hn : n < a.a.g.slots.length)
    (hd : @SDone RState T.I a.a.g a.σ n σn acc)
    (ht : (@slotTy RState T.I a.a.g n a.a.g.slots[n]).run σn = .ok (Option.none, σ')) :
    (@ClassGen.prefixBindersF2 RState T.I a.a.g) a.σ = .ok (Option.none, σ') := by
  have hp : ∀ x ∈ a.a.g.params, ((@IndCtx.store RState T.I a.σ).viewE? x).isSome := by
    rw [T.store_eq]; exact hlive.params
  exact @prefixBinders_run RState T.I a.a.g a.σ σ' Option.none hp (@ConLecheX86.F2.Prove.F11.G4.P6.SDone.stop RState T.I _ _ _ _ _ _ hn hd ht)

omit [XHost] in
/-- The stack area at the frame of four pushed words and the alignment slot, from the loop's `rsp` `r` (the
entry's `r + 40`). -/
theorem frame5s {lo r : BitVec 64} (h : lo.toNat + 40 ≤ (r + 40#64).toNat) :
    memRegion lo ((r + 40#64).toNat - lo.toNat) = memRegion r 8 ∗ (memRegion (r + 8#64) 8 ∗
      (memRegion (r + 16#64) 8 ∗ (memRegion (r + 24#64) 8 ∗ (memRegion (r + 32#64) 8 ∗
        memRegion lo (r.toNat - lo.toNat))))) := by
  rw [ConLecheX86.Prove.F7.Whnf.frame5 h]
  have e1 : r + 40#64 - 40#64 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r + 40#64 - 32#64 = r + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r + 40#64 - 24#64 = r + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r + 40#64 - 16#64 = r + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r + 40#64 - 8#64 = r + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5]

omit [XHost] in
theorem pointsTo32_memRegion (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := pointsToBytes_memRegion a (bytesW .W32 v)
  rw [← ptsW_eq] at h; simp only [bytesW_length, Width.bytes] at h; exact h

omit [XHost] in
/-- Written u32 cells given back as bytes. -/
theorem words32_memRegion : ∀ (a : BitVec 64) (vs : List (BitVec 32)), 4 * vs.length ≤ 2 ^ 64 →
    (X86WP.Heap.pointsToWords32 a vs ⊢ memRegion a (4 * vs.length))
  | a, [], _ => by rw [X86WP.Heap.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact entails_refl _
  | a, v :: vs, h => by
    rw [X86WP.Heap.pointsToWords32_cons, List.length_cons, show 4 * (vs.length + 1) = 4 + 4 * vs.length by lia,
      memRegion_split _ _ _ (by simp only [List.length_cons] at h; lia)]
    exact sepConj_mono (pointsTo32_memRegion a v) (words32_memRegion (a + 4#64) vs (by simp only [List.length_cons] at h; lia))

omit [XHost] in
/-- **The answer's room given back as bytes** (the `none` exit): the written cells, the rest of the answer's
room, the callees' part. -/
theorem ans_region (a : IArgs T PbA) (l : List Handle) (rt' : BitVec 64) (n : Nat) (hl : l.length = n)
    (hn : 4 * n ≤ round8 (4 * nN T a)) (htop : (top1 T a).toNat = a.rt.toNat + round8 (4 * nN T a))
    (hle : (top1 T a).toNat ≤ rt'.toNat) :
    (X86WP.Heap.pointsToWords32 a.rt (u32s l) ∗ memRegion (a.rt + BitVec.ofNat 64 (4 * n)) (round8 (4 * nN T a) - 4 * n) ∗
      memRegion (top1 T a) (rt'.toNat - (top1 T a).toNat)) ⊢ memRegion a.rt (rt'.toNat - a.rt.toNat) := by
  have hrt := rt'.isLt
  have hw := words32_memRegion a.rt (u32s l) (by simp only [u32s, List.length_map]; lia)
  simp only [u32s, List.length_map, hl] at hw
  have e : rt'.toNat - a.rt.toNat = 4 * n + ((round8 (4 * nN T a) - 4 * n) + (rt'.toNat - (top1 T a).toNat)) := by
    lia
  rw [e, memRegion_split _ _ _ (by lia), memRegion_split _ _ _ (by lia)]
  have hb : a.rt + BitVec.ofNat 64 (4 * n) + BitVec.ofNat 64 (round8 (4 * nN T a) - 4 * n) = top1 T a := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; lia
  rw [hb]
  exact sepConj_mono_left hw

/-! ## The entry: the frame, the answer's room, on to `__par 0` -/

theorem r_entry {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hal0 : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (a : IArgs T PbA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T nd a R ra t).Region ((pbC T nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hlive, hctl, hsz⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, hxa, harea⟩ := id hacc
  have hneed' : a.lo.toNat + (48 + nd) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h40 : a.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) h40
  refine wpS_sat_pure (by
    conv =>
      lhs
      simp only [pbC, pbSig]
      delta ibC MachineData.noMem
      dsimp only
      simp only [GRO, GROw, sepConj_assoc, sepConj_pure_left_comm]
    exact entails_refl _) (fun hG => ?_)
  obtain ⟨hgok, hGrd, hsl, hfits, hRDa, hSAa⟩ := hG
  have hGrd0 := hGrd
  rw [← hdi] at hGrd
  rw [words8 _ _ hgok.len]
  simp only [RdRO, RdCellsRO]
  rw [← hsp, ConLecheX86.Prove.F7.Whnf.frame5 h40, ← hdi]
  xrunH hk
  have hr0 := s.regs.rsp.toBitVec.isLt
  have hr40 : (s.regs.rsp.toBitVec - 40#64).toNat = s.regs.rsp.toBitVec.toNat - 40 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hlo' : s.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 ((s.regs.rsp.toBitVec - 40#64).toNat - a.lo.toNat) =
      a.lo := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hr40]; lia
  xcallRe hal0 with (⟨a.rb, a.rt, a.rl⟩ : AllocArgs)
  case room => exact (s.regs.rsp.toBitVec - 40#64).toNat - a.lo.toNat
  case hroom => rw [hr40]; lia
  case hD => lia
  case hmem =>
    simp only [Reg64s.get64, ibAllocC, callEntry_r14']
    rw [hlo', h14]
    xent
  case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; rw [hr40]; lia
  case hdf => exact hdf
  case hargs => exact hroom
  case hacc => show IbRoomAcc _ _ _; rw [callEntry_r14']; rw [h14]; exact hra
  case hstk =>
    have := (harea.below (n := 48) (by lia)).guard (slack := 0) (by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
    simp only [Reg64s.get64]
    rwa [show s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 48 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  case hend =>
    intro ra' a' s' hg hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
    · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
    · exact end_any' hm' (by xent)
  case hret =>
    intro s' hres
    obtain ⟨hrax, hrdi⟩ := hres
    have hrax' : s'.regs.rax.toBitVec = a.rt := hrax
    refine wpS_sat_pure (by
      conv => lhs; simp only [ibAllocC, sepConj_assoc, sepConj_pure_left_comm]
      exact entails_refl _) (fun hal1 => ?_)
    simp only [Reg64s.get64, callEntry_r14', ConLecheX86.Prove.F11.G4T.MajorNfs.callEntry_rdi'] at hal1 ⊢
    rw [hlo', h14]
    xrunH hk
    obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
    have hnp : (BitVec.setWidth 32 (a.a.q.gw.getD 0 0#64)).toNat = a.a.g.nP := hgok.np
    have hns : a.a.q.rd.slots.length < 2 ^ 32 := hfits.2.1
    have hnp32 := (BitVec.setWidth 32 (a.a.q.gw.getD 0 0#64)).isLt
    have hN : ((BitVec.setWidth 64 (BitVec.ofNat 32 a.a.q.rd.slots.length) +
        BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 0 0#64))) <<< 2).toNat = 4 * nN T a := by
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
        BitVec.toNat_ofNat, hnp, Nat.shiftLeft_eq, hsl]
      rw [hsl] at hns
      simp only [nN]
      lia
    rw [hN] at hal1
    have hr8 : round8 (4 * nN T a) ≤ a.rl.toNat - a.rt.toNat := by
      have := hroom.al_top; have := hroom.al_lim; have := hroom.le2
      unfold round8; lia
    have hr8m : round8 (4 * nN T a) % 8 = 0 := by unfold round8; lia
    obtain ⟨hroom8, ht8⟩ := roomOK_alloc hroom hr8 hr8m
    xcut (.par 0)
    · refine ⟨⟨?_, hdi, hrax', h14', h15', by first | rfl | exact hdf, hkept, by rw [← h14']; exact h14,
        by rw [← h15']; exact h15, ⟨s, hsp, hargs, hacc⟩, by rw [← hsp]; exact hal, by have := hroom.le2; lia, hroom8, ht8, hgok.nparams⟩,
        rfl, rfl, Nat.zero_le _⟩
      show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 40#64 + 40#64
      rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
    · rw [hN] at hm
      simp only [parMem, frameMem, List.take_zero, List.map_nil, X86WP.Heap.pointsToWords32_nil, Nat.mul_zero,
        Nat.sub_zero, BitVec.add_zero, emp_sepConj, GRO, GROw, words8 _ _ hgok.len, RdRO, RdCellsRO]
      rw [pure_sepConj_of_true ⟨hgok, hGrd0, hsl, hfits, hRDa, hSAa⟩]
      rw [hbx, hbp, h12, h13] at hm
      rw [← hdi]
      xnormt
      xsep hm
    · show a.a.g.slots.length * Wt + (a.a.g.nP - 0) + 1 < a.a.g.slots.length * Wt + a.a.g.nP + 2; lia

set_option maxHeartbeats 1000000 in
theorem r_par {k : Nat} (hk : XInfixAt code k) (nd : Nat) (a : IArgs T PbA) (R : SepProp) (ra : Int64)
    (t : MachineData) (j : Nat) :
    (cuts T nd a R ra t).Region ((pbC T nd).Outcome 0 a R ra t) (.par j) := by
  xenter hk
  obtain ⟨hC, h8, hcx, hj⟩ := hpre
  obtain ⟨hsp, hbx, h12, h14, h15, hdf, hkept, h14t, h15t, ⟨s0, hs0, hargs, hacc⟩, hal, hrl, hroom1, htop1, hpn⟩ := id hC
  obtain ⟨h14a, h15a, ⟨hdi, hlive, hctl, hsz⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, hxa, harea⟩ := id hacc
  refine wpS_sat_pure (by
    conv =>
      lhs
      simp only [parMem, GRO, GROw, sepConj_assoc, sepConj_pure_left_comm]
    exact entails_refl _) (fun hG => ?_)
  obtain ⟨hgok, hGrd, hsl, hfits, hRDa, hSAa⟩ := hG
  have hGrd0 := hGrd
  refine wpS_sat_ex (by
    conv =>
      lhs
      rw [HsRO]
      simp only [sepConj_sepExists, sepExists_sepConj]
    exact entails_refl _) (fun vs => ?_)
  refine wpS_sat_pure (by
    conv =>
      lhs
      simp only [sepConj_assoc, sepConj_pure_left_comm]
    exact entails_refl _) (fun hV => ?_)
  obtain ⟨hvs, hVa⟩ := hV
  have hnp : a.a.g.params.length = a.a.g.nP := hgok.nparams
  have hvl : vs.length = a.a.g.nP := by rw [← hnp, ← hvs, List.length_map]
  rw [words8 _ _ hgok.len, ← hbx]
  by_cases hjn : j < a.a.g.nP
  · have hlt : s.regs.rcx.toBitVec.toNat < vs.length := by rw [hcx, hvl]; exact hjn
    rw [← h8, ConLecheX86.Prove.F9.words32RO_splitB _ s.regs.rcx.toBitVec vs hlt]
    rw [← hbx] at hGrd
    have hjv : j < vs.length := by lia
    have hjp : j < a.a.g.params.length := by lia
    have hPj : (vs.getD j 0#32).toNat = a.a.g.params[j] := by
      simp only [← hvs, List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjv,
        Option.getD_some]
    have hl : LiveE a.σ.store (vs.getD j 0#32).toNat := by rw [hPj]; exact hlive.params _ (List.getElem_mem _)
    have hok := hrep.1
    obtain ⟨_, _, hwsl, hsp1, hi32⟩ := live_factsU hok hl
    obtain ⟨ev, hv⟩ := Option.isSome_iff_exists.1 hl
    rw [← hcx] at hl hsp1 hi32 hv
    have hsp2 : (vs.getD s.regs.rcx.toBitVec.toNat 0#32).toNat + 1 ≤ a.x.img.us.length := hsp1
    have hidx : (BitVec.setWidth 64 (vs.getD s.regs.rcx.toBitVec.toNat 0#32)).toNat =
        (vs.getD s.regs.rcx.toBitVec.toNat 0#32).toNat := by
      rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by lia)
    have hB : a.B = s.regs.r15.toBitVec := by rw [← h15t, ← h15]
    have hrA : RdOK s.regs.r15.toBitVec (4 * a.x.img.us.length) := by rw [← hB]; exact hka.1.2.1
    rw [kcells_eqU, show X86WP.Heap.pointsToWords32 a.B a.x.img.us =
      X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec a.x.img.us by rw [hB]]
    have hc4 : s.regs.rcx.toBitVec * 4#64 = BitVec.ofNat 64 (4 * j) := by
      rw [← ConLecheX86.Prove.F9.ofNat_mul4, ← hcx, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have a0 : RdOK (s.regs.r8.toBitVec + s.regs.rcx.toBitVec * 4#64) 4 := by
      rw [hc4, h8]; exact hVa.sub _ _ (by lia)
    have hr8 : 4 * j + 4 ≤ round8 (4 * nN T a) := by unfold round8; simp only [nN]; lia
    have hrt4 : a.rt + BitVec.ofNat 64 (4 * j) = s.regs.r12.toBitVec + s.regs.rcx.toBitVec * 4#64 := by
      rw [h12, hc4]
    have a3 : WrOK (s.regs.r12.toBitVec + s.regs.rcx.toBitVec * 4#64) 4 := by
      rw [← hrt4]; exact hra.2.2.2.sub _ _ (by lia)
    have hn64 : round8 (4 * nN T a) - 4 * j < 2 ^ 64 := by have := a.rl.isLt; lia
    have hnp0 : (BitVec.setWidth 32 (a.a.q.gw.getD 0 0#64)).toNat = a.a.g.nP := hgok.np
    have hfv := ConLecheX86.F2.Prove.F11.G4.P6.inline_fvTy32 hok.wf2 hok.arena hv
      (u := vs.getD s.regs.rcx.toBitVec.toNat 0#32) rfl
    simp only [BitVec.ofNat_eq_ofNat] at hfv
    rw [hrt4]
    xrunH hk
    ·
      rename_i _ hc
      rw [hidx] at hc
      rw [if_pos hc] at hfv
      have hc2 : BitVec.ofNat 32 (ConLecheX86.Prove.Store.tagOf (.e ev)) = 2#32 := by rw [← tag32U hok hv]; exact hc
      have hsp4 : (vs.getD s.regs.rcx.toBitVec.toNat 0#32).toNat + 4 ≤ a.x.img.us.length := fvar_spanU hok hv hc2
      xrunH hk
      have hpl : j < (pbs T a).length := by simp only [pbs, List.length_map]; lia
      have hpbj : (pbs T a)[j]'hpl = fvarTyP a.σ.store (vs.getD s.regs.rcx.toBitVec.toNat 0#32).toNat := by
        simp only [pbs, List.getElem_map]; rw [hcx, hPj]
      have hval := hfv.symm
      have hrt5 : a.rt + BitVec.ofNat 64 (4 * (j + 1)) = s.regs.r12.toBitVec + s.regs.rcx.toBitVec * 4#64 + 4#64 := by
        rw [← hrt4]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      xcut (.par (j + 1))
      · refine ⟨hC, h8, ?_, by lia⟩
        show (s.regs.rcx.toBitVec + 1#64).toNat = j + 1
        rw [BitVec.toNat_add, hcx]; simp only [BitVec.toNat_ofNat]; lia
      · simp only [parMem, GRO, GROw, frameMem]
        simp only [frameMem] at hm
        rw [HsRO]
        simp only [sepConj_sepExists, sepExists_sepConj]
        refine SepProp.Satisfies.mono (sepExists_intro vs) ?_
        rw [pure_sepConj_of_true ⟨hgok, hGrd0, hsl, hfits, hRDa, hSAa⟩, pure_sepConj_of_true ⟨hvs, hVa⟩]
        rw [u32s_snoc _ _ _ hpl, hpbj, hval, words8 _ _ hgok.len, ← hbx, ← h8,
          ConLecheX86.Prove.F9.words32RO_splitB _ s.regs.rcx.toBitVec vs hlt, kcells_eqU,
          show X86WP.Heap.pointsToWords32 a.B a.x.img.us =
            X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec a.x.img.us by rw [hB], hrt4, hrt5,
          show round8 (4 * nN T a) - 4 * (j + 1) = round8 (4 * nN T a) - 4 * j - 0 - 4 by lia]
        rw [hidx] at hm
        xsep hm
      · show a.a.g.slots.length * Wt + (a.a.g.nP - (j + 1)) + 1 < a.a.g.slots.length * Wt + (a.a.g.nP - j) + 1
        lia
    ·
      rename_i he _ _
      have := congrArg BitVec.toNat he
      rw [BitVec.toNat_setWidth, hnp0, hcx] at this
      lia
    ·
      rename_i _ hc
      rw [hidx] at hc
      have hc' : BitVec.setWidth 32 (BitVec.setWidth 8 (a.x.img.us.getD (vs.getD s.regs.rcx.toBitVec.toNat 0#32).toNat
          0#32)) ≠ 2#32 := by simpa using hc
      rw [if_neg hc'] at hfv
      have hpl : j < (pbs T a).length := by simp only [pbs, List.length_map]; lia
      have hpbj : (pbs T a)[j]'hpl = fvarTyP a.σ.store (vs.getD s.regs.rcx.toBitVec.toNat 0#32).toNat := by
        simp only [pbs, List.getElem_map]; rw [hcx, hPj]
      have hval := hfv.symm
      have hrt5 : a.rt + BitVec.ofNat 64 (4 * (j + 1)) = s.regs.r12.toBitVec + s.regs.rcx.toBitVec * 4#64 + 4#64 := by
        rw [← hrt4]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      xcut (.par (j + 1))
      · refine ⟨hC, h8, ?_, by lia⟩
        show (s.regs.rcx.toBitVec + 1#64).toNat = j + 1
        rw [BitVec.toNat_add, hcx]; simp only [BitVec.toNat_ofNat]; lia
      · simp only [parMem, GRO, GROw, frameMem]
        simp only [frameMem] at hm
        rw [HsRO]
        simp only [sepConj_sepExists, sepExists_sepConj]
        refine SepProp.Satisfies.mono (sepExists_intro vs) ?_
        rw [pure_sepConj_of_true ⟨hgok, hGrd0, hsl, hfits, hRDa, hSAa⟩, pure_sepConj_of_true ⟨hvs, hVa⟩]
        rw [u32s_snoc _ _ _ hpl, hpbj, hval, words8 _ _ hgok.len, ← hbx, ← h8,
          ConLecheX86.Prove.F9.words32RO_splitB _ s.regs.rcx.toBitVec vs hlt, kcells_eqU,
          show X86WP.Heap.pointsToWords32 a.B a.x.img.us =
            X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec a.x.img.us by rw [hB], hrt4, hrt5,
          show round8 (4 * nN T a) - 4 * (j + 1) = round8 (4 * nN T a) - 4 * j - 0 - 4 by lia]
        xsep hm
      · show a.a.g.slots.length * Wt + (a.a.g.nP - (j + 1)) + 1 < a.a.g.slots.length * Wt + (a.a.g.nP - j) + 1
        lia
  · have hjn' : j = a.a.g.nP := by lia
    subst hjn'
    have hnp0 : (BitVec.setWidth 32 (a.a.q.gw.getD 0 0#64)).toNat = a.a.g.nP := hgok.np
    rw [← hbx] at hGrd
    xrunH hk
    ·
      have hne : (s.regs.rcx.toBitVec == BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 0 0#64))) = false := by
        assumption
      have hne' : s.regs.rcx.toBitVec ≠ BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 0 0#64)) := by
        simpa using hne
      exact absurd (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, hnp0, hcx]; lia)) hne'
    ·
      xcut (.loop ⟨0, a.σ, a.x, a.φ, top1 T a, []⟩)
      · refine ⟨hC, rfl, ?_, Nat.zero_le _, rfl, by simp, by simp, @ConLecheX86.F2.Prove.F11.G4.P6.SDone.zero RState T.I a.a.g a.σ, hrep, ConLecheX86.F2.Prove.F11.IGeom.refl T a.x, hka,
          Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, Nat.le_refl _, hroom1⟩
        simp
      · have hpl : (pbs T a).length = a.a.g.nP := by simp only [pbs, List.length_map]; lia
        simp only [loopMem, GRO, GROw, frameMem]
        simp only [frameMem] at hm
        rw [HsRO]
        simp only [sepConj_sepExists, sepExists_sepConj]
        refine SepProp.Satisfies.mono (sepExists_intro vs) ?_
        rw [pure_sepConj_of_true ⟨hgok, hGrd0, hsl, hfits, hRDa, hSAa⟩, pure_sepConj_of_true ⟨hvs, hVa⟩]
        rw [List.take_of_length_le (Nat.le_of_eq hpl)] at hm
        rw [words8 _ _ hgok.len, ← hbx, List.append_nil, Nat.add_zero, Nat.sub_self, memRegion_zero, emp_sepConj]
        xsep hm
      · show (a.a.g.slots.length - 0) * Wt < a.a.g.slots.length * Wt + (a.a.g.nP - a.a.g.nP) + 1
        rw [Nat.sub_zero]; lia

theorem r_none {k : Nat} (hk : XInfixAt code k) (nd : Nat) (a : IArgs T PbA) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : GL T) :
    (cuts T nd a R ra t).Region ((pbC T nd).Outcome 0 a R ra t) (.none g) := by
  xenter hk
  obtain ⟨hC, hsle, hlen, hmod, hrep', hgeo, hka', hext, hφ', hext_pk, htop', hroom'⟩ := hpre
  obtain ⟨hsp, hbx, h12, h14, h15, hdf, hkept, h14t, h15t, ⟨s0, hs0, hargs, hacc⟩, hal, hrl, hroom1, htop1, hpn⟩ := id hC
  obtain ⟨h14a, h15a, ⟨hdi, hlive, hctl, hsz⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, hxa, harea⟩ := id hacc
  have hr0 := s.regs.rsp.toBitVec.isLt
  have hneed' : a.lo.toNat + (48 + nd) ≤ s0.regs.rsp.toBitVec.toNat := hneed
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by lia)
  have ht40 : s0.regs.rsp.toBitVec - BitVec.ofNat 64 40 = s.regs.rsp.toBitVec := by
    rw [hs0, hsp]; exact BitVec.add_sub_cancel _ _
  rw [ht40] at hsr hsw
  have r8 : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := hsr.sub 8 8 (by lia)
  have r16 : RdOK (s.regs.rsp.toBitVec + 16#64) 8 := hsr.sub 16 8 (by lia)
  have r24 : RdOK (s.regs.rsp.toBitVec + 24#64) 8 := hsr.sub 24 8 (by lia)
  have r32 : RdOK (s.regs.rsp.toBitVec + 32#64) 8 := hsr.sub 32 8 (by lia)
  have r40 : RdOK (s.regs.rsp.toBitVec + 40#64) 8 := hsr.sub 40 8 (by lia)
  simp only [loopMem, frameMem]
  xrunH hk
  xend
  refine ConLecheX86.F2.Prove.F11.ibC.out_ret T Option.none g.σ g.x g.φ g.rt ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
    ⟨hmod, ⟨rfl, rfl⟩, hrep', hgeo, hka', hext, hφ', hext_pk, by lia, hroom'⟩ ?_
  · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
    rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · have hlo40 : a.lo.toNat + 40 ≤ (s.regs.rsp.toBitVec + 40#64).toNat := by
      rw [← hsp, ← hs0]; simp only [pbSig] at hneed; lia
    have hn : (pbs T a ++ g.acc).length = a.a.g.nP + g.s := by
      rw [List.length_append, pbs_length T a hpn, hlen]
    have hns : 4 * (a.a.g.nP + g.s) ≤ round8 (4 * nN T a) := by unfold round8; simp only [nN]; lia
    have h2 : SepProp.Satisfies ((X86WP.Heap.pointsToWords32 a.rt (u32s (pbs T a ++ g.acc)) ∗
        memRegion (a.rt + BitVec.ofNat 64 (4 * (a.a.g.nP + g.s))) (round8 (4 * nN T a) - 4 * (a.a.g.nP + g.s)) ∗
        memRegion (top1 T a) (g.rt.toNat - (top1 T a).toNat)) ∗ ?F) m := by xsep hm
    have h3 := Satisfies.mono (sepConj_mono_left (ans_region T a _ g.rt _ hn hns htop1 htop')) h2
    simp only [pbSig, pbOut]
    rw [hsp, frame5s hlo40]
    xsep h3

end ConLecheX86.F2.Prove.F11.G4.P6.PB
