import ConLecheX86.F2.Prove.F11.DreadCallees
import ConLecheX86.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.Prove.F11.DreadFrame
import ConLecheX86.F2.Prove.F11.ClassOfMotiveVar
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.WalkArena
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F11.Code.IbClassReadMinor
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Store (StoreImg2 StoreImgOK2 ArenaOK2 pack HotCells StoreCells2 FieldsOK2 HotCellsLam2 HotCellsPi2)
open ConLecheX86.Prove.F11.G4T.MinorSlot (u32s ihWords SlotFits)

namespace ConLecheX86.F2.Prove.F11.Dread.MinorP
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dread

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Dread

/-! ## Small lemmas (the arena, the cells) -/

def KRest (V : ConLecheX86.F2.Prove.F7.KView) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    ConLecheX86.Prove.Store.HotCellsApp2 S x.img.tapp ∗
    HotCellsLam2 S x.img.tlam ∗
    HotCellsPi2 S x.img.tpi ∗
    V.T.cells S x.tv ∗ V.envCells S B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    V.keptCells S B x.kept

theorem KCells_eq (V : ConLecheX86.F2.Prove.F7.KView) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V) :
    ConLecheX86.F2.Prove.F7.KCells V S B x = (B ↦₃₂* x.img.us) ∗ KRest V S B x := by
  simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2, KRest, sepConj_assoc]

theorem live_facts {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hl : LiveE st h) :
    h ≠ 0 ∧ h + 3 ≤ img.us.length ∧ img.us.length ≤ 2 ^ 32 ∧ h < img.us.length ∧ h < 2 ^ 32 := by
  obtain ⟨e, hv⟩ := Option.isSome_iff_exists.1 hl
  obtain ⟨-, -, h2, hu, h32⟩ := ConLecheX86.Prove.Store.live_facts2 hok hv
  have h3 : 3 ≤ (Node.e e).units := by
    unfold Node.units; split
    · omega
    · have := words_e_ge e; omega
  have := hok.wf2.cap_le
  have := hok.arena.len
  refine ⟨by omega, by omega, by omega, by omega, h32⟩

/-- The tag byte of a live expression node, as `movzbl` and `cmpl` see it. -/
theorem tag_val {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) :
    BitVec.setWidth 32 (BitVec.setWidth 8 (img.us.getD h 0#32)) =
      BitVec.ofNat 32 (ConLecheX86.Prove.Store.tagOf (.e e)) := by
  have hlt : ConLecheX86.Prove.Store.tagOf (.e e) < 256 := by cases e <;> simp [ConLecheX86.Prove.Store.tagOf]
  exact ConLecheX86.Prove.Store.tagXu (ConLecheX86.Prove.Store.live_facts2 hok hv).1 hlt

/-- A 32-bit cell is an owned region of 4 bytes. -/
theorem pts32_region (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := pointsToBytes_memRegion a [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8,
    v.extractLsb' 24 8]
  rw [← pointsTo32_eq] at h
  exact h

/-- A list of 32-bit cells is an owned region. -/
theorem words32_region (a : BitVec 64) (vs : List (BitVec 32)) (h : 4 * vs.length ≤ 2 ^ 64) :
    (a ↦₃₂* vs) ⊢ memRegion a (4 * vs.length) := by
  induction vs generalizing a with
  | nil => simp only [pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact entails_refl _
  | cons v vs ih =>
    rw [pointsToWords32_cons, List.length_cons, show 4 * (vs.length + 1) = 4 + 4 * vs.length by omega,
      memRegion_split a 4 (4 * vs.length) (by simp at h; omega)]
    exact sepConj_mono (pts32_region a v) (by
      have := ih (a + 4#64) (by simp at h; omega)
      rwa [show (a + 4#64) = a + BitVec.ofNat 64 4 from rfl] at this)

/-- Opening a pure fact of the memory assertion. -/
theorem wpS_pure [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {φ : Prop} {P : SepProp} (h : φ → wpS p Q E s (SepProp.Satisfies P)) :
    wpS p Q E s (SepProp.Satisfies (⌜φ⌝ ∗ P)) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := hm
  rw [pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

theorem wpS_ent [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) :
    wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

/-! ## The ghosts and the cut table -/

variable (T : TierI)

/-- The state after `ib_open_pis` answered `some (fvs, concl)`: the model state, its image, the fuel, the room's
top. -/
structure G1 where
  σ1 : RState
  x1 : KImg T.V
  φ1 : Nat
  rt1 : BitVec 64
  fvs : List Handle
  concl : Handle

inductive Cut
  | entry
  | cnt (h k : Nat)
  | hd1 (g : G1 T) (h : Nat)
  | hd2 (g : G1 T) (c h : Nat)
  | ih (g : G1 T) (c cn k : Nat)
  | pr (g : G1 T) (c cn k h : Nat)
  | h3 (g : G1 T) (c cn k h : Nat)
  | h4 (g : G1 T) (c cn k h : Nat)
  | none (σ' : RState) (x' : KImg T.V) (φ' : Nat) (top : BitVec 64)
  | ret (v : Option ClassSlot) (σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64)

/-- The rank of a cut (`H = 2^32` bounds every handle and count). -/
def Rk : Cut T → Nat
  | .entry => 4 * 2 ^ 32 * 2 ^ 32 + 3 * 2 ^ 32
  | .cnt h _ => 4 * 2 ^ 32 * 2 ^ 32 + 2 * 2 ^ 32 + h
  | .hd1 _ h => 4 * 2 ^ 32 * 2 ^ 32 + 2 ^ 32 + h
  | .hd2 _ _ h => 4 * 2 ^ 32 * 2 ^ 32 + h
  | .ih _ _ _ k => 4 * 2 ^ 32 * k + 2
  | .pr _ _ _ k h => 4 * 2 ^ 32 * (k - 1) + 3 * 2 ^ 32 + h + 2
  | .h3 _ _ _ k h => 4 * 2 ^ 32 * (k - 1) + 2 * 2 ^ 32 + h + 2
  | .h4 _ _ _ k h => 4 * 2 ^ 32 * (k - 1) + 2 ^ 32 + h + 2
  | .none .. => 1
  | .ret .. => 0

/-- The frame at the body's `rsp` `b`: the return address, the pushed registers, the arguments, the saved top. -/
def Frm (ra : Int64) (t : MachineData) (rt b : BitVec 64) : SepProp :=
  ((b + 88#64) ↦₆₄ ra.toBitVec) ∗ ((b + 80#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((b + 72#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 64#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((b + 56#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((b + 40#64) ↦₆₄ t.regs.r9.toBitVec) ∗
    ((b + 32#64) ↦₆₄ t.regs.rcx.toBitVec) ∗ ((b + 24#64) ↦₆₄ t.regs.rdx.toBitVec) ∗
    ((b + 16#64) ↦₆₄ t.regs.rsi.toBitVec) ∗ ((b + 8#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ (b ↦₆₄ rt)

variable [XHost]

/-- What every cut after the prologue knows of the registers and the call. -/
def Body (nd : Nat) (a : IArgs T MinorArgs) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 88#64 ∧ s.df = false ∧ Kept t s ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    (minorC T nd).args a t.noMem ∧ (minorC T nd).acc a t.noMem

/-- What holds after `ib_open_pis` answered `some (g.fvs, g.concl)`. The model's answer is the tail's where every field
that is read has a number below `2 ^ 29`; from there on the text gives up. -/
def Post (a : IArgs T MinorArgs) (g : G1 T) : Prop :=
  ((∀ sl, minorTailP g.σ1.store a.a.nP (posOf a.a.ms) a.a.d g.fvs g.concl = some sl →
      ∀ f ∈ g.fvs, IhLow g.σ1.store a.a.nP (posOf a.a.ms) f) →
    @classReadMinorF2 RState T.I a.a.nP (posOf a.a.ms) a.a.d a.a.dom a.σ =
      .ok (minorTailP g.σ1.store a.a.nP (posOf a.a.ms) a.a.d g.fvs g.concl, g.σ1)) ∧
    KRep T.V a.fe g.x1 g.σ1 ∧ IGeom T a.x g.x1 ∧ KAcc T.V a.S a.B g.x1 ∧ a.σ.store.Ext g.σ1.store ∧
    g.φ1 ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ1.store a.x.img g.x1.img ∧ g.rt1.toNat = a.rt.toNat + round8 (4 * g.fvs.length) ∧ IbRoomOK a.rb g.rt1 a.rl ∧
    LiveE g.σ1.store g.concl ∧ (∀ f ∈ g.fvs, FVarNode g.σ1.store f ∧ f < 2 ^ 32) ∧ g.fvs.length < 2 ^ 32

/-- The ih pairs written after `k` binders are left. -/
def doneL (a : IArgs T MinorArgs) (g : G1 T) (k : Nat) : List (Nat × Nat) :=
  (g.fvs.take (g.fvs.length - k)).filterMap (ihP g.σ1.store a.a.nP (posOf a.a.ms) a.a.d)

/-- The binder of the ih loop when `k` are left, its type's telescope body. -/
def xOf (g : G1 T) (k : Nat) : Handle := g.fvs.getD (g.fvs.length - k) 0
def rOf (g : G1 T) (k : Nat) : Handle := piResP g.σ1.store (fvarTyP g.σ1.store (xOf T g k))

def LowDone (a : IArgs T MinorArgs) (g : G1 T) (k : Nat) : Prop :=
  ∀ f ∈ g.fvs.take (g.fvs.length - k), IhLow g.σ1.store a.a.nP (posOf a.a.ms) f

/-- What the ih-loop cuts know (`k` binders left). -/
def IhRegs (nd : Nat) (a : IArgs T MinorArgs) (t s : MachineData) (g : G1 T) (c cn k : Nat) : Prop :=
  Body T nd a t s ∧ Post T a g ∧
    minorTailP g.σ1.store a.a.nP (posOf a.a.ms) a.a.d g.fvs g.concl =
      some (.minor c cn (g.fvs.filterMap (ihP g.σ1.store a.a.nP (posOf a.a.ms) a.a.d))) ∧
    c < 2 ^ 32 ∧ cn < 2 ^ 32 ∧ k ≤ g.fvs.length ∧ 8 * g.fvs.length ≤ a.rl.toNat - g.rt1.toNat ∧
    s.regs.rbx.toBitVec.toNat = k ∧
    s.regs.rbp.toBitVec = a.rt + BitVec.ofNat 64 (4 * (g.fvs.length - k)) ∧
    s.regs.r12.toBitVec = g.rt1 ∧ s.regs.r8.toBitVec.toNat = (doneL T a g k).length ∧
    s.regs.r13.toBitVec.toNat = c ∧
    s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx ∧ LowDone T a g k

/-- The memory before `ib_open_pis` (the image of the entry). -/
def MemA (a : IArgs T MinorArgs) (R : SepProp) (ra : Int64) (t s : MachineData) : SepProp :=
  Frm ra t a.rt s.regs.rsp.toBitVec ∗ memRegion (s.regs.rsp.toBitVec + 48#64) 8 ∗
    (s.regs.r15.toBitVec ↦₃₂* a.x.img.us) ∗ KRest T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗
    IbRoom a.S a.rb a.rt a.rl ∗ (a.a.mp ↦₃₂ᵣ* a.a.ms) ∗ memRegion a.a.out 24 ∗
    memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

/-- The memory after `ib_open_pis` (`some`), before `ib_alloc`: the fvar list at the old top, its pad. -/
def MemB (a : IArgs T MinorArgs) (R : SepProp) (ra : Int64) (t s : MachineData) (g : G1 T) : SepProp :=
  Frm ra t a.rt s.regs.rsp.toBitVec ∗ memRegion (s.regs.rsp.toBitVec + 48#64) 8 ∗
    (s.regs.r15.toBitVec ↦₃₂* g.x1.img.us) ∗ KRest T.V a.S a.B g.x1 ∗ KnotWords a.S a.lim g.φ1 false ∗
    IbRoom a.S a.rb g.rt1 a.rl ∗ IbList a.rt (u32s g.fvs) ∗
    memRegion (a.rt + BitVec.ofNat 64 (4 * g.fvs.length)) (round8 (4 * g.fvs.length) - 4 * g.fvs.length) ∗
    (a.a.mp ↦₃₂ᵣ* a.a.ms) ∗ memRegion a.a.out 24 ∗
    memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

def MemC (a : IArgs T MinorArgs) (R : SepProp) (ra : Int64) (t s : MachineData) (g : G1 T) (cn k : Nat) :
    SepProp :=
  Frm ra t a.rt s.regs.rsp.toBitVec ∗ ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ BitVec.ofNat 64 cn) ∗
    (s.regs.r15.toBitVec ↦₃₂* g.x1.img.us) ∗ KRest T.V a.S a.B g.x1 ∗ KnotWords a.S a.lim g.φ1 false ∗
    IbRoom a.S a.rb (g.rt1 + BitVec.ofNat 64 (8 * g.fvs.length)) a.rl ∗
    (a.rt ↦₃₂* (u32s g.fvs).take (g.fvs.length - k)) ∗
    ((a.rt + BitVec.ofNat 64 (4 * (g.fvs.length - k))) ↦₃₂* (u32s g.fvs).drop (g.fvs.length - k)) ∗
    memRegion (a.rt + BitVec.ofNat 64 (4 * g.fvs.length)) (round8 (4 * g.fvs.length) - 4 * g.fvs.length) ∗
    (g.rt1 ↦₃₂* ihWords (doneL T a g k)) ∗
    memRegion (g.rt1 + BitVec.ofNat 64 (8 * (doneL T a g k).length))
      (8 * g.fvs.length - 8 * (doneL T a g k).length) ∗
    (a.a.mp ↦₃₂ᵣ* a.a.ms) ∗ memRegion a.a.out 24 ∗
    memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

/-- The memory at `none` (the room's top `top` above the saved one) and at `ret` (the answer `v`). -/
def MemN (a : IArgs T MinorArgs) (R : SepProp) (ra : Int64) (t s : MachineData) (x' : KImg T.V) (φ' : Nat)
    (top : BitVec 64) : SepProp :=
  Frm ra t a.rt s.regs.rsp.toBitVec ∗ memRegion (s.regs.rsp.toBitVec + 48#64) 8 ∗
    KCells T.V a.S a.B x' ∗ KnotWords a.S a.lim φ' false ∗ IbRoom a.S a.rb top a.rl ∗
    memRegion a.rt (top.toNat - a.rt.toNat) ∗ (a.a.mp ↦₃₂ᵣ* a.a.ms) ∗ memRegion a.a.out 24 ∗
    memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

def MemR (a : IArgs T MinorArgs) (R : SepProp) (ra : Int64) (t s : MachineData) (v : Option ClassSlot)
    (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64) : SepProp :=
  Frm ra t a.rt s.regs.rsp.toBitVec ∗ memRegion (s.regs.rsp.toBitVec + 48#64) 8 ∗
    KCells T.V a.S a.B x' ∗ KnotWords a.S a.lim φ' false ∗ IbRoom a.S a.rb rt' a.rl ∗
    (a.a.mp ↦₃₂ᵣ* a.a.ms) ∗ minorOut a.a.out v a.rt rt' ∗
    memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

/-- What the return facts of the model are (`none` and `ret`). -/
def Fin (a : IArgs T MinorArgs) (v : Option ClassSlot) (σ' : RState) (x' : KImg T.V) (φ' : Nat)
    (top : BitVec 64) : Prop :=
  @classReadMinorF2 RState T.I a.a.nP (posOf a.a.ms) a.a.d a.a.dom a.σ = .ok (v, σ') ∧
    KRep T.V a.fe x' σ' ∧ IGeom T a.x x' ∧ KAcc T.V a.S a.B x' ∧ a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img x'.img ∧
    a.rt.toNat ≤ top.toNat ∧ IbRoomOK a.rb top a.rl

def cuts (nd : Nat) (a : IArgs T MinorArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab
    | .entry => "ib_class_read_minor" | .cnt .. => "ib_class_read_minor__cnt"
    | .hd1 .. => "ib_class_read_minor__hd1" | .hd2 .. => "ib_class_read_minor__hd2"
    | .ih .. => "ib_class_read_minor__ih" | .pr .. => "ib_class_read_minor__pr"
    | .h3 .. => "ib_class_read_minor__h3" | .h4 .. => "ib_class_read_minor__h4"
    | .none .. => "ib_class_read_minor__none" | .ret .. => "ib_class_read_minor__ret"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rdx = t.regs.rdx ∧ s.regs.rcx = t.regs.rcx ∧ s.regs.r8 = t.regs.r8 ∧ s.regs.r9 = t.regs.r9 ∧
        (minorC T nd).args a t.noMem ∧ (minorC T nd).acc a t.noMem
    | .cnt h k => fun s => Body T nd a t s ∧ s.regs.rax.toBitVec.toNat = h ∧ s.regs.rbx.toBitVec.toNat = k ∧
        s.regs.r8 = t.regs.r8 ∧ LiveE a.σ.store h ∧ k + h ≤ a.a.dom ∧
        (piTysP a.σ.store a.a.dom).length = k + (piTysP a.σ.store h).length
    | .hd1 g h => fun s => Body T nd a t s ∧ Post T a g ∧ s.regs.rcx.toBitVec.toNat = h ∧
        s.regs.r12.toBitVec.toNat = g.concl ∧ s.regs.rbp.toBitVec = a.rt ∧
        s.regs.rbx.toBitVec.toNat = g.fvs.length ∧ LiveE g.σ1.store h ∧ h ≤ g.concl ∧
        appFnP g.σ1.store h = appFnP g.σ1.store g.concl
    | .hd2 g c h => fun s => Body T nd a t s ∧ Post T a g ∧ s.regs.rcx.toBitVec.toNat = h ∧
        s.regs.r13.toBitVec.toNat = c ∧ c < 2 ^ 32 ∧ s.regs.rbp.toBitVec = a.rt ∧
        s.regs.rbx.toBitVec.toNat = g.fvs.length ∧ LiveE g.σ1.store h ∧
        ∃ p last, fvarHeadP g.σ1.store g.concl = some p ∧
          Ind.classOfMotiveVar a.a.nP (posOf a.a.ms) p = some c ∧ lastArgP g.σ1.store g.concl = some last ∧
          h ≤ last ∧ appFnP g.σ1.store h = appFnP g.σ1.store last
    | .ih g c cn k => fun s => IhRegs T nd a t s g c cn k
    | .pr g c cn k h => fun s => IhRegs T nd a t s g c cn k ∧ 0 < k ∧ s.regs.rax.toBitVec.toNat = h ∧
        LiveE g.σ1.store h ∧ piResP g.σ1.store h = rOf T g k
    | .h3 g c cn k h => fun s => IhRegs T nd a t s g c cn k ∧ 0 < k ∧ s.regs.rax.toBitVec.toNat = h ∧
        s.regs.r9.toBitVec.toNat = rOf T g k ∧ LiveE g.σ1.store (rOf T g k) ∧
        LiveE g.σ1.store h ∧ appFnP g.σ1.store h = appFnP g.σ1.store (rOf T g k)
    | .h4 g c cn k h => fun s => IhRegs T nd a t s g c cn k ∧ 0 < k ∧ s.regs.rcx.toBitVec.toNat = h ∧
        s.regs.r9.toBitVec.toNat = rOf T g k ∧ LiveE g.σ1.store h ∧
        ∃ p2 tc la, fvarHeadP g.σ1.store (rOf T g k) = some p2 ∧
          Ind.classOfMotiveVar a.a.nP (posOf a.a.ms) p2 = some tc ∧ tc < 2 ^ 32 ∧
          s.regs.rax.toBitVec = BitVec.ofNat 64 tc ∧ lastArgP g.σ1.store (rOf T g k) = some la ∧
          appFnP g.σ1.store h = appFnP g.σ1.store la
    | .none σ' x' φ' top => fun s => Body T nd a t s ∧ Fin T a none σ' x' φ' top
    | .ret v σ' x' φ' rt' => fun s => Body T nd a t s ∧
        s.regs.rax.toBitVec.toNat = (if v.isSome then 1 else 0) ∧ Fin T a v σ' x' φ' rt'
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((minorC T nd).pre a t.noMem ∗ R))
    | .cnt .. => fun s => SepProp.Satisfies (MemA T a R ra t s)
    | .hd1 g _ => fun s => SepProp.Satisfies (MemB T a R ra t s g)
    | .hd2 g _ _ => fun s => SepProp.Satisfies (MemB T a R ra t s g)
    | .ih g _ cn k => fun s => SepProp.Satisfies (MemC T a R ra t s g cn k)
    | .pr g _ cn k _ => fun s => SepProp.Satisfies (MemC T a R ra t s g cn k)
    | .h3 g _ cn k _ => fun s => SepProp.Satisfies (MemC T a R ra t s g cn k)
    | .h4 g _ cn k _ => fun s => SepProp.Satisfies (MemC T a R ra t s g cn k)
    | .none _ x' φ' top => fun s => SepProp.Satisfies (MemN T a R ra t s x' φ' top)
    | .ret v _ x' φ' rt' => fun s => SepProp.Satisfies (MemR T a R ra t s v x' φ' rt')
  meas j := fun _ => Rk T j

end ConLecheX86.F2.Prove.F11.Dread.MinorP
