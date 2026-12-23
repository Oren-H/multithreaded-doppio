import ConLecheX86.F2.Prove.F11.Tbl.BtMem
import ConLecheX86.F2.Prove.F11.Tbl.Code
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F11.InstPisWith
import ConLecheX86.F2.Prove.F11.StreamRecs
import ConLecheX86.F2.Prove.F11.Tbl.SpbCuts
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11.G2
open ConLecheX86.Prove.F11.Tbl.BlockTablesCode (code)
open ConLecheX86.Prove.F11.Leaf (u32s LiveNm)

namespace ConLecheX86.F2.Prove.F11.Tbl.BlockTables
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Tbl

open_if_ns ConLecheX86.F2.Prove.F11.Tbl

/-! ## Small facts -/

theorem take_sat {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} {Q : SepProp} {m : Mem 64}
    (hin : InRO R a rec) (hm : m ⊨ ROCells R ∗ Q) : m ⊨ (a ↦₆₄ᵣ* rec) ∗ (ROCells R ∗ Q) := by
  refine Satisfies.mono ?_ hm
  refine SepProp.entails_trans (sepConj_mono_left (ro_take hin)) ?_
  xent

theorem give_sat {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} {Q : SepProp} {m : Mem 64}
    (hin : InRO R a rec) (hm : m ⊨ (a ↦₆₄ᵣ* rec) ∗ (ROCells R ∗ Q)) : m ⊨ ROCells R ∗ Q := by
  refine Satisfies.mono ?_ hm
  refine SepProp.entails_trans ?_ (sepConj_mono_left (ro_give hin))
  xent

theorem ro_acc [XHost] {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (hacc : ROAcc R) (hin : InRO R a rec) :
    RdOK a (8 * rec.length) := by
  obtain ⟨c, hc, o, rfl, hl, -⟩ := hin
  induction R with
  | nil => cases hc
  | cons c' R ih =>
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hacc.1.sub _ _ (by omega)
    · exact ih hacc.2 hc

/-- Opening the existential and the pure fact at the head of a memory assertion. -/
theorem wpS_ex_pure [XHost] {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {φ : α → Prop} {P : α → SepProp}
    (h : ∀ x, φ x → wpS p Q E s (Satisfies (P x))) : wpS p Q E s (Satisfies (∃∗ x, ⌜φ x⌝ ∗ P x)) := by
  intro m hm
  obtain ⟨hh, ⟨x, hx⟩, hk⟩ := hm
  dsimp only at hx
  rw [pure_sepConj] at hx
  exact h x hx.1 m ⟨hh, hx.2, hk⟩

theorem sat_ex_pure {α : Type} {φ : α → Prop} {P : α → SepProp} {m : Mem 64} (x : α) (hφ : φ x)
    (h : m ⊨ P x) : m ⊨ ∃∗ y, ⌜φ y⌝ ∗ P y := by
  obtain ⟨hh, hp, hk⟩ := h
  refine ⟨hh, ⟨x, ?_⟩, hk⟩
  show (⌜φ x⌝ ∗ P x).holds hh
  rw [pure_sepConj]; exact ⟨hφ, hp⟩

/-- A callee's pure fact inside its records, at the `IAt` shape. -/
theorem wpS_pull4 [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {A B C X M D F : SepProp} {φ : Prop}
    (h : φ → wpS p Q E s (Satisfies (A ∗ B ∗ C ∗ (X ∗ M) ∗ D ∗ F))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ C ∗ (X ∗ (⌜φ⌝ ∗ M)) ∗ D ∗ F)) := by
  intro m hm
  have e : (A ∗ B ∗ C ∗ (X ∗ (⌜φ⌝ ∗ M)) ∗ D ∗ F) = ⌜φ⌝ ∗ (A ∗ B ∗ C ∗ (X ∗ M) ∗ D ∗ F) := by
    rw [sepConj_pure_left_comm X, sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm C, sepConj_pure_left_comm B,
      sepConj_pure_left_comm A]
  rw [e] at hm
  obtain ⟨hh, hp, hk⟩ := hm
  rw [pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

/-- Owned bytes at the head of an assertion, as words. -/
theorem sat_front_words {a : BitVec 64} {n : Nat} {F : SepProp} {m : Mem 64} (hn : 8 * n ≤ 2 ^ 64)
    (h : m ⊨ memRegion a (8 * n) ∗ F) : ∃ ws : List (BitVec 64), ws.length = n ∧ m ⊨ (a ↦₆₄* ws) ∗ F := by
  have h2 := Satisfies.mono (sepConj_mono_left (memRegion_words a n hn)) h
  rw [sepExists_sepConj_left] at h2
  obtain ⟨hh, ⟨ws, hw⟩, hk⟩ := h2
  dsimp only at hw
  rw [sepConj_assoc, pure_sepConj] at hw
  exact ⟨ws, hw.1, hh, hw.2, hk⟩

/-- Four owned bytes at the head of an assertion, as a 32-bit cell. -/
theorem sat_front_four {a : BitVec 64} {F : SepProp} {m : Mem 64} (h : m ⊨ memRegion a 4 ∗ F) :
    ∃ v : BitVec 32, m ⊨ (a ↦₃₂ v) ∗ F := by
  have h2 := Satisfies.mono (sepConj_mono_left (memRegion_four a)) h
  rw [sepExists_sepConj_left] at h2
  obtain ⟨hh, ⟨v, hw⟩, hk⟩ := h2
  dsimp only at hw
  exact ⟨v, hh, hw, hk⟩

theorem u32_toNat (w : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = (BitVec.setWidth 32 w).toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]

theorem LiveNm.ext {st st' : Store} (hx : st.Ext st') {h : Handle} (hl : LiveNm st h) : LiveNm st' h := by
  unfold LiveNm at *
  cases hd : st.decodeN h with
  | none => rw [hd] at hl; cases hl
  | some n => rw [ConLecheX86.Link.decodeN_ext hx hd]; rfl

theorem getD_of_lt {α : Type} [Inhabited α] {l : List α} {i : Nat} (hi : i < l.length) :
    l.getD i default = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

/-! ## The cuts -/

variable (T : TierI)

structure G where
  i : Nat
  es : List (Option ProjTableH)
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64
  hdr : List (BitVec 64)

/-- The ghost at `ib_block_tables__even`: member `i`'s MS and CS words and its table's address `ta` (the room's
top before the table's `ib_alloc`; `rt` is the top after it). -/
structure GE extends G T where
  e : List (BitVec 64)
  cw : List (BitVec 64)
  ta : BitVec 64

inductive Cut (T : TierI) | entry | loop (g : G T) | even (g : GE T)

/-- The constructor of a structure-like member (`structCtor?`'s answer). -/
abbrev cOf (p : BlockShape) (i : Nat) : CValH × Nat := (p.members.getD i default).ctors.getD 0 default

variable [XHost]

/-- The facts of both loop heads. -/
def Common (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat) (a : IArgs T ShA) (t s : MachineData) (g : G T) :
    Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧ s.regs.rbx.toBitVec = a.a.pa ∧
    s.regs.rbp.toBitVec = a.rt ∧ s.regs.r12.toBitVec.toNat = g.i ∧ g.es.length = g.i ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (blockTablesC T FA (64 + nd)).args a s0 ∧
      (blockTablesC T FA (64 + nd)).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    InRO a.a.R a.a.pa g.hdr ∧ ShapeHdr a.a.R a.a.b a.a.p g.hdr ∧
    Done T.I a.a.p a.σ (g.es.filterMap id) g.i g.σ ∧
    (∀ tb ∈ g.es.filterMap id, ∀ b ∈ tb.bodies.toList, LiveE g.σ.store b) ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧
    a.rt.toNat ≤ g.rt.toNat ∧ IbRoomOK a.rb g.rt a.rl ∧
    g.x.env = a.x.env

/-- The facts of the members' loop head. -/
def LoopRegs (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat) (a : IArgs T ShA) (t s : MachineData)
    (g : G T) : Prop :=
  Common T FA nd a t s g ∧ g.i ≤ a.a.p.members.length

/-- The facts at `ib_block_tables__even`: member `i` may have projections and is structure-like, its MS and CS
words, the registers the call reads (`r13` the MS entry, `rax` the table, `rcx` the CS entry, `rdx` `nF`). -/
def EvenRegs (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat) (a : IArgs T ShA) (t s : MachineData)
    (g : GE T) : Prop :=
  Common T FA nd a t s g.toG ∧ g.i < a.a.p.members.length ∧ a.a.p.projAllowed g.i = true ∧
    (a.a.p.members.getD g.i default).structCtor? = some (cOf a.a.p g.i) ∧
    InRO a.a.R (MsAddr g.hdr g.i) g.e ∧ g.e.length = 5 ∧
    (lo32 g.e 0).toNat = (a.a.p.members.getD g.i default).cvT.name ∧
    InRO a.a.R (CsAddr g.hdr g.e 0) g.cw ∧ g.cw.length = 3 ∧ (lo32 g.cw 0).toNat = (cOf a.a.p g.i).1.name ∧
    (hi32 g.cw 0).toNat = (cOf a.a.p g.i).1.type ∧ (lo32 g.cw 1).toNat = (cOf a.a.p g.i).2 ∧
    s.regs.r13.toBitVec = MsAddr g.hdr g.i ∧ s.regs.rax.toBitVec = g.ta ∧
    s.regs.rcx.toBitVec = CsAddr g.hdr g.e 0 ∧ s.regs.rdx.toBitVec.toNat = (cOf a.a.p g.i).2 ∧
    g.rt.toNat = g.ta.toNat + 8 * tabWords (cOf a.a.p g.i).2 ∧ a.rt.toNat ≤ g.ta.toNat ∧ g.ta.toNat % 8 = 0

/-- The entry's memory beside the chunks. -/
def ERest (a : IArgs T ShA) (R : SepProp) (ra : Int64) (s : MachineData) : SepProp :=
  (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗
    IbRoom a.S a.rb a.rt a.rl ∗ memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

def LCells (a : IArgs T ShA) (R : SepProp) (ra : Int64) (t s : MachineData) (g : G T) : SepProp :=
  ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion s.regs.rsp.toBitVec 8 ∗
    KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗ ROCells a.a.R ∗
    memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

def LFacts (a : IArgs T ShA) (g : G T) (ws : List (BitVec 64)) : Prop :=
  TQPart a.a.pa a.a.p g.es a.rt ws ∧ 8 * ws.length = g.rt.toNat - a.rt.toNat

structure EW where
  ws : List (BitVec 64)
  c : BitVec 32
  f : BitVec 32
  p : BitVec 64
  pad : List (BitVec 32)

def EFacts (a : IArgs T ShA) (g : GE T) (w : EW) : Prop :=
  TQPart a.a.pa a.a.p g.es a.rt w.ws ∧ 8 * w.ws.length = g.ta.toNat - a.rt.toNat ∧
    w.c.toNat = (cOf a.a.p g.i).1.name ∧ w.f.toNat = (cOf a.a.p g.i).2 ∧ w.p.toNat = a.a.p.nP ∧
    w.pad.length = (cOf a.a.p g.i).2 % 2

/-- The new table's cells at `.even`: its head, its bodies' slots (any bytes), its pad. -/
def TabCells (ta : BitVec 64) (nF : Nat) (w : EW) : SepProp :=
  (ta ↦₃₂ w.c) ∗ ((ta + 4#64) ↦₃₂ w.f) ∗ ((ta + 8#64) ↦₆₄ w.p) ∗ memRegion (ta + 16#64) (4 * nF) ∗
    X86WP.Heap.pointsToWords32 (ta + 16#64 + BitVec.ofNat 64 (4 * nF)) w.pad

def cuts2 (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat) (a : IArgs T ShA) (R : SepProp) (ra : Int64)
    (t : MachineData) : Cuts (Cut T) where
  lab | .entry => "ib_block_tables" | .loop _ => "ib_block_tables__mem" | .even _ => "ib_block_tables__even"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (blockTablesC T FA (64 + nd)).args a s ∧
        (blockTablesC T FA (64 + nd)).acc a s
    | .loop g => fun s => LoopRegs T FA nd a t s g
    | .even g => fun s => EvenRegs T FA nd a t s g
  mem
    | .entry => fun s => SepProp.Satisfies (ROCells a.a.R ∗ ERest T a R ra s)
    | .loop g => fun s => SepProp.Satisfies (∃∗ ws, ⌜LFacts T a g ws⌝ ∗
        ((s.regs.rbp.toBitVec ↦₆₄* ws) ∗ LCells T a R ra t s g))
    | .even g => fun s => SepProp.Satisfies (∃∗ w, ⌜EFacts T a g w⌝ ∗
        ((s.regs.rbp.toBitVec ↦₆₄* w.ws) ∗ TabCells g.ta (cOf a.a.p g.i).2 w ∗ LCells T a R ra t s g.toG))
  meas
    | .entry => fun _ => 2 ^ 70
    | .loop g => fun _ => 2 * (a.a.p.members.length - g.i) + 2
    | .even g => fun _ => 2 * (a.a.p.members.length - g.i) + 1

end ConLecheX86.F2.Prove.F11.Tbl.BlockTables
