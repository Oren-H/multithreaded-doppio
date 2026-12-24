import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR3C16TB
import ConLecheX86.F2.Prove.F1.Gap.PgCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open_if_ns ConLecheX86.Prove.F1.Lines
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.F2.Prove.F1.PgView
open ConLeche
open ConLeche.Frontend hiding Field Field.of Field.check appFields axiomFields binderFields closeLine constFields cvFields decodeApp decodeAxiom decodeConst decodeDef decodeForall decodeIndCtor decodeIndRec decodeIndType decodeInductive decodeLam decodeLet decodeLine decodeLineMember decodeLineMembers decodeList decodeNumName decodeObject decodeOpaque decodeProj decodeQuot decodeRule decodeStrName decodeThm defFields indCtorFields indFields indRecFields indTypeFields letFields lineRecord_eq_some_iff numNameFields opaqueFields projFields quotFields ruleFields strNameFields thmFields
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs parseText)
open ConLecheX86.Prove.F1 (line bytesU)
open ConLecheX86.Prove.F1.PgLine hiding W

namespace ConLecheX86.F2.Prove.F1.Gap.PgL
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl ConLecheX86.Hand.Prove.F1.PgTmplCode
open_if_ns ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open ConLecheX86.Model.Renum (RenMap renLine)
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC lineFcB lineFcB_ro)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

/-- `strImg_r3` of the reader's cells, the maps' image as it is. -/
abbrev strImg_r3 (wi : GImg) (lr : List (BitVec 64)) (b : List (BitVec 8)) : GImg := ⟨ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin.strImg_r3 wi.toLImg lr b, wi.ids⟩

/-- `pairImg_r3` of the reader's cells, the maps' image as it is. -/
abbrev pairImg_r3 (wi : GImg) (lr : List (BitVec 64)) (f : BitVec 64) (W' : List (BitVec 64)) : GImg := ⟨ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin.pairImg_r3 wi.toLImg lr f W', wi.ids⟩

theorem pcells_r3 (x : RArgs V cap pre) (B S : BitVec 64) (wi : GImg) :
    PCells V (W cap pre) B S (qw V cap pre x wi) = ((StoreCells2 B S x.q.img ∗ (V.cells S x.q.vi ∗ IdCells S wi.ids)) ∗
      (ConLecheX86.Prove.F1.Decl.DeclCells S wi.d ∗ LCellsC cap S wi)) := rfl

/-- At a give-up: the cut's memory is any heap and the caller's frame. -/
theorem fmem_give_r3 {dc : Nat} {x : RArgs V cap pre} {R : SepProp} {ra : Int64} {t : MachineData}
    {q : PImg V (W cap pre)} {a b c : BitVec 64} {m : Mem 64} (hm : m ⊨ FMem V cap pre dc x R ra t q a b c) :
    m ⊨ anyHeap ∗ R := by
  simp only [FMem] at hm
  have h0 := SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm
  exact any_absorb_r3 (any_absorb_r3 (any_absorb_r3 (any_absorb_r3 (any_absorb_r3 (any_absorb_r3
    (any_absorb_r3 (any_absorb_r3 (any_absorb_r3 (any_absorb_r3 (any_absorb_r3 h0))))))))))

/-- The give-up of `pg_line` at `cl_reject` from a cut's state `s`. -/
theorem give_r3' {room : Room} {dc : Nat} {x : RArgs V cap pre} {R : SepProp} {ra : Int64} {t s : MachineData}
    (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false) (hkept : Kept t s)
    (hm : s.dmem ⊨ anyHeap ∗ R) :
    (pgLineRT V cap pre room).Outcome (dc + 80) x R ra t ⟨s, Kraken.Labels.label! "cl_reject"⟩ :=
  Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.reject, h14, h15, hdf, hkept⟩, hm⟩

/-- A give-up of a callee called at `s` (r14, r15 there as at the entry `t`): `pg_line`'s end. -/
theorem cend_r3' {room : Room} {dc : Nat} {x : RArgs V cap pre} {R : SepProp} {ra : Int64} {t s st : MachineData}
    {a : Int64} (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hkept : Kept t s)
    (hends : GiveUpAt s a st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (pgLineRT V cap pre room).Outcome (dc + 80) x R ra t ⟨st, a⟩ :=
  Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept, hm⟩

/-- The measure falls when the cursor moves forward. -/
theorem pm_lt_r3 {x : RArgs V cap pre} {p1 p2 rk1 rk2 : Nat} (hp : p1 < p2) (hp2 : p2 ≤ x.L.length)
    (hrk : rk2 < x.L.length + 2 ^ 29) : pm V cap pre x p2 rk2 < pm V cap pre x p1 rk1 := by
  unfold pm
  have h1 : x.L.length + 1 - p1 ≥ (x.L.length + 1 - p2) + 1 := by omega
  have h2 : (x.L.length + 1 - p1) * K V cap pre x ≥ ((x.L.length + 1 - p2) + 1) * K V cap pre x :=
    Nat.mul_le_mul_right _ h1
  have h3 : K V cap pre x = x.L.length + 2 ^ 29 := rfl
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

/-- LREC's words replaced (12 of them): the image's facts kept. -/
theorem pok_lr_r3 {x : RArgs V cap pre} {p : PState} {wi : GImg} {lr' : List (BitVec 64)}
    (h : POK V (W cap pre) p (qw V cap pre x wi)) (hl : lr'.length = 12) :
    POK V (W cap pre) p (qw V cap pre x { wi with lr := lr' }) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2, h3, { h4 with lr := hl }⟩

theorem pacc_lr_r3 {x : RArgs V cap pre} {B S : BitVec 64} {wi : GImg} {lr' : List (BitVec 64)}
    (h : PAcc V (W cap pre) B S (qw V cap pre x wi)) : PAcc V (W cap pre) B S (qw V cap pre x { wi with lr := lr' }) := h

/-- LREC's words and STRBUF's bytes replaced (same lengths): the image's facts kept. -/
theorem pok_sb_r3 {x : RArgs V cap pre} {p : PState} {wi : GImg} {lr' : List (BitVec 64)}
    {buf' : List (BitVec 8)} (h : POK V (W cap pre) p (qw V cap pre x wi)) (hl : lr'.length = 12)
    (hb : buf'.length = cap) : POK V (W cap pre) p (qw V cap pre x (strImg_r3 wi lr' buf')) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2, h3, { h4 with lr := hl, sbuf := hb }⟩

theorem pacc_sb_r3 {x : RArgs V cap pre} {B S : BitVec 64} {wi : GImg} {lr' : List (BitVec 64)}
    {buf' : List (BitVec 8)} (h : PAcc V (W cap pre) B S (qw V cap pre x wi)) :
    PAcc V (W cap pre) B S (qw V cap pre x (strImg_r3 wi lr' buf')) := h

theorem pok_pair_r3 {x : RArgs V cap pre} {p : PState} {wi : GImg} {lr' : List (BitVec 64)} {f : BitVec 64}
    {W' : List (BitVec 64)} (h : POK V (W cap pre) p (qw V cap pre x wi)) (hl : lr'.length = 12)
    (hW : W'.length = wi.c.LA.W.length) : POK V (W cap pre) p (qw V cap pre x (pairImg_r3 wi lr' f W')) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have ha : (pairImg_r3 wi lr' f W').c.OK := by
    obtain ⟨⟨a1, a2⟩, a3⟩ := h4.areas
    refine ⟨⟨?_, ?_⟩, a3⟩
    · show wi.c.LA.n ≤ W'.length
      rw [hW]; exact a1
    · show wi.c.LA.b.toNat + 8 * W'.length < 2 ^ 64
      rw [hW]; exact a2
  have hw32 : (pairImg_r3 wi lr' f W').c.LA.W.length < 2 ^ 32 := by
    show W'.length < 2 ^ 32
    rw [hW]; exact h4.lw32
  exact ⟨h1, h2, h3, { h4 with lr := hl, areas := ha, lw32 := hw32 }⟩

theorem pacc_pair_r3 {x : RArgs V cap pre} {B S : BitVec 64} {wi : GImg} {lr' : List (BitVec 64)}
    {f : BitVec 64} {W' : List (BitVec 64)} (h : PAcc V (W cap pre) B S (qw V cap pre x wi))
    (hW : W'.length = wi.c.LA.W.length) : PAcc V (W cap pre) B S (qw V cap pre x (pairImg_r3 wi lr' f W')) := by
  obtain ⟨h1, h2, h3, ⟨h4, a1, ⟨o1, o2, ⟨la1, la2⟩, o4⟩, a3⟩, hn⟩ := h
  refine ⟨h1, h2, h3, ⟨h4, a1, ⟨o1, o2, ⟨?_, la2⟩, o4⟩, a3⟩, hn⟩
  show WrOK wi.c.LA.b (8 * W'.length)
  rw [hW]; exact la1

end ConLecheX86.F2.Prove.F1.Gap.PgL
