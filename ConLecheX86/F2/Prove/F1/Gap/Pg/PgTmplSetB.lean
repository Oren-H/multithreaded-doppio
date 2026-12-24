import ConLecheX86.Hand.Prove.F1.PgTmplEnd2B
import ConLecheX86.F2.Prove.F1.Gap.PgCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.PgView
open ConLeche
open ConLeche.Frontend hiding Field Field.of Field.check appFields axiomFields binderFields closeLine constFields cvFields decodeApp decodeAxiom decodeConst decodeDef decodeForall decodeIndCtor decodeIndRec decodeIndType decodeInductive decodeLam decodeLet decodeLine decodeLineMember decodeLineMembers decodeList decodeNumName decodeObject decodeOpaque decodeProj decodeQuot decodeRule decodeStrName decodeThm defFields indCtorFields indFields indRecFields indTypeFields letFields lineRecord_eq_some_iff numNameFields opaqueFields projFields quotFields ruleFields strNameFields thmFields
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs parseText parseNumber)
open ConLecheX86.Prove.F1 (line bytesU)
open ConLecheX86.Prove.F1.PgLine hiding W

namespace ConLecheX86.F2.Prove.F1.Gap.PgL
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl ConLecheX86.Hand.Prove.F1.PgTmplCode
open_if_ns ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open ConLecheX86.Model.Renum (RenMap renLine)
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC lineFcB lineFcB_ro)
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (Win win_cmp win_sub win_app)
variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

/-- `wiThm` of the reader's cells, the maps' image as it is. -/
abbrev wiThm (wi : GImg) (N T V : Nat) (as ps : List Nat) (f : BitVec 64) : GImg := ⟨ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiThm wi.toLImg N T V as ps f, wi.ids⟩

/-- `wiSet` of the reader's cells, the maps' image as it is. -/
abbrev wiSet (wi : GImg) (lr' : List (BitVec 64)) (f : BitVec 64) (W' : List (BitVec 64)) (n : Nat) : GImg := ⟨ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiSet wi.toLImg lr' f W' n, wi.ids⟩

/-- `wiConst` of the reader's cells, the maps' image as it is. -/
abbrev wiConst (wi : GImg) (N I : Nat) (us : List Nat) (f : BitVec 64) : GImg := ⟨ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiConst wi.toLImg N I us f, wi.ids⟩

/-- The image facts stand for the cells with a new LREC of 12 words, fuel word, LISTBUF words of the same count
and a top within them. -/
theorem pok_set_te {x : RArgs V cap pre} {p : PState} {wi : GImg} {lr' : List (BitVec 64)} {f : BitVec 64}
    {W' : List (BitVec 64)} {n : Nat} (h : POK V (W cap pre) p (qw V cap pre x wi)) (hl : lr'.length = 12)
    (hW : W'.length = wi.c.LA.W.length) (hn : n ≤ W'.length) :
    POK V (W cap pre) p (qw V cap pre x (wiSet wi lr' f W' n)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have ha : (wiSet wi lr' f W' n).c.OK := by
    obtain ⟨⟨_, a2⟩, a3⟩ := h4.areas
    refine ⟨⟨hn, ?_⟩, a3⟩
    show wi.c.LA.b.toNat + 8 * W'.length < 2 ^ 64
    rw [hW]; exact a2
  have hw32 : (wiSet wi lr' f W' n).c.LA.W.length < 2 ^ 32 := by
    show W'.length < 2 ^ 32
    rw [hW]; exact h4.lw32
  exact ⟨h1, h2, h3, { h4 with lr := hl, areas := ha, lw32 := hw32 }⟩

/-- The access facts stand for the same cells. -/
theorem pacc_set_te {x : RArgs V cap pre} {B S : BitVec 64} {wi : GImg} {lr' : List (BitVec 64)}
    {f : BitVec 64} {W' : List (BitVec 64)} {n : Nat} (h : PAcc V (W cap pre) B S (qw V cap pre x wi))
    (hW : W'.length = wi.c.LA.W.length) : PAcc V (W cap pre) B S (qw V cap pre x (wiSet wi lr' f W' n)) := by
  obtain ⟨h1, h2, h3, ⟨h4, a1, ⟨o1, o2, ⟨la1, la2⟩, o4⟩, a3⟩, hn⟩ := h
  refine ⟨h1, h2, h3, ⟨h4, a1, ⟨o1, o2, ⟨?_, la2⟩, o4⟩, a3⟩, hn⟩
  show WrOK wi.c.LA.b (8 * W'.length)
  rw [hW]; exact la1

end ConLecheX86.F2.Prove.F1.Gap.PgL
