import ConLecheX86.Hand.Prove.F1.PgTmplIeDefsB
import ConLecheX86.F2.Prove.F1.PgViewCB

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.PgView
open ConLeche
open ConLeche.Frontend hiding Field Field.of Field.check appFields axiomFields binderFields closeLine constFields cvFields decodeApp decodeAxiom decodeConst decodeDef decodeForall decodeIndCtor decodeIndRec decodeIndType decodeInductive decodeLam decodeLet decodeLine decodeLineMember decodeLineMembers decodeList decodeNumName decodeObject decodeOpaque decodeProj decodeQuot decodeRule decodeStrName decodeThm defFields indCtorFields indFields indRecFields indTypeFields letFields lineRecord_eq_some_iff numNameFields opaqueFields projFields quotFields ruleFields strNameFields thmFields
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs parseText)
open ConLecheX86.Prove.F1 (line bytesU)

open ConLecheX86.Prove.F1.PgLine hiding W

namespace ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC lineFcB lineFcB_ro)
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (Win win_cmp win_app win_sub)

variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

/-! ## The parts -/

/-! ## Helpers of the parts -/

omit [XHost] in
theorem lr_wiZ_tie (wi : LImg) : (wiZ wi).lr = lr0 := rfl

set_option hygiene false in
/-- The memory `FMem` of a part (or of a cut it leaves for) with LREC's 12 words as cells at `rbp` (`s` the part's
start state, `h14`, `hbp` its `r14` and `rbp` facts). -/
macro "tmem_tie" : tactic => `(tactic| (
  simp only [FMem, pcells_r3, LCellsC_def, LCells_def, wiT_tie, xcap_lr_r3, lrT_tie, lr_wiZ_tie, lr0];
  rw [← h14];
  simp only [pointsToWords64_cons, pointsToWords64_nil];
  xnormt;
  rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp]))

/-- A WP goal on a memory that implies another, pointwise. -/
theorem wpS_ent2_tie {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B : SepProp} (hAB : ∀ m, Satisfies A m → Satisfies B m)
    (h : wpS p Q E s (Satisfies B)) : wpS p Q E s (Satisfies A) :=
  fun m hm => h m (hAB m hm)

/-! ## The region -/

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
