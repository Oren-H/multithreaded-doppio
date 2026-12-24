import ConLecheX86.Hand.Prove.F1.PgTmplConstEndB
import ConLecheX86.F2.Prove.F1.PgViewCB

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

namespace ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC lineFcB lineFcB_ro)
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (Win win_cmp win_sub win_app)

variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

set_option hygiene false in
macro "rzf_mid_tc" : tactic => `(tactic| (
  xcut (.rzf (wiSet (wiZ wi) [0#64, 0#64, w2, wi.c.LA.b, BitVec.ofNat 64 us.length, 0#64, 0#64,
      0#64, 0#64, 0#64, 0#64, 0#64] f (NatList.put wi.c.LA.W 0 us) us.length) w16 w24 wi.c.fuel);
  exact ⟨⟨hsp, hal, h14, h15, (by first | rfl | exact hdf), hkept, hlineat, hrL, hstk, hdc⟩, hz2, hfirst, hbx,
    h12⟩;
  simp only [FMem32, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, wiSet, wiZ];
  rw [← h14];
  simp only [pointsToWords64_cons, pointsToWords64_nil];
  xnormt;
  rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp];
  simp only [LImg.xcap, hWl, BitVec.add_assoc, BitVec.reduceAdd, Nat.mul_zero, BitVec.add_zero, Nat.zero_add]
    at hm ⊢;
  xsep hm))

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
