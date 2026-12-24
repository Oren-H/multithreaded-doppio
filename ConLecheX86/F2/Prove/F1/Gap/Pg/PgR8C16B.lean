import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR8C16B
import ConLecheX86.F2.Prove.F1.Gap.PgCuts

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

namespace ConLecheX86.F2.Prove.F1.Gap.PgL
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl ConLecheX86.Hand.Prove.F1.PgTmplCode
open_if_ns ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open ConLecheX86.Model.Renum (RenMap renLine)
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC lineFcB lineFcB_ro)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

/-- r12d's bit 8 set: the line is the stream's first. -/
theorem first_of_r12_r8 {V : Tables2} {cap : Nat} {pre : Array DeclH} {x : RArgs V cap pre} {r : BitVec 64} {c : Nat}
    (hc : c < 4) (h : r = BitVec.ofNat 64 (c + 256 * x.fl)) (hne : (BitVec.setWidth 32 r &&& 256#32 == 0#32) = false) :
    x.first = true := by
  subst h
  unfold RArgs.fl at hne
  have hc' : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  revert hne
  rcases hc' with rfl | rfl | rfl | rfl <;> cases x.first <;> decide

/-- r12d's bit 8 clear: the line is not the stream's first. -/
theorem nfirst_of_r12_r8 {V : Tables2} {cap : Nat} {pre : Array DeclH} {x : RArgs V cap pre} {r : BitVec 64} {c : Nat}
    (hc : c < 4) (h : r = BitVec.ofNat 64 (c + 256 * x.fl)) (he : BitVec.setWidth 32 r &&& 256#32 = 0#32) :
    x.first = false := by
  subst h
  unfold RArgs.fl at he
  have hc' : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  revert he
  rcases hc' with rfl | rfl | rfl | rfl <;> cases x.first <;> decide

/-- The parse state's cells with the reader's image `wi`, written out. -/
theorem pcells_qw_r8 (x : RArgs V cap pre) (B S : BitVec 64) (wi : GImg) :
    PCells V (W cap pre) B S (qw V cap pre x wi) =
      ((StoreCells2 B S x.q.img ∗ (V.cells S x.q.vi ∗ IdCells S wi.ids)) ∗
        (ConLecheX86.Prove.F1.Decl.DeclCells S wi.d ∗ LCellsC cap S wi)) := rfl

omit [XHost] in
/-- r12d's low two bits against ecx: the index key's code is the class. -/
theorem idx_cls_r8 {f c d : Nat} (hc : c < 4) (hd : d < 4) (hf : f < 4)
    (h : BitVec.setWidth 32 (BitVec.ofNat 64 (c + 256 * f)) &&& 3#32 = BitVec.setWidth 32 (BitVec.ofNat 64 d)) :
    c = d := by
  have hc' : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  have hd' : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  revert h
  rcases hc' with rfl | rfl | rfl | rfl <;> rcases hd' with rfl | rfl | rfl | rfl <;>
    rcases (by omega : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3) with rfl | rfl | rfl | rfl <;> decide

end ConLecheX86.F2.Prove.F1.Gap.PgL
