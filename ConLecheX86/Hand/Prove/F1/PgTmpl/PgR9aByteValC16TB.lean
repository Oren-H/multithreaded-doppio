import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR9C16B
import ConLecheX86.F2.Prove.F1.PaByteValCode
import X86WP.Mech.Conseq

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines hiding streamM linesM lineStep headStep linesM_nil linesM_cons streamM_nil streamM_cons
open ConLecheX86.F2.Prove.F1.Lines
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.F2.Prove.F1.PgView
open ConLeche
open ConLeche.Frontend hiding Field Field.of Field.check appFields axiomFields binderFields closeLine constFields cvFields decodeApp decodeAxiom decodeConst decodeDef decodeForall decodeIndCtor decodeIndRec decodeIndType decodeInductive decodeLam decodeLet decodeLine decodeLineMember decodeLineMembers decodeList decodeNumName decodeObject decodeOpaque decodeProj decodeQuot decodeRule decodeStrName decodeThm defFields indCtorFields indFields indRecFields indTypeFields letFields lineRecord_eq_some_iff numNameFields opaqueFields projFields quotFields ruleFields strNameFields thmFields
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs parseText)
open ConLecheX86.Prove.F1 (line bytesU)
open ConLecheX86.Prove.F1.PgLine hiding W

namespace ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC lineFcB lineFcB_ro)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)

variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

omit [XHost] in
theorem pl_c24_bv {pl : LinePayload} (h : plCode pl = 24) : ∃ b, pl = .expr (.byteArrayVal b) := by
  cases pl <;> (try rename_i r; cases r) <;> simp_all [plCode]

/-- What the caller lends to `pa_byteval`: the bytes, read-write in STRBUF. -/
def bvO_bv : ExprRec → MachineData → SepProp
  | .byteArrayVal b, t => t.regs.rsi.toBitVec ↦ₛ (b.data.toList.map UInt8.toBitVec)
  | _, _ => emp

/-- What `pa_byteval` sees of them. -/
def bvL_bv : ExprRec → MachineData → SepProp
  | .byteArrayVal b, t => t.regs.rsi.toBitVec ↦ᵣ (b.data.toList.map UInt8.toBitVec)
  | _, _ => emp

/-- What the caller passes besides: the literal word. -/
def bvE_bv (lr : BitVec 64) : ExprRec → MachineData → SepProp
  | .byteArrayVal _, t => LitCell t.regs.r14.toBitVec lr
  | _, _ => emp

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
