import ConLecheX86.Hand.Prove.F1.PgTmplDefsB
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR3C16TB
import ConLecheX86.Prove.F1.PgJson
import ConLecheX86.Prove.F1.PsLinesFast
import ConLecheX86.Hand.Prove.F1.PgTmplConstMidB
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

variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

omit [XHost] in
/-- No LF among the first `c` bytes of a line: 64 bytes past `c` are still in `L` (the reader's margin). -/
theorem room_tc {L : List (BitVec 8)} {c : Nat} (hL : LineAt L) (hno : 0x0A#8 ∉ L.take c) : c + 64 < L.length := by
  obtain ⟨⟨eL, heL, hlen⟩, -⟩ := hL
  have := cur_le_r3 heL hno
  omega

omit [XHost] in
/-- A window at 0 is the line's first bytes. -/
theorem take_of_win_tc {L : List (BitVec 8)} {P : List UInt8} (h : PsLines.Win (bytesU L) 0 P) :
    L.take P.length = P.map UInt8.toBitVec := by
  unfold PsLines.Win bytesU at h
  rw [List.drop_zero, ← List.map_take] at h
  have h2 := congrArg (List.map UInt8.toBitVec) h
  rw [List.map_map] at h2
  simpa [Function.comp_def] using h2

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
