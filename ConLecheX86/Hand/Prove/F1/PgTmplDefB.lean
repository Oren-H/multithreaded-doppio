import ConLecheX86.Hand.Prove.F1.PgTmplDefDefsB
import ConLecheX86.Hand.Prove.F1.PgTmplDefP2rB
import ConLecheX86.Hand.Prove.F1.PgTmplDefP6B
import ConLecheX86.Hand.Prove.F1.PgTmplInStrB
import ConLecheX86.F2.Prove.F1.PgViewCB
import ConLecheX86.Hand.Prove.F1.PgTmplThmB
import ConLeche.Verify.Scan.Proof.JsonParseCorrect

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

omit [XHost] in
/-- An address `b + x + y + z` with `x + y + z = w`, folded. -/
theorem addr3_td (b : BitVec 64) {x y z w : Nat} (h : x + y + z = w) :
    b + BitVec.ofNat 64 x + BitVec.ofNat 64 y + BitVec.ofNat 64 z = b + BitVec.ofNat 64 w := by
  rw [addr_add_r3, addr_add_r3, ← Nat.add_assoc, h]

/-- The bytes `,"hints":` after `all`'s list, from the two compares of the block `hTDef`. -/
theorem win_hints_td {L : List (BitVec 8)} {na : Nat} (hl : 14 + na + 9 ≤ L.length)
    (h0 : wordOfBytes Width.W64 (List.take 8 (List.drop na (List.drop 14 L))) = 2482455837174932012#64)
    (h8 : wordOfBytes Width.W8 (List.take 1 (List.drop (na + 8) (List.drop 14 L))) = 58#8) :
    Win (bytesU L) (14 + na) [44, 34, 104, 105, 110, 116, 115, 34, 58] := by
  have w0 : Win (bytesU (L.drop 14)) na [44, 34, 104, 105, 110, 116, 115, 34] :=
    win_cmp (w := .W64) (o := na) (n := 8) (by simp only [List.length_drop]; omega) rfl rfl h0 (by decide)
  have w8 : Win (bytesU (L.drop 14)) (na + 8) [58] :=
    win_cmp (w := .W8) (o := na + 8) (n := 1) (by simp only [List.length_drop]; omega) rfl rfl h8 (by decide)
  exact win_drop_th (win_app_at_th w0 w8 (by simp only [List.length_cons, List.length_nil] <;> omega))

/-- The bytes of a hints string (`"opaque"`, `"abbrev"`) at `14 + na + 9`, from the compare of the block `hTDef`. -/
theorem win_hstr_td {L : List (BitVec 8)} {na : Nat} {v : BitVec 64} {c : List UInt8} (hl : 14 + na + 17 ≤ L.length)
    (hc : c.length = 8) (hv : wordOfBytes Width.W64 (c.map UInt8.toBitVec) = v)
    (h9 : wordOfBytes Width.W64 (List.take 8 (List.drop (na + 9) (List.drop 14 L))) = v) :
    Win (bytesU L) (14 + na + 9) c := by
  have w9 : Win (bytesU (L.drop 14)) (na + 9) c :=
    win_cmp (w := .W64) (o := na + 9) (n := 8) (by simp only [List.length_drop]; omega) rfl hc h9 hv
  have := win_drop_th w9
  rwa [← Nat.add_assoc] at this

/-- The bytes `{"regular":` at `14 + na + 9`, from the two compares of the block `hTDefHr`. -/
theorem win_hreg_td {L : List (BitVec 8)} {na : Nat} (hl : 14 + na + 20 ≤ L.length)
    (h9 : wordOfBytes Width.W64 (List.take 8 (List.drop (na + 9) (List.drop 14 L))) = 7020115006107820667#64)
    (h16 : wordOfBytes Width.W32 (List.take 4 (List.drop (na + 16) (List.drop 14 L))) = 975336033#32) :
    Win (bytesU L) (14 + na + 9) [123, 34, 114, 101, 103, 117, 108, 97, 114, 34, 58] := by
  have w9 : Win (bytesU (L.drop 14)) (na + 9) [123, 34, 114, 101, 103, 117, 108, 97] :=
    win_cmp (w := .W64) (o := na + 9) (n := 8) (by simp only [List.length_drop]; omega) rfl rfl h9 (by decide)
  have w16 : Win (bytesU (L.drop 14)) (na + 16) [97, 114, 34, 58] :=
    win_cmp (w := .W32) (o := na + 16) (n := 4) (by simp only [List.length_drop]; omega) rfl rfl h16 (by decide)
  have w17 : Win (bytesU (L.drop 14)) (na + 16 + 1) [114, 34, 58] := win_sub w16 1 _ rfl (by decide)
  have := win_drop_th (win_app_at_th w9 w17 (by simp only [List.length_cons, List.length_nil] <;> omega))
  rwa [← Nat.add_assoc] at this

omit [XHost] in
/-- No LF up to the end of a window after a run without LF, the end in any form. -/
theorem nolf_win_at_td {L : List (BitVec 8)} {o e : Nat} {c : List UInt8} (h : 0x0A#8 ∉ L.take o)
    (hw : Win (bytesU L) o c) (hc : (10 : UInt8) ∉ c) (he : e = o + c.length) : 0x0A#8 ∉ L.take e := by
  subst he; exact nolf_win_th h hw hc

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
