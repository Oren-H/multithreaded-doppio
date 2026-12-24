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

/-! ## The reader's cells in the region -/

/-- The reader's cells `wiZ wi` with LREC `lr`, the fuel word `f`, LISTBUF's words `W'` and top `n`. -/
def thmImg_th (wi : LImg) (lr : List (BitVec 64)) (f : BitVec 64) (W' : List (BitVec 64)) (n : Nat) : LImg :=
  { wiZ wi with lr := lr, c := { (wiZ wi).c with fuel := f, LA := { (wiZ wi).c.LA with W := W', n := n } } }

omit [XHost] in
theorem xcap_thm_th (wi : LImg) (lr : List (BitVec 64)) (f : BitVec 64) (W' : List (BitVec 64)) (n : Nat) :
    (thmImg_th wi lr f W' n).xcap = (wiZ wi).xcap := rfl

omit [XHost] in
/-- LISTBUF's words with `as` then `ps` put at 0 keep their number. -/
theorem thmW_len_th (wi : LImg) (as ps : List Nat) (ha : as.length ≤ wi.c.LA.W.length)
    (hp : ps.length ≤ wi.c.LA.W.length) :
    (NatList.put (NatList.put (wiZ wi).c.LA.W 0 as) 0 ps).length = (wiZ wi).c.LA.W.length := by
  have h1 : (NatList.put (wiZ wi).c.LA.W 0 as).length = (wiZ wi).c.LA.W.length :=
    put_length_r3 _ _ _ (by rw [Nat.zero_add]; exact ha)
  rw [put_length_r3 _ _ _ (by rw [h1, Nat.zero_add]; exact hp), h1]

/-! ## The region's goal and the rests of the block -/

/-! ## The statements of the parts -/

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
