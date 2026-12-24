import ConLecheX86.Hand.Prove.F1.PgTmplThmDefsB
import ConLecheX86.Hand.Prove.F1.PgTmplInStrDefsB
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

/-! ## The hints member -/

/-- The JSON value of the hints `H` as the template reads it: `"opaque"`, `"abbrev"`, `{"regular":n}`. -/
def hintsJ_td : HintsRec → Json
  | .opaque => .str "opaque"
  | .abbrev => .str "abbrev"
  | .regular n => .obj [("regular", .num (n : Int))]

omit [XHost] in
/-- The hints read from the value `hintsJ_td H` are `H`. -/
theorem hints_hintsJ_td (H : HintsRec) : (hintsJ_td H).hints? = some H := by
  cases H <;> rfl

/-- The line's bytes `"opaque"` at `o`: con-leche's value reader reads the hints `opaque` up to `o + 8`, and
`skipWs` leaves the line from `o`. -/
def HJop_td : Prop :=
  ∀ {L : List (BitVec 8)} {o : Nat}, Win (bytesU L) o [34, 111, 112, 97, 113, 117, 101, 34] →
    o + 8 ≤ L.length → 0x0A#8 ∉ L.take (o + 8) →
    parseValue (line (L.drop o)) = some (hintsJ_td .opaque, line (L.drop (o + 8))) ∧
      skipWs (line (L.drop o)) = line (L.drop o)

/-- The line's bytes `"abbrev"` at `o`: con-leche's value reader reads the hints `abbrev` up to `o + 8`, and
`skipWs` leaves the line from `o`. -/
def HJab_td : Prop :=
  ∀ {L : List (BitVec 8)} {o : Nat}, Win (bytesU L) o [34, 97, 98, 98, 114, 101, 118, 34] →
    o + 8 ≤ L.length → 0x0A#8 ∉ L.take (o + 8) →
    parseValue (line (L.drop o)) = some (hintsJ_td .abbrev, line (L.drop (o + 8))) ∧
      skipWs (line (L.drop o)) = line (L.drop o)

/-- The line's bytes `{"regular":` at `o`, a number `n` from `o + 11` up to `c` and `}` at `c`: con-leche's value
reader reads the hints `regular n` up to `c + 1`, and `skipWs` leaves the line from `o`. -/
def HJreg_td : Prop :=
  ∀ {L : List (BitVec 8)} {o c n : Nat}, Win (bytesU L) o [123, 34, 114, 101, 103, 117, 108, 97, 114, 34, 58] →
    o + 11 < c → parseValue (line (L.drop (o + 11))) = some (.num (n : Int), line (L.drop c)) →
    skipWs (line (L.drop (o + 11))) = line (L.drop (o + 11)) → Win (bytesU L) c [125] →
    c + 1 ≤ L.length → 0x0A#8 ∉ L.take (c + 1) →
    parseValue (line (L.drop o)) = some (hintsJ_td (.regular n), line (L.drop (c + 1))) ∧
      skipWs (line (L.drop o)) = line (L.drop o)

/-! ## The reader's cells in the region -/

/-- LREC's 12 words: word 0 = `w0`, words 2 to 10 = `w2` to `w10`, words 1 and 11 zero. -/
def lrD_td (w0 w2 w3 w4 w5 w6 w7 w8 w9 w10 : BitVec 64) : List (BitVec 64) :=
  [w0, 0#64, w2, w3, w4, w5, w6, w7, w8, w9, w10, 0#64]

/-- The reader's cells `thmImg_th wi lr f W' n` with STRBUF's bytes `buf`. -/
def defImg_td (wi : LImg) (lr : List (BitVec 64)) (f : BitVec 64) (W' : List (BitVec 64)) (n : Nat)
    (buf : List (BitVec 8)) : LImg :=
  { thmImg_th wi lr f W' n with sbuf := buf }

/-! ## The region's goals and the rests of the blocks -/

/-- The rest of the block `hTDefHr` after the `ps_nat` of `R` (its result in `rax`). -/
def rest2r_td : Program := ⸨prog|
  movq %rax, 64(%rbp)
  movq $2, 56(%rbp)
  cmpb $125, (%rdx)
  jne pg_line__rezero_f
  addq $1, %rdx⸩

/-! ## The statements of the parts -/

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
