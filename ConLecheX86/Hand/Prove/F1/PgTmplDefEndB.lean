import ConLecheX86.Hand.Prove.F1.PgTmplDefJB
import ConLecheX86.Hand.Prove.F1.PgTmplEnd2B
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

/-- LREC of a definition: kind 18, index 0, the name `N`, the level parameters at LISTBUF's base `lb` and their
count `n`, the type `T`, the value `Vv`, the hint's code and height, the safety string's pointer and size, 0. -/
def lrDef (N : Nat) (lb : BitVec 64) (n T Vv : Nat) (hr : HintsRec) (ptr : BitVec 64) (S : String) :
    List (BitVec 64) :=
  [18#64, 0#64, BitVec.ofNat 64 N, lb, BitVec.ofNat 64 n, BitVec.ofNat 64 T, BitVec.ofNat 64 Vv,
    BitVec.ofNat 64 (hCode hr), BitVec.ofNat 64 (hHeight hr), ptr, BitVec.ofNat 64 S.utf8ByteSize, 0#64]

def wiDef (wi : LImg) (N T Vv : Nat) (hr : HintsRec) (as ps : List Nat) (f ptr : BitVec 64) (S : String)
    (buf : List (BitVec 8)) : LImg :=
  { wi with
    lr := lrDef N wi.c.LA.b ps.length T Vv hr ptr S,
    sbuf := buf,
    c := { wi.c with
      fuel := f, LA := { wi.c.LA with W := NatList.put (NatList.put wi.c.LA.W 0 as) 0 ps, n := ps.length } } }

/-- The cells `wi` with LREC `lr'`, the fuel word `f`, LISTBUF's words `W'` and its top `n`, STRBUF's bytes
`buf`. -/
def wiSetS (wi : LImg) (lr' : List (BitVec 64)) (f : BitVec 64) (W' : List (BitVec 64)) (n : Nat)
    (buf : List (BitVec 8)) : LImg :=
  { wiSet wi lr' f W' n with sbuf := buf }

omit [XHost] in
theorem lrDef_len (N : Nat) (lb : BitVec 64) (n T Vv : Nat) (hr : HintsRec) (ptr : BitVec 64) (S : String) :
    (lrDef N lb n T Vv hr ptr S).length = 12 := rfl

omit [XHost] in
theorem hCode_lt_td (hr : HintsRec) : hCode hr < 2 ^ 64 := by
  cases hr <;> simp [hCode]

omit [XHost] in
/-- LREC and LISTBUF of `wiDef` stand for the definition `N` with the level parameters `ps`, the type `T`, the
value `Vv`, the hint `hr` and the safety `S` (its bytes at `ptr`). -/
theorem plat_def_td (base : BitVec 64) (L : List (BitVec 8)) (wi : LImg) (N T Vv : Nat) (hr : HintsRec)
    (as ps : List Nat) (f ptr : BitVec 64) (S : String) (buf : List (BitVec 8)) (hN : N < 2 ^ 64)
    (hT : T < 2 ^ 64) (hV : Vv < 2 ^ 64) (hh : hHeight hr < 2 ^ 64) (hS : S.utf8ByteSize < 2 ^ 64)
    (hps : ∀ v ∈ ps, v < 2 ^ 64) (hpl : ps.length < 2 ^ 64)
    (hstr : StrAt base L (wiDef wi N T Vv hr as ps f ptr S buf) ptr S) :
    PlAt base L (wiDef wi N T Vv hr as ps f ptr S buf) (wiDef wi N T Vv hr as ps f ptr S buf).lr
      (.decl (.defn ⟨N, ps, T⟩ Vv hr S)) := by
  simp only [PlAt, CVAt, NatsAt]
  refine ⟨rfl, ⟨ofNat_toNat_te hN, ⟨ofNat_toNat_te hpl, hps, 0, ?_, ?_, put0_take_te _ ps⟩, ofNat_toNat_te hT⟩,
    ofNat_toNat_te hV, ofNat_toNat_te (hCode_lt_td hr), ofNat_toNat_te hh, ofNat_toNat_te hS, hstr⟩
  · show wi.c.LA.b = wi.c.LA.b + BitVec.ofNat 64 (8 * 0)
    simp
  · show 0 + ps.length ≤ ps.length
    omega

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
