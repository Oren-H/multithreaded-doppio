import ConLecheX86.Hand.Prove.F1.PgTmplConstJB
import ConLecheX86.Hand.Prove.F1.PgTmplThmJB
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

def wiThm (wi : LImg) (N T V : Nat) (as ps : List Nat) (f : BitVec 64) : LImg :=
  { wi with
    lr := [19#64, 0#64, BitVec.ofNat 64 N, wi.c.LA.b, BitVec.ofNat 64 ps.length, BitVec.ofNat 64 T,
      BitVec.ofNat 64 V, 0#64, 0#64, 0#64, 0#64, 0#64],
    c := { wi.c with
      fuel := f, LA := { wi.c.LA with W := NatList.put (NatList.put wi.c.LA.W 0 as) 0 ps, n := ps.length } } }

/-- The cells `wi` with LREC `lr'`, the fuel word `f`, LISTBUF's words `W'` and its top `n`. -/
def wiSet (wi : LImg) (lr' : List (BitVec 64)) (f : BitVec 64) (W' : List (BitVec 64)) (n : Nat) : LImg :=
  { wi with lr := lr', c := { wi.c with fuel := f, LA := { wi.c.LA with W := W', n := n } } }

omit [XHost] in
theorem put_len_te (LW : List (BitVec 64)) (top : Nat) (xs : List Nat) (h : top + xs.length ≤ LW.length) :
    (NatList.put LW top xs).length = LW.length := by
  show (LW.take top ++ xs.map (BitVec.ofNat 64) ++ LW.drop (top + xs.length)).length = _
  simp only [List.length_append, List.length_take, List.length_map, List.length_drop]
  omega

omit [XHost] in
theorem put0_take_te (LW : List (BitVec 64)) (xs : List Nat) :
    ((NatList.put LW 0 xs).drop 0).take xs.length = xs.map (BitVec.ofNat 64) := by
  show ((LW.take 0 ++ xs.map (BitVec.ofNat 64) ++ LW.drop (0 + xs.length)).drop 0).take xs.length = _
  rw [List.take_zero, List.nil_append, List.drop_zero]
  exact List.take_left' (List.length_map _)

omit [XHost] in
theorem ofNat_toNat_te {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

omit [XHost] in
/-- LREC and LISTBUF of `wiThm` stand for the theorem `N` with the level parameters `ps`, the type `T`, the
value `Vv`. -/
theorem plat_thm_te (base : BitVec 64) (L : List (BitVec 8)) (wi : LImg) (N T Vv : Nat) (as ps : List Nat)
    (f : BitVec 64) (hN : N < 2 ^ 64) (hT : T < 2 ^ 64) (hV : Vv < 2 ^ 64) (hps : ∀ v ∈ ps, v < 2 ^ 64)
    (hpl : ps.length < 2 ^ 64) :
    PlAt base L (wiThm wi N T Vv as ps f) (wiThm wi N T Vv as ps f).lr (.decl (.thm ⟨N, ps, T⟩ Vv)) := by
  simp only [PlAt, CVAt, NatsAt]
  refine ⟨rfl, ⟨ofNat_toNat_te hN, ⟨ofNat_toNat_te hpl, hps, 0, ?_, ?_, put0_take_te _ ps⟩, ofNat_toNat_te hT⟩,
    ofNat_toNat_te hV⟩
  · show wi.c.LA.b = wi.c.LA.b + BitVec.ofNat 64 (8 * 0)
    simp
  · show 0 + ps.length ≤ ps.length
    omega

def wiConst (wi : LImg) (N I : Nat) (us : List Nat) (f : BitVec 64) : LImg :=
  { wi with
    lr := [9#64, BitVec.ofNat 64 I, BitVec.ofNat 64 N, wi.c.LA.b, BitVec.ofNat 64 us.length, 0#64, 0#64, 0#64, 0#64,
      0#64, 0#64, 0#64],
    c := { wi.c with fuel := f, LA := { wi.c.LA with W := NatList.put wi.c.LA.W 0 us, n := us.length } } }

omit [XHost] in
/-- LREC and LISTBUF of `wiConst` stand for the constant `N` with the levels `us`. -/
theorem plat_const_te (base : BitVec 64) (L : List (BitVec 8)) (wi : LImg) (N I : Nat) (us : List Nat)
    (f : BitVec 64) (hN : N < 2 ^ 64) (hus : ∀ v ∈ us, v < 2 ^ 64) (hul : us.length < 2 ^ 64) :
    PlAt base L (wiConst wi N I us f) (wiConst wi N I us f).lr (.expr (.const N us)) := by
  simp only [PlAt, NatsAt]
  refine ⟨rfl, ofNat_toNat_te hN, ofNat_toNat_te hul, hus, 0, ?_, ?_, put0_take_te _ us⟩
  · show wi.c.LA.b = wi.c.LA.b + BitVec.ofNat 64 (8 * 0)
    simp
  · show 0 + us.length ≤ us.length
    omega

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
