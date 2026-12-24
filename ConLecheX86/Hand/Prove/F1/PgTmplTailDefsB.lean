import ConLecheX86.Hand.Prove.F1.PgTmplDefsB
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR8C16B
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR3C16TB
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
open_if_ns ConLecheX86.F2.Prove.F1.PgLine

namespace ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC lineFcB lineFcB_ro)
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LImg LKeepC)

/-! ## The calls -/

/-- `pa_nstr`'s call and the jump to `pg_line__ret`. -/
def cNStr : Program := ⸨prog|
  callq pa_nstr
  jmp pg_line__ret⸩

/-- `pa_nnum`'s call and the jump to `pg_line__ret`. -/
def cNNum : Program := ⸨prog|
  callq pa_nnum
  jmp pg_line__ret⸩

/-- `pa_const`'s call and the jump to `pg_line__ret`. -/
def cConst : Program := ⸨prog|
  callq pa_const
  jmp pg_line__ret⸩

/-- `lf_of_cmp` on the whole line. -/
theorem lf_of_cmp0 {L : List (BitVec 8)} {o c1 : Nat} (ho : o = c1 + 1) (hn : c1 + 1 < L.length)
    (hc : wordOfBytes .W8 (List.take 1 (List.drop o L)) = 10#8) : L[c1 + 1] = 0x0A#8 := by
  subst ho
  have h1 := byte_eq_r3 (L := L) (o := c1 + 1) hn hc
  rw [List.getElem?_eq_getElem hn] at h1
  exact Option.some.inj h1

variable (V : Tables2) (cap : Nat) (pre : Array DeclH) [XHost]

/-! ## The precondition of the call -/

/-- A name for the state of a WP goal. -/
theorem wpS_at {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} (h : ∀ s', s' = s → wpS p Q E s' M) : wpS p Q E s M := h s rfl

/-! ## The line done -/

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
