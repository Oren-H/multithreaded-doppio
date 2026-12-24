import ConLecheX86.Hand.Prove.F1.PgTmplDefDefsB
import ConLecheX86.Hand.Prove.F1.PgTmplDefEndB
import ConLecheX86.Hand.Prove.F1.PgTmplThmP5B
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

/-- The bytes `"opaque"`: the hints value `opaque`. -/
theorem hjop_td : HJop_td := fun hw hle hnl =>
  ⟨(hint_opaque_td hw hle hnl).2.1, (hint_opaque_td hw hle hnl).2.2.1⟩

/-- The bytes `"abbrev"`: the hints value `abbrev`. -/
theorem hjab_td : HJab_td := fun hw hle hnl =>
  ⟨(hint_abbrev_td hw hle hnl).2.1, (hint_abbrev_td hw hle hnl).2.2.1⟩

/-- The bytes `{"regular":n}`: the hints value `regular n`. -/
theorem hjreg_td : HJreg_td := fun hw hoc hR hRs hcw _ hnl => by
  have hc : _ := win_byte_th hcw 0 (b := 0x7D#8) rfl
  rw [Nat.add_zero] at hc
  exact ⟨(hint_regular_td hw hoc hR hRs hc hnl).2.1, (hint_regular_td hw hoc hR hRs hc hnl).2.2.1⟩

/-- The rest of the block `hTDefLp` after the `ps_nat` of the value. -/
def rest7_td6 : Program := ⸨prog|
  movq %rax, 48(%rbp)
  cmpw $32125, (%rdx)
  jne pg_line__rezero_f
  leaq 1(%rdx), %rbx
  movq $18, 0(%rbp)
  jmp pg_line__end⸩

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
