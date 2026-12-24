import ConLecheX86.Hand.Prove.F1.PgTmplInStrDefsB
import ConLecheX86.F2.Prove.F1.Gap.PgCuts
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgTmplDefsB
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgTmplTailDefsB
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgR3C16TB
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgR2C16TB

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

namespace ConLecheX86.F2.Prove.F1.Gap.PgL
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl ConLecheX86.Hand.Prove.F1.PgTmplCode
open_if_ns ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open ConLecheX86.Model.Renum (RenMap renLine)
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC lineFcB lineFcB_ro)
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (Win win_cmp win_sub win_app)
variable (V : Tables2) (cap : Nat) (pre : Array DeclH) [XHost]

/-- `lrw_tin` of the reader's cells, the maps' image as it is. -/
abbrev lrw_tin (w0 w1 w2 w3 w4 : BitVec 64) (wi : GImg) : GImg := ⟨ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.lrw_tin w0 w1 w2 w3 w4 wi.toLImg, wi.ids⟩

/-- `wiS_tin` of the reader's cells, the maps' image as it is. -/
abbrev wiS_tin (wi : GImg) (w0 w1 w2 w3 w4 : BitVec 64) (buf : List (BitVec 8)) : GImg := ⟨ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiS_tin wi.toLImg w0 w1 w2 w3 w4 buf, wi.ids⟩
variable {V cap pre}

/-- The image facts of `wiZ wi` carry to `wiS_tin` when STRBUF keeps its size. -/
theorem zimg_s_tin {x : RArgs V cap pre} {t : MachineData} {wi : GImg} {w0 w1 w2 w3 w4 : BitVec 64}
    {buf : List (BitVec 8)} (h : ZImg V cap pre x t (wiZ wi)) (hb : buf.length = cap) :
    ZImg V cap pre x t (wiS_tin wi w0 w1 w2 w3 w4 buf) := by
  obtain ⟨⟨h1, h2, h3, h4⟩, hacc, hk⟩ := h
  exact ⟨⟨h1, h2, h3, { h4 with lr := rfl, sbuf := hb }⟩, hacc, hk⟩

/-- The facts of the cut `tin` that hold all through its region (the frame, the image facts of `wiZ wi`, `first`
false, rbx at the line, r12 = 0, rbp = LREC). -/
def HC_tin (dc : Nat) (x : RArgs V cap pre) (t : MachineData) (wi : GImg) (s : MachineData) : Prop :=
  FRegs V cap pre dc x t s ∧ ZImg V cap pre x t (wiZ wi) ∧ x.fl = 0 ∧ s.regs.rbx.toBitVec = x.base ∧
    s.regs.r12.toBitVec = 0#64 ∧ s.regs.rbp.toBitVec = s.regs.r14.toBitVec + 1280#64

/-- The region's goal from a point of the block `hTIn`: the rest `p` of the block, from the state `s` with the
memory `M`, reaches the head's end `T` or a cut below the measure of `tin`. -/
def G_tin (k : Nat) (room : Room) (dc : Nat) (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData)
    (T : MachineState → Prop) (p : Program) (s : MachineData) (M : SepProp) : Prop :=
  wpS p (fun s' => Runs (Host.addrOf (k + hEntryG.length +
      ConLecheX86.Hand.Prove.F1.PgTmplCode.hZero.length + hTInG.length)) s'
      ((zcuts V cap pre room dc x R ra t).Tgt (fun st => Runs st.pc st.data T) 90))
    (fun a s' => Runs a s' ((zcuts V cap pre room dc x R ra t).Tgt (fun st => Runs st.pc st.data T) 90))
    s (Satisfies M)
variable (V cap pre) in

/-- **The statement of part 3** (`p3_tin`): from the state `s` after `ps_str` returned (the line read up to the
string `S`'s closing quote, before `c`; LREC words 1 to 4 = the places `w1`, `w2` of `I` and `P`, the string's pointer and its size, STRBUF's
bytes `buf`), the rest of the block `hTIn` (`rest3_tin`) reaches the head's end or a cut below `tin`'s measure. -/
def P3_tin : Prop :=
  ∀ {k : Nat} (_hk : XInfixAt code k) (room : Room) (dc : Nat)
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (_hlend : LendH V cap pre dc x R ra t T) (_hend : EndH R t T) (_hcs : CallH V cap pre dc x R ra t (AcPre4 V cap pre dc x t 1) cNStr T)
    (wi : GImg) (w16 w24 : BitVec 64) {s : MachineData} (_hc : HC_tin dc x t wi s)
    {I P a b c : Nat} {w1 w2 : BitVec 64} {S : String} {ptr : BitVec 64} {buf : List (BitVec 8)},
    (ConLecheX86.Model.Renum.Own (farAt wi.ids.fs 1) I w1.toNat ∨ wi.ids.cap ≤ w1.toNat) →
    ConLecheX86.Model.Renum.Stands (renAt wi.ids.m 1) (renAt wi.ids.r 1) P w2.toNat → S.utf8ByteSize < 2 ^ 64 → buf.length = cap →
    Win (bytesU x.L) 0 [123, 34, 105, 110, 34, 58] → 6 < a →
    parseValue (line (x.L.drop 6)) = some (.num (I : Int), line (x.L.drop a)) →
    skipWs (line (x.L.drop 6)) = line (x.L.drop 6) →
    Win (bytesU x.L) a [44, 34, 115, 116, 114, 34, 58, 123] →
    Win (bytesU x.L) (a + 8) [34, 112, 114, 101, 34, 58] → a + 14 < b →
    parseValue (line (x.L.drop (a + 14))) = some (.num (P : Int), line (x.L.drop b)) →
    skipWs (line (x.L.drop (a + 14))) = line (x.L.drop (a + 14)) →
    Win (bytesU x.L) b [44, 34, 115, 116, 114, 34, 58] → x.L[b + 7]? = some 0x22#8 → b + 7 < c →
    parseValue (line (x.L.drop (b + 7))) = some (.str S, line (x.L.drop c)) →
    0x0A#8 ∉ x.L.take c →
    StrAt x.base x.L (wiS_tin wi 1#64 w1 w2 ptr
      (BitVec.ofNat 64 S.utf8ByteSize) buf) ptr S →
    s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 c →
    G_tin k room dc x R ra t T rest3_tin s
      (FMem V cap pre dc x R ra t (qw V cap pre x (wiS_tin wi 0#64 w1 w2 ptr
        (BitVec.ofNat 64 S.utf8ByteSize) buf)) w16 w24 s.regs.rsp.toBitVec)

end ConLecheX86.F2.Prove.F1.Gap.PgL
