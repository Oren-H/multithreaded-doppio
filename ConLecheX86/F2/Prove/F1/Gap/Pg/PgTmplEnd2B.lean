import ConLecheX86.Hand.Prove.F1.PgTmplEnd2B
import ConLecheX86.F2.Prove.F1.Gap.PgCuts
import ConLecheX86.Hand.Prove.F1.PgTmplConstJB
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgTmplDefsB
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgR3BaseB
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgTmplSetB
import ConLecheX86.F2.Prove.F1.Gap.ListPack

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
variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

theorem tconst_end_tc {dc : Nat} {x : RArgs V cap pre} {t s : MachineData} {wi : GImg}
    {w16 w24 f : BitVec 64} {N I nN nI : Nat} {us nus : List Nat} {a b c : Nat}
    (hfr : FRegs V cap pre dc x t s) (hzi : ZImg V cap pre x t (wiZ wi)) (hfirst : x.fl = 0)
    (h12 : s.regs.r12.toBitVec = 3#64) (hbx : s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 c)
    (h0 : Win (bytesU x.L) 0 [123, 34, 99, 111, 110, 115, 116, 34, 58, 123, 34, 110, 97, 109, 101, 34, 58])
    (ha : 17 < a)
    (hN : parseValue (line (x.L.drop 17)) = some (.num (nN : Int), line (x.L.drop a)))
    (hNs : skipWs (line (x.L.drop 17)) = line (x.L.drop 17))
    (h1 : Win (bytesU x.L) a [44, 34, 117, 115, 34, 58, 91]) (hab : a + 6 < b)
    (hU : parseValue (line (x.L.drop (a + 6))) = some (.arr (nus.map NatList.numJ), line (x.L.drop b)))
    (h2 : Win (bytesU x.L) b [125, 44, 34, 105, 101, 34, 58]) (hbc : b + 7 < c)
    (hI : parseValue (line (x.L.drop (b + 7))) = some (.num (nI : Int), line (x.L.drop c)))
    (hIs : skipWs (line (x.L.drop (b + 7))) = line (x.L.drop (b + 7)))
    (h3 : Win (bytesU x.L) c [125]) (hnl : 0x0A#8 ∉ x.L.take c)
    (hN64 : N < 2 ^ 64) (hI64 : I < 2 ^ 64) (hus64 : ∀ v ∈ us, v < 2 ^ 64)
    (hstN : ConLecheX86.Model.Renum.Stands (renAt wi.ids.m 1) (renAt wi.ids.r 1) nN N) (hstU : StandsP wi.ids 2 nus us)
    (hown : ConLecheX86.Model.Renum.Own (farAt wi.ids.fs 3) nI I ∨ wi.ids.cap ≤ I)
    (husl : us.length ≤ wi.c.LA.W.length) (hf : f.toNat ≤ wi.c.fuel.toNat) :
    LAll V cap pre dc x t
        ⟨c, [("const", .obj [("name", .num (nN : Int)), ("us", .arr (nus.map NatList.numJ))]), ("ie", .num (nI : Int))],
          some (.ie, I), .expr (.const N us), wiConst wi N I us f, w16, w24⟩ s ∧
      LContA x.L [("const", .obj [("name", .num (nN : Int)), ("us", .arr (nus.map NatList.numJ))]),
        ("ie", .num (nI : Int))] c ∧
      skipWs (line (x.L.drop c)) = line (x.L.drop c) ∧ c ≤ c ∧ c < x.L.length ∧ 0x0A#8 ∉ x.L.take c ∧
      s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 c := by
  obtain ⟨hpok, hpacc, hkc⟩ := hzi
  obtain ⟨hcont, hws, hlt⟩ := tconst_json_tc h0 ha hN hNs h1 hab hU h2 hbc hI hIs h3 hnl
  have hdecG : DecG wi.ids [("const", .obj [("name", .num (nN : Int)), ("us", .arr (nus.map NatList.numJ))]), ("ie", .num (nI : Int))]
      (some (.ie, I)) (.expr (.const N us)) :=
    ⟨_, _, tconst_dec_tc nN nI nus, ⟨rfl, hown⟩, by
      show ConLeche.Frontend.ExprRec.const _ _ = ConLeche.Frontend.ExprRec.const _ _
      rw [show wi.ids.r.names.word N = _ from hstN.word, show us.map wi.ids.r.levels.word = _ from ConLecheX86.Model.Renum.StandsL.words hstU]
      rfl⟩
  have hw32 : wi.c.LA.W.length < 2 ^ 32 := hpok.2.2.2.lw32
  have hWl : (NatList.put wi.c.LA.W 0 us).length = wi.c.LA.W.length := put_len_te _ 0 us (by omega)
  refine ⟨⟨hfr, ⟨?_, ?_, hdecG, ⟨fun _ _ => ?_, fun h => by simp at h⟩, hlt, hnl, ?_⟩, ?_, ?_⟩,
    hcont, hws, Nat.le_refl _, hlt, hnl, hbx⟩
  · show POK V (W cap pre) x.p (qw V cap pre x (wiConst wi N I us f))
    exact pok_set_te (wi := wiZ wi) hpok rfl hWl (by rw [hWl]; exact husl)
  · show PAcc V (W cap pre) t.regs.r15.toBitVec t.regs.r14.toBitVec (qw V cap pre x (wiConst wi N I us f))
    exact pacc_set_te (wi := wiZ wi) hpacc hWl
  · show (BitVec.ofNat 64 I).toNat = I
    exact ofNat_toNat_te hI64
  · exact ⟨⟨⟨⟨hkc.1.1.1.1, hkc.1.1.1.2.1, Nat.le_trans hf hkc.1.1.1.2.2⟩, hkc.1.1.2.1, hkc.1.1.2.2⟩, hkc.1.2⟩, hkc.2⟩
  · exact plat_const_te x.base x.L wi.toLImg N I us f hN64 hus64 (by omega)
  · show s.regs.r12.toBitVec = BitVec.ofNat 64 (idxCode (some (.ie, I)) + 256 * x.fl)
    rw [h12, hfirst]
    rfl

end ConLecheX86.F2.Prove.F1.Gap.PgL
