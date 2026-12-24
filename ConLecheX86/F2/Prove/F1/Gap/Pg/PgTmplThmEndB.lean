import ConLecheX86.Hand.Prove.F1.PgTmplEnd2B
import ConLecheX86.F2.Prove.F1.Gap.PgCuts
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgTmplSetB
import ConLecheX86.F2.Prove.F1.Gap.ListPack
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgTmplDefsB
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgTmplIeDefsB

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
open ConLecheX86.Model.Renum (RenMap renLine declIds)
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC lineFcB lineFcB_ro)
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (Win win_cmp win_sub win_app)
variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

theorem tthm_end {dc : Nat} {x : RArgs V cap pre} {t s : MachineData} {wi : GImg}
    {w16 w24 f : BitVec 64} {N T Vv n q v : Nat} {aN pN as ps : List Nat} {a b c d e : Nat}
    (hfr : FRegs V cap pre dc x t s) (hzi : ZImg V cap pre x t (wiZ wi)) (hfirst : x.fl = 0)
    (h12 : s.regs.r12.toBitVec = 0#64) (hbx : s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 (e + 1))
    (h0 : Win (bytesU x.L) 0 [123, 34, 116, 104, 109, 34, 58, 123, 34, 97, 108, 108, 34, 58, 91])
    (ha : 14 < a)
    (hA : parseValue (line (x.L.drop 14)) = some (.arr (aN.map NatList.numJ), line (x.L.drop a)))
    (h1 : Win (bytesU x.L) a [44, 34, 108, 101, 118, 101, 108, 80, 97, 114, 97, 109, 115, 34, 58, 91])
    (hab : a + 15 < b)
    (hP : parseValue (line (x.L.drop (a + 15))) = some (.arr (pN.map NatList.numJ), line (x.L.drop b)))
    (h2 : Win (bytesU x.L) b [44, 34, 110, 97, 109, 101, 34, 58]) (hbc : b + 8 < c)
    (hN : parseValue (line (x.L.drop (b + 8))) = some (.num (N : Int), line (x.L.drop c)))
    (hNs : skipWs (line (x.L.drop (b + 8))) = line (x.L.drop (b + 8)))
    (h3 : Win (bytesU x.L) c [44, 34, 116, 121, 112, 101, 34, 58]) (hcd : c + 8 < d)
    (hT : parseValue (line (x.L.drop (c + 8))) = some (.num (T : Int), line (x.L.drop d)))
    (hTs : skipWs (line (x.L.drop (c + 8))) = line (x.L.drop (c + 8)))
    (h4 : Win (bytesU x.L) d [44, 34, 118, 97, 108, 117, 101, 34, 58]) (hde : d + 9 < e)
    (hV : parseValue (line (x.L.drop (d + 9))) = some (.num (Vv : Int), line (x.L.drop e)))
    (hVs : skipWs (line (x.L.drop (d + 9))) = line (x.L.drop (d + 9)))
    (h5 : Win (bytesU x.L) e [125, 125]) (hnl : 0x0A#8 ∉ x.L.take e)
    (hn64 : n < 2 ^ 64) (hq64 : q < 2 ^ 64) (hv64 : v < 2 ^ 64) (hps64 : ∀ v ∈ ps, v < 2 ^ 64)
    (sN : ConLecheX86.Model.Renum.Stands (renAt wi.ids.m 1) (renAt wi.ids.r 1) N n) (sT : ConLecheX86.Model.Renum.Stands (renAt wi.ids.m 3) (renAt wi.ids.r 3) T q)
    (sV : ConLecheX86.Model.Renum.Stands (renAt wi.ids.m 3) (renAt wi.ids.r 3) Vv v) (sP : StandsP wi.ids 1 pN ps)
    (hasl : as.length ≤ wi.c.LA.W.length) (hpsl : ps.length ≤ wi.c.LA.W.length)
    (hf : f.toNat ≤ wi.c.fuel.toNat) :
    LAll V cap pre dc x t
        ⟨e + 1, [("thm", .obj [("all", .arr (aN.map NatList.numJ)), ("levelParams", .arr (pN.map NatList.numJ)),
            ("name", .num (N : Int)), ("type", .num (T : Int)), ("value", .num (Vv : Int))])],
          none, .decl (.thm ⟨n, ps, q⟩ v), wiThm wi n q v as ps f, w16, w24⟩ s ∧
      LContA x.L [("thm", .obj [("all", .arr (aN.map NatList.numJ)), ("levelParams", .arr (pN.map NatList.numJ)),
            ("name", .num (N : Int)), ("type", .num (T : Int)), ("value", .num (Vv : Int))])] (e + 1) ∧
      skipWs (line (x.L.drop (e + 1))) = line (x.L.drop (e + 1)) ∧ e + 1 ≤ e + 1 ∧ e + 1 < x.L.length ∧
      0x0A#8 ∉ x.L.take (e + 1) ∧ s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 (e + 1) := by
  obtain ⟨hpok, hpacc, hkc⟩ := hzi
  obtain ⟨hcont, hws, hnl1, hlt⟩ :=
    tthm_json_th h0 ha hA h1 hab hP h2 hbc hN hNs h3 hcd hT hTs h4 hde hV hVs h5 hnl
  have hw32 : wi.c.LA.W.length < 2 ^ 32 := hpok.2.2.2.lw32
  have hWa : (NatList.put wi.c.LA.W 0 as).length = wi.c.LA.W.length := put_len_te _ 0 as (by omega)
  have hWl : (NatList.put (NatList.put wi.c.LA.W 0 as) 0 ps).length = wi.c.LA.W.length := by
    rw [put_len_te _ 0 ps (by omega), hWa]
  have hdec : declIds wi.ids.r.names.word wi.ids.r.exprs.word (.thm ⟨n, ps, q⟩ v) = declIds wi.ids.m.names.word wi.ids.m.exprs.word (.thm ⟨N, pN, T⟩ Vv) := by
    show DeclRec.thm ⟨wi.ids.r.names.word n, ps.map wi.ids.r.names.word, wi.ids.r.exprs.word q⟩ (wi.ids.r.exprs.word v) = _
    rw [show wi.ids.r.names.word n = _ from sN.word, show ps.map wi.ids.r.names.word = _ from sP.words, show wi.ids.r.exprs.word q = _ from sT.word,
      show wi.ids.r.exprs.word v = _ from sV.word]
    rfl
  refine ⟨⟨hfr, ⟨?_, ?_, ⟨_, _, tthm_dec_th N T Vv aN pN, trivial, ?_⟩, ⟨fun h => by simp at h, fun _ => rfl⟩, hlt, hnl1, ?_⟩, ?_, ?_⟩,
    hcont, hws, Nat.le_refl _, hlt, hnl1, hbx⟩
  · show POK V (W cap pre) x.p (qw V cap pre x (wiThm wi n q v as ps f))
    exact pok_set_te (wi := wiZ wi) hpok rfl hWl (by rw [hWl]; exact hpsl)
  · show PAcc V (W cap pre) t.regs.r15.toBitVec t.regs.r14.toBitVec (qw V cap pre x (wiThm wi n q v as ps f))
    exact pacc_set_te (wi := wiZ wi) hpacc hWl
  · exact hdec
  · exact ⟨⟨⟨⟨hkc.1.1.1.1, hkc.1.1.1.2.1, Nat.le_trans hf hkc.1.1.1.2.2⟩, hkc.1.1.2.1, hkc.1.1.2.2⟩, hkc.1.2⟩, hkc.2⟩
  · exact plat_thm_te x.base x.L wi.toLImg n q v as ps f hn64 hq64 hv64 hps64 (by omega)
  · show s.regs.r12.toBitVec = BitVec.ofNat 64 (idxCode none + 256 * x.fl)
    rw [h12, hfirst]
    rfl

end ConLecheX86.F2.Prove.F1.Gap.PgL
