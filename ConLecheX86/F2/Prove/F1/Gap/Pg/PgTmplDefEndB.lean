import ConLecheX86.Hand.Prove.F1.PgTmplDefEndB
import ConLecheX86.F2.Prove.F1.Gap.PgCuts
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgTmplThmEndB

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

/-- `wiSetS` of the reader's cells, the maps' image as it is. -/
abbrev wiSetS (wi : GImg) (lr' : List (BitVec 64)) (f : BitVec 64) (W' : List (BitVec 64)) (n : Nat) (buf : List (BitVec 8)) : GImg := ⟨ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiSetS wi.toLImg lr' f W' n buf, wi.ids⟩

/-- `wiDef` of the reader's cells, the maps' image as it is. -/
abbrev wiDef (wi : GImg) (N T Vv : Nat) (hr : HintsRec) (as ps : List Nat) (f ptr : BitVec 64) (S : String) (buf : List (BitVec 8)) : GImg :=
  ⟨ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiDef wi.toLImg N T Vv hr as ps f ptr S buf, wi.ids⟩

/-- The image facts stand for the cells with a new LREC of 12 words, fuel word, LISTBUF words of the same count,
a top within them, and STRBUF's bytes of its size. -/
theorem pok_setS_td {x : RArgs V cap pre} {p : PState} {wi : GImg} {lr' : List (BitVec 64)} {f : BitVec 64}
    {W' : List (BitVec 64)} {n : Nat} {buf : List (BitVec 8)} (h : POK V (W cap pre) p (qw V cap pre x wi))
    (hl : lr'.length = 12) (hW : W'.length = wi.c.LA.W.length) (hn : n ≤ W'.length) (hb : buf.length = cap) :
    POK V (W cap pre) p (qw V cap pre x (wiSetS wi lr' f W' n buf)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have ha : (wiSetS wi lr' f W' n buf).c.OK := by
    obtain ⟨⟨_, a2⟩, a3⟩ := h4.areas
    refine ⟨⟨hn, ?_⟩, a3⟩
    show wi.c.LA.b.toNat + 8 * W'.length < 2 ^ 64
    rw [hW]; exact a2
  have hw32 : (wiSetS wi lr' f W' n buf).c.LA.W.length < 2 ^ 32 := by
    show W'.length < 2 ^ 32
    rw [hW]; exact h4.lw32
  exact ⟨h1, h2, h3, { h4 with lr := hl, areas := ha, lw32 := hw32, sbuf := hb }⟩

/-- The access facts stand for the same cells. -/
theorem pacc_setS_td {x : RArgs V cap pre} {B S : BitVec 64} {wi : GImg} {lr' : List (BitVec 64)}
    {f : BitVec 64} {W' : List (BitVec 64)} {n : Nat} {buf : List (BitVec 8)}
    (h : PAcc V (W cap pre) B S (qw V cap pre x wi)) (hW : W'.length = wi.c.LA.W.length) :
    PAcc V (W cap pre) B S (qw V cap pre x (wiSetS wi lr' f W' n buf)) := by
  obtain ⟨h1, h2, h3, ⟨h4, a1, ⟨o1, o2, ⟨la1, la2⟩, o4⟩, a3⟩, hn⟩ := h
  refine ⟨h1, h2, h3, ⟨h4, a1, ⟨o1, o2, ⟨?_, la2⟩, o4⟩, a3⟩, hn⟩
  show WrOK wi.c.LA.b (8 * W'.length)
  rw [hW]; exact la1

theorem tdef_end {dc : Nat} {x : RArgs V cap pre} {t s : MachineData} {wi : GImg}
    {w16 w24 f ptr : BitVec 64} {N T Vv n q v : Nat} {aN pN as ps : List Nat} {H : Json} {hr : HintsRec} {S : String}
    {buf : List (BitVec 8)} {a b0 b c d e g : Nat}
    (hfr : FRegs V cap pre dc x t s) (hzi : ZImg V cap pre x t (wiZ wi)) (hfirst : x.fl = 0)
    (h12 : s.regs.r12.toBitVec = 0#64) (hbx : s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 (g + 1))
    (h0 : Win (bytesU x.L) 0 [123, 34, 100, 101, 102, 34, 58, 123, 34, 97, 108, 108, 34, 58, 91])
    (ha : 14 < a)
    (hA : parseValue (line (x.L.drop 14)) = some (.arr (aN.map NatList.numJ), line (x.L.drop a)))
    (h1 : Win (bytesU x.L) a [44, 34, 104, 105, 110, 116, 115, 34, 58]) (hab0 : a + 9 < b0)
    (hH : parseValue (line (x.L.drop (a + 9))) = some (H, line (x.L.drop b0)))
    (hHs : skipWs (line (x.L.drop (a + 9))) = line (x.L.drop (a + 9))) (hHv : H.hints? = some hr)
    (h2 : Win (bytesU x.L) b0 [44, 34, 108, 101, 118, 101, 108, 80, 97, 114, 97, 109, 115, 34, 58, 91])
    (hb0b : b0 + 15 < b)
    (hP : parseValue (line (x.L.drop (b0 + 15))) = some (.arr (pN.map NatList.numJ), line (x.L.drop b)))
    (h3 : Win (bytesU x.L) b [44, 34, 110, 97, 109, 101, 34, 58]) (hbc : b + 8 < c)
    (hN : parseValue (line (x.L.drop (b + 8))) = some (.num (N : Int), line (x.L.drop c)))
    (hNs : skipWs (line (x.L.drop (b + 8))) = line (x.L.drop (b + 8)))
    (h4 : Win (bytesU x.L) c [44, 34, 115, 97, 102, 101, 116, 121, 34, 58]) (hq : x.L[c + 10]? = some 0x22#8)
    (hcd : c + 10 < d)
    (hS : parseValue (line (x.L.drop (c + 10))) = some (.str S, line (x.L.drop d)))
    (h5 : Win (bytesU x.L) d [44, 34, 116, 121, 112, 101, 34, 58]) (hde : d + 8 < e)
    (hT : parseValue (line (x.L.drop (d + 8))) = some (.num (T : Int), line (x.L.drop e)))
    (hTs : skipWs (line (x.L.drop (d + 8))) = line (x.L.drop (d + 8)))
    (h6 : Win (bytesU x.L) e [44, 34, 118, 97, 108, 117, 101, 34, 58]) (heg : e + 9 < g)
    (hV : parseValue (line (x.L.drop (e + 9))) = some (.num (Vv : Int), line (x.L.drop g)))
    (hVs : skipWs (line (x.L.drop (e + 9))) = line (x.L.drop (e + 9)))
    (h7 : Win (bytesU x.L) g [125, 125]) (hnl : 0x0A#8 ∉ x.L.take g)
       (hn64 : n < 2 ^ 64) (hq64 : q < 2 ^ 64) (hv64 : v < 2 ^ 64) (hps64 : ∀ v ∈ ps, v < 2 ^ 64)
    (sN : ConLecheX86.Model.Renum.Stands (renAt wi.ids.m 1) (renAt wi.ids.r 1) N n) (sT : ConLecheX86.Model.Renum.Stands (renAt wi.ids.m 3) (renAt wi.ids.r 3) T q)
    (sV : ConLecheX86.Model.Renum.Stands (renAt wi.ids.m 3) (renAt wi.ids.r 3) Vv v) (sP : StandsP wi.ids 1 pN ps)
    (hh19 : hHeight hr < 10 ^ 19) (hS64 : S.utf8ByteSize < 2 ^ 64) (hbuf : buf.length = cap)
    (hstr : StrAt x.base x.L (wiDef wi n q v hr as ps f ptr S buf) ptr S)
    (hasl : as.length ≤ wi.c.LA.W.length) (hpsl : ps.length ≤ wi.c.LA.W.length)
    (hf : f.toNat ≤ wi.c.fuel.toNat) :
    LAll V cap pre dc x t
        ⟨g + 1, [("def", .obj [("all", .arr (aN.map NatList.numJ)), ("hints", H),
            ("levelParams", .arr (pN.map NatList.numJ)), ("name", .num (N : Int)), ("safety", .str S),
            ("type", .num (T : Int)), ("value", .num (Vv : Int))])],
          none, .decl (.defn ⟨n, ps, q⟩ v hr S), wiDef wi n q v hr as ps f ptr S buf, w16, w24⟩ s ∧
      LContA x.L [("def", .obj [("all", .arr (aN.map NatList.numJ)), ("hints", H),
            ("levelParams", .arr (pN.map NatList.numJ)), ("name", .num (N : Int)), ("safety", .str S),
            ("type", .num (T : Int)), ("value", .num (Vv : Int))])] (g + 1) ∧
      skipWs (line (x.L.drop (g + 1))) = line (x.L.drop (g + 1)) ∧ g + 1 ≤ g + 1 ∧ g + 1 < x.L.length ∧
      0x0A#8 ∉ x.L.take (g + 1) ∧ s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 (g + 1) := by
  obtain ⟨hpok, hpacc, hkc⟩ := hzi
  obtain ⟨hcont, hws, hnl1, hlt⟩ :=
    tdef_json_td h0 ha hA h1 hab0 hH hHs h2 hb0b hP h3 hbc hN hNs h4 hq hcd hS h5 hde hT hTs h6 heg hV hVs h7 hnl
  have h64 : (10 : Nat) ^ 19 < 2 ^ 64 := by decide
  have hw32 : wi.c.LA.W.length < 2 ^ 32 := hpok.2.2.2.lw32
  have hWa : (NatList.put wi.c.LA.W 0 as).length = wi.c.LA.W.length := put_len_te _ 0 as (by omega)
  have hWl : (NatList.put (NatList.put wi.c.LA.W 0 as) 0 ps).length = wi.c.LA.W.length := by
    rw [put_len_te _ 0 ps (by omega), hWa]
  have hdec : declIds wi.ids.r.names.word wi.ids.r.exprs.word (.defn ⟨n, ps, q⟩ v hr S) = declIds wi.ids.m.names.word wi.ids.m.exprs.word (.defn ⟨N, pN, T⟩ Vv hr S) := by
    show DeclRec.defn ⟨wi.ids.r.names.word n, ps.map wi.ids.r.names.word, wi.ids.r.exprs.word q⟩ (wi.ids.r.exprs.word v) hr S = _
    rw [show wi.ids.r.names.word n = _ from sN.word, show ps.map wi.ids.r.names.word = _ from sP.words, show wi.ids.r.exprs.word q = _ from sT.word,
      show wi.ids.r.exprs.word v = _ from sV.word]
    rfl
  refine ⟨⟨hfr, ⟨?_, ?_, ⟨_, _, tdef_dec_td N T Vv aN pN H hr S hHv, trivial, ?_⟩, ⟨fun h => by simp at h, fun _ => rfl⟩, hlt, hnl1, ?_⟩,
    ?_, ?_⟩, hcont, hws, Nat.le_refl _, hlt, hnl1, hbx⟩
  · show POK V (W cap pre) x.p (qw V cap pre x (wiDef wi n q v hr as ps f ptr S buf))
    exact pok_setS_td (wi := wiZ wi) hpok (lrDef_len n wi.c.LA.b ps.length q v hr ptr S) hWl (by rw [hWl]; exact hpsl) hbuf
  · show PAcc V (W cap pre) t.regs.r15.toBitVec t.regs.r14.toBitVec
      (qw V cap pre x (wiDef wi n q v hr as ps f ptr S buf))
    exact pacc_setS_td (wi := wiZ wi) hpacc hWl
  · exact hdec
  · exact ⟨⟨⟨⟨hkc.1.1.1.1, hkc.1.1.1.2.1, Nat.le_trans hf hkc.1.1.1.2.2⟩, hkc.1.1.2.1, hkc.1.1.2.2⟩, hkc.1.2⟩, hkc.2⟩
  · exact plat_def_td x.base x.L wi.toLImg n q v hr as ps f ptr S buf hn64 hq64 hv64 (by omega) hS64
      hps64 (by omega) hstr
  · show s.regs.r12.toBitVec = BitVec.ofNat 64 (idxCode none + 256 * x.fl)
    rw [h12, hfirst]
    rfl

end ConLecheX86.F2.Prove.F1.Gap.PgL
