import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR10C16B
import ConLecheX86.F2.Prove.F1.Gap.PgCuts
import ConLecheX86.F2.Prove.F1.Gap.ToLook
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgLineLawB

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

namespace ConLecheX86.F2.Prove.F1.Gap.PgL
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl ConLecheX86.Hand.Prove.F1.PgTmplCode
open_if_ns ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open ConLecheX86.Model.Renum (RenMap renLine)
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC lineFcB lineFcB_ro)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc DeclsOK)

/-- `wiAfter_r10` of the reader's cells, the maps' image as it is. -/
abbrev wiAfter_r10 (wi : GImg) (IW LW RW OW : List (BitVec 64)) (d' : DeclImg) : GImg := ⟨ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiAfter_r10 wi.toLImg IW LW RW OW d', wi.ids⟩

/-- LREC's payload of code 22 is an inductive record. -/
theorem pl_ind_r10 {base : BitVec 64} {L : List (BitVec 8)} {wi : GImg} {lr : List (BitVec 64)}
    {pl : LinePayload} (h : PlAt base L wi lr pl) (h22 : PgLine.wn lr 0 = 22) :
    ∃ ts cs rs, pl = .decl (.ind ts cs rs) ∧ IndAt wi lr ts cs rs := by
  have hc := plAt_code_pj h
  rw [h22] at hc
  cases pl <;> (try rename_i r; cases r) <;> first | exact ⟨_, _, _, rfl, h.2⟩ | (simp [plCode] at hc)

/-- Every handle of the maps is below `2 ^ 32` and decodes (pi_validate's `HandlesOK`) from `ImgOK`. -/
theorem handles_r10 {p : PState} {img : StoreImg2} {ids : GIds} (h : ImgOK p img ids) :
    PiValidate.HandlesOK p := by
  refine ⟨fun i hh e => ?_, fun i hh e => ?_⟩
  · obtain ⟨hi, he⟩ := Array.getElem?_eq_some_iff.mp e
    have hd := h.1.nmDec _ (he ▸ Array.getElem_mem hi)
    have hw := viewN_of_dec_r10 hd
    cases hn : p.st.node? hh with
    | some v => exact ⟨lt_of_node h.1.st.wf hn, hw⟩
    | none => simp [Store.viewN?, hn] at hw
  · obtain ⟨hi, he⟩ := Array.getElem?_eq_some_iff.mp e
    have hd := h.1.exDec _ (he ▸ Array.getElem_mem hi)
    have hw := viewE_of_dec_r10 hd
    cases hn : p.st.node? hh with
    | some v => exact ⟨lt_of_node h.1.st.wf hn, hw⟩
    | none => simp [Store.viewE?, hn] at hw

/-- **What `pa_ind`'s arguments need at the cut `aind` besides `POK`**: LREC and the areas standing for the
inductive record with its blocks apart (`PgSpec.IndAt`), a name in the map, INDBUF not at 0, BLOCK not wrapping
(`LOK`'s `nn0`, `ib0`, `bb64`). -/
structure IndFacts_r10 (p : PState) (g : LS) : Prop where
  lrec : ∀ ts cs rs, g.pl = .decl (.ind ts cs rs) →
    Obj.IndLRec ((g.wi.lr.set 1 0#64).take 8) g.wi.c (.ind ts cs rs) ∧ ApartAt_r10 g.wi ts cs rs
  nn0 : 0 < p.names.size
  ib0 : 0 < g.wi.c.IA.b.toNat
  bb64 : g.wi.d.bb.toNat + 8 * g.wi.d.bcap < 2 ^ 64

/-- `pa_ind_res`'s arguments read LREC's length and words 2..7 only: they hold for any LREC that agrees there. -/
theorem argsOK_lr_r10 {x : PaIndRes.Args} {LR : List (BitVec 64)} (h : PaIndRes.ArgsOK x) (hl : LR.length = 12)
    (h2 : LR.getD 2 0#64 = x.LR.getD 2 0#64) (h3 : LR.getD 3 0#64 = x.LR.getD 3 0#64)
    (h4 : LR.getD 4 0#64 = x.LR.getD 4 0#64) (h5 : LR.getD 5 0#64 = x.LR.getD 5 0#64)
    (h6 : LR.getD 6 0#64 = x.LR.getD 6 0#64) (h7 : LR.getD 7 0#64 = x.LR.getD 7 0#64) :
    PaIndRes.ArgsOK { x with LR := LR } := by
  obtain ⟨-, a2, a3, a4, a5, a6, a7, hT, hC, hR, hU, hLay, rest⟩ := h
  exact ⟨hl, h2.trans a2, h3.trans a3, h4.trans a4, h5.trans a5, h6.trans a6, h7.trans a7, hT, hC, hR, hU,
    ⟨hLay.tc, hLay.tr, hLay.cr, hLay.lists, hLay.rules⟩, rest⟩
variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

/-- `pa_ind`'s ghost record at the cut `aind`: the call's parse state, maps, declaration area (with the records
before the stream), LREC, INDBUF (TYPE, CTOR, REC blocks at `o`, `oc`, `oR`), LISTBUF, RULEBUF, ORD, the arena. -/
def indX_r10 (x : RArgs V cap pre) (g : LS) (B : BitVec 64) (ts : List IndTypeRec) (cs : List IndCtorRec)
    (rs : List IndRecRec) (o oc oR : Nat) : PaInd.Args :=
  { p := x.p, m := g.wi.ids.toIdImg, d := g.wi.d, ds := pre ++ x.p.decls, LR := g.wi.lr, ib := g.wi.c.IA.b,
    IW := g.wi.c.IA.W, o := o, oc := oc, or := oR, lb := g.wi.c.LA.b, LW := g.wi.c.LA.W, rb := g.wi.c.RA.b,
    RW := g.wi.c.RA.W, ob := g.wi.ob, OW := g.wi.ow, B := B, us := x.q.img.us, tys := ts, cts := cs, rcs := rs, ren := g.wi.ids.r }

/-- The step of an inductive line (not the stream's first): the line's record `M` by numbers is the block by places once both are looked up; the model's record `dh` of that is pushed;
the renumbering stays. -/
theorem step_ind_r10 {room : Room} {x : RArgs V cap pre} {g : LS} {M : LineRec} {ts : List IndTypeRec} {cs : List IndCtorRec} {rs : List IndRecRec} {dh : DeclH} (hfirst : x.fl = 0)
    (hrec : lineRecord (line x.L) = some M) (hs : SameLine g.wi.ids.m g.wi.ids.r g.wi.ids.cap g.wi.ids.fs M (recOf g.pl g.idx)) (hpl : g.pl = .decl (.ind ts cs rs))
    (hm : g.wi.ids.m = x.q.ids.m)
    (hd : declOfH x.p (ConLecheX86.Model.Renum.declIds g.wi.ids.r.names.word g.wi.ids.r.exprs.word (.ind ts cs rs)) = .ok dh) (hroom : room x.p.decls dh = true) :
    StepR room x { x.p with decls := x.p.decls.push dh } g.wi.ids := by
  rw [hpl] at hs
  refine stepR_of hfirst hrec (by rw [← hm]; exact renLine_decl_same hs) ?_
  simp [applyLineMF2, LineRec.placed, hd, hroom, bind, Except.bind]
  rfl

omit [XHost] in
theorem maskScr_own (S : BitVec 64) : ConLecheX86.Prove.F1.Apply.MaskScr S = (memRegion (S + 4040#64) 4 ∗ (memRegion (S + 4032#64) 4 ∗ memRegion (S + 4044#64) 4)) := by
  unfold ConLecheX86.Prove.F1.Apply.MaskScr
  rw [memRegion_split (S + 4040#64) 4 4 (by decide), show S + 4040#64 + BitVec.ofNat 64 4 = S + 4044#64 by rw [BitVec.add_assoc]; rfl, SepProp.sepConj_left_comm]

/-- **`pa_ind`'s arguments** at the cut: from `POK` and the facts of `IndFacts_r10`. -/
theorem argsOK_r10 {x : RArgs V cap pre} {g : LS} {ts : List IndTypeRec} {cs : List IndCtorRec}
    {rs : List IndRecRec} (hok : POK V (W cap pre) x.p (qw V cap pre x g.wi))
    (hL : Obj.IndLRec ((g.wi.lr.set 1 0#64).take 8) g.wi.c (.ind ts cs rs)) (hA : ApartAt_r10 g.wi ts cs rs)
    (hnn0 : 0 < x.p.names.size) (hib0 : 0 < g.wi.c.IA.b.toNat)
    (hbb : g.wi.d.bb.toNat + 8 * g.wi.d.bcap < 2 ^ 64) (B : BitVec 64) :
    ∃ o oc oR, PaInd.ArgsOK (indX_r10 x g B ts cs rs o oc oR) := by
  have hio : ImgOK x.p x.q.img g.wi.ids := hok.1
  have hds : DeclsOK (pre ++ x.p.decls) g.wi.d := hok.2.2.1.1
  have hlok : LOKc cap x.p g.wi := hok.2.2.2
  have hareas := hlok.areas
  have hl1 : (g.wi.lr.set 1 0#64).length = 12 := by rw [List.length_set]; exact hlok.lr
  have hA1 : ∀ ot oc oR,
      Obj.ListIn g.wi.c.IA.b g.wi.c.IA.n 20 ((g.wi.lr.set 1 0#64).getD 2 0#64) ((g.wi.lr.set 1 0#64).getD 3 0#64) ot →
      Obj.ListIn g.wi.c.IA.b g.wi.c.IA.n 10 ((g.wi.lr.set 1 0#64).getD 4 0#64) ((g.wi.lr.set 1 0#64).getD 5 0#64) oc →
      Obj.ListIn g.wi.c.IA.b g.wi.c.IA.n 15 ((g.wi.lr.set 1 0#64).getD 6 0#64) ((g.wi.lr.set 1 0#64).getD 7 0#64) oR →
      IndApart g.wi.c.IA.W g.wi.c.LA.b g.wi.c.RA.b ot oc oR ts.length cs.length rs.length := by
    simp only [sg_r10 (j := 2) (by decide), sg_r10 (j := 3) (by decide), sg_r10 (j := 4) (by decide),
      sg_r10 (j := 5) (by decide), sg_r10 (j := 6) (by decide), sg_r10 (j := 7) (by decide)]
    exact hA
  obtain ⟨o, oc, oR, h1⟩ := PaIndArgs.args_of_lrec (p := x.p) (m := g.wi.ids.toIdImg) (ren := g.wi.ids.r) hl1 hL hA1 hareas.2.1 hareas.1
    hareas.2.2 hlok.lw32 hio.1.nm.toLook hio.1.ex.toLook hio.1.cap
  have h := argsOK_lr_r10 (LR := g.wi.lr) h1 hlok.lr (sg_r10 (by decide)).symm (sg_r10 (by decide)).symm
    (sg_r10 (by decide)).symm (sg_r10 (by decide)).symm (sg_r10 (by decide)).symm (sg_r10 (by decide)).symm
  exact ⟨o, oc, oR, h, hib0, hareas.2.1.2, hareas.1.2, hareas.2.2.2, hlok.ord, hio.1.st.wf2, hio.1.st.arena,
    PvRecs.strOK_of_arena hio.1.st.arena, handles_r10 hio, Nat.lt_of_lt_of_le hnn0 hio.1.nm.size_le, hds, hbb, hio.1.masks.tab⟩

end ConLecheX86.F2.Prove.F1.Gap.PgL
