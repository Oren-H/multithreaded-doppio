import ConLecheX86.Hand.Prove.F1.PgTmpl.PgCutsC16B
import ConLecheX86.F2.Prove.F1.PaIndC
import ConLecheX86.Prove.F1.PaIndArgs
import ConLecheX86.F2.Prove.F1.PvRecsStr
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.F2.Prove.F1.PgViewC
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F1.PvTele
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.Prove.F1.PgTmplCode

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

open ConLecheX86.Prove.F1.PgLine hiding W qw K pm FRegs FMem LInv R12 LAll PayPre OBase OVal LDone Cut cuts

namespace ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC LKeepCB.toC lineFcB lineFcB_ro lineFcB_cells lineFcB_ok lineFcB_acc lineFcB_keep)  
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LOKc.toLOK LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)

open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc DeclsOK)

/-! ## The model's side -/

/-- LREC's payload of code 22 is an inductive record. -/
theorem pl_ind_r10 {base : BitVec 64} {L : List (BitVec 8)} {wi : LImg} {lr : List (BitVec 64)}
    {pl : LinePayload} (h : PlAt base L wi lr pl) (h22 : PgLine.wn lr 0 = 22) :
    ∃ ts cs rs, pl = .decl (.ind ts cs rs) ∧ IndAt wi lr ts cs rs := by
  have hc := plAt_code_pj h
  rw [h22] at hc
  cases pl <;> (try rename_i r; cases r) <;> first | exact ⟨_, _, _, rfl, h.2⟩ | (simp [plCode] at hc)

theorem step_ind_r10 {room : Room} {p : PState} {l : List UInt8} {ts : List IndTypeRec} {cs : List IndCtorRec}
    {rs : List IndRecRec} {dh : DeclH} (hr : lineRecord l = some (.decl (.ind ts cs rs)))
    (hd : declOfH p (.ind ts cs rs) = .ok dh) (hroom : room p.decls dh = true) :
    stepOf room false p l = .ok { p with decls := p.decls.push dh } := by
  show ConLecheX86.F2.Prove.F1.Lines.lineStep room p l = _
  simp [ConLecheX86.F2.Prove.F1.Lines.lineStep, hr, applyLineMF2, LineRec.placed, hd, hroom, bind, Except.bind]
  rfl

/-- A name's decode is a name node's. -/
theorem viewN_of_dec_r10 {st : Store} {h : Handle} (hd : (st.decodeN h).isSome = true) :
    (st.viewN? h).isSome = true := by
  cases hv : st.viewN? h with
  | some _ => rfl
  | none => rw [Store.decodeN, hv] at hd; simp at hd

/-- A term's decode is a term node's. -/
theorem viewE_of_dec_r10 {st : Store} {h : Handle} (hd : (st.decodeE h).isSome = true) :
    (st.viewE? h).isSome = true := by
  cases hv : st.viewE? h with
  | some _ => rfl
  | none => rw [Store.decodeE, hv] at hd; simp at hd

/-- Every handle of the maps is below `2 ^ 32` and decodes (pi_validate's `HandlesOK`) from `ImgOK`. -/
theorem handles_r10 {p : PState} {img : StoreImg2} {ids : IdImg} (h : ImgOK p img ids) :
    PiValidate.HandlesOK p := by
  refine ⟨fun i hh e => ?_, fun i hh e => ?_⟩
  · obtain ⟨hi, he⟩ := Array.getElem?_eq_some_iff.mp e
    refine ⟨he ▸ h.nm.getD_lt hi, viewN_of_dec_r10 (h.nmDec _ ?_)⟩
    rw [← he]; exact Array.getElem_mem hi
  · obtain ⟨hi, he⟩ := Array.getElem?_eq_some_iff.mp e
    refine ⟨he ▸ h.ex.getD_lt hi, viewE_of_dec_r10 (h.exDec _ ?_)⟩
    rw [← he]; exact Array.getElem_mem hi

/-! ## The facts `pa_ind`'s arguments need from the cut -/

/-- The blocks and lists of LREC's inductive record lie apart, for the block offsets the LREC words give (the
hypothesis `hA` of `PaIndArgs.args_of_lrec`). -/
def ApartAt_r10 (wi : LImg) (ts : List IndTypeRec) (cs : List IndCtorRec) (rs : List IndRecRec) : Prop :=
  ∀ ot oc oR, Obj.ListIn wi.c.IA.b wi.c.IA.n 20 (wi.lr.getD 2 0#64) (wi.lr.getD 3 0#64) ot →
    Obj.ListIn wi.c.IA.b wi.c.IA.n 10 (wi.lr.getD 4 0#64) (wi.lr.getD 5 0#64) oc →
    Obj.ListIn wi.c.IA.b wi.c.IA.n 15 (wi.lr.getD 6 0#64) (wi.lr.getD 7 0#64) oR →
    IndApart wi.c.IA.W wi.c.LA.b wi.c.RA.b ot oc oR ts.length cs.length rs.length

/-- **What `pa_ind`'s arguments need at the cut `aind` besides `POK`**: LREC and the areas standing for the
inductive record with its blocks apart (`PgSpec.IndAt`), a name in the map, INDBUF not at 0, BLOCK not wrapping
(`LOK`'s `nn0`, `ib0`, `bb64`). -/
structure IndFacts_r10 (p : PState) (g : LS) : Prop where
  lrec : ∀ ts cs rs, g.pl = .decl (.ind ts cs rs) →
    Obj.IndLRec ((g.wi.lr.set 1 0#64).take 8) g.wi.c (.ind ts cs rs) ∧ ApartAt_r10 g.wi ts cs rs
  nn0 : 0 < p.names.size
  ib0 : 0 < g.wi.c.IA.b.toNat
  bb64 : g.wi.d.bb.toNat + 8 * g.wi.d.bcap < 2 ^ 64

/-- Word `j ≠ 1` of LREC with word 1 read as 0 is LREC's word `j`. -/
theorem sg_r10 {L : List (BitVec 64)} {j : Nat} (h : 1 ≠ j) : (L.set 1 0#64).getD j 0#64 = L.getD j 0#64 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

/-- The apartness in the form `Obj.IndApartAt` of LREC's first eight words with word 1 read as 0
(`PgSpec.IndAt`) is `ApartAt_r10`. -/
theorem apartAt_of_take_r10 {wi : LImg} {ts : List IndTypeRec} {cs : List IndCtorRec} {rs : List IndRecRec}
    (h : ∀ ot oc oR,
      Obj.ListIn wi.c.IA.b wi.c.IA.n 20 (((wi.lr.set 1 0#64).take 8).getD 2 0#64)
        (((wi.lr.set 1 0#64).take 8).getD 3 0#64) ot →
      Obj.ListIn wi.c.IA.b wi.c.IA.n 10 (((wi.lr.set 1 0#64).take 8).getD 4 0#64)
        (((wi.lr.set 1 0#64).take 8).getD 5 0#64) oc →
      Obj.ListIn wi.c.IA.b wi.c.IA.n 15 (((wi.lr.set 1 0#64).take 8).getD 6 0#64)
        (((wi.lr.set 1 0#64).take 8).getD 7 0#64) oR →
      IndApart wi.c.IA.W wi.c.LA.b wi.c.RA.b ot oc oR ts.length cs.length rs.length) :
    ApartAt_r10 wi ts cs rs := by
  simp only [PaIndArgs.tk (j := 2) (by decide), PaIndArgs.tk (j := 3) (by decide),
    PaIndArgs.tk (j := 4) (by decide), PaIndArgs.tk (j := 5) (by decide), PaIndArgs.tk (j := 6) (by decide),
    PaIndArgs.tk (j := 7) (by decide), sg_r10 (j := 2) (by decide), sg_r10 (j := 3) (by decide),
    sg_r10 (j := 4) (by decide), sg_r10 (j := 5) (by decide), sg_r10 (j := 6) (by decide),
    sg_r10 (j := 7) (by decide)] at h
  exact h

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
  { p := x.p, m := x.q.ids, d := g.wi.d, ds := pre ++ x.p.decls, LR := g.wi.lr, ib := g.wi.c.IA.b,
    IW := g.wi.c.IA.W, o := o, oc := oc, or := oR, lb := g.wi.c.LA.b, LW := g.wi.c.LA.W, rb := g.wi.c.RA.b,
    RW := g.wi.c.RA.W, ob := g.wi.ob, OW := g.wi.ow, B := B, us := x.q.img.us, tys := ts, cts := cs, rcs := rs }

/-- **`pa_ind`'s arguments** at the cut: from `POK` and the facts of `IndFacts_r10`. -/
theorem argsOK_r10 {x : RArgs V cap pre} {g : LS} {ts : List IndTypeRec} {cs : List IndCtorRec}
    {rs : List IndRecRec} (hok : POK V (W cap pre) x.p (qw V cap pre x g.wi))
    (hL : Obj.IndLRec ((g.wi.lr.set 1 0#64).take 8) g.wi.c (.ind ts cs rs)) (hA : ApartAt_r10 g.wi ts cs rs)
    (hnn0 : 0 < x.p.names.size) (hib0 : 0 < g.wi.c.IA.b.toNat)
    (hbb : g.wi.d.bb.toNat + 8 * g.wi.d.bcap < 2 ^ 64) (B : BitVec 64) :
    ∃ o oc oR, PaInd.ArgsOK (indX_r10 x g B ts cs rs o oc oR) := by
  have hio : ImgOK x.p x.q.img x.q.ids := hok.1
  have hds : DeclsOK (pre ++ x.p.decls) g.wi.d := hok.2.2.1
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
  obtain ⟨o, oc, oR, h1⟩ := PaIndArgs.args_of_lrec (p := x.p) (m := x.q.ids) hl1 hL hA1 hareas.2.1 hareas.1
    hareas.2.2 hlok.lw32 hio.nm hio.ex hio.cap
  have h := argsOK_lr_r10 (LR := g.wi.lr) h1 hlok.lr (sg_r10 (by decide)).symm (sg_r10 (by decide)).symm
    (sg_r10 (by decide)).symm (sg_r10 (by decide)).symm (sg_r10 (by decide)).symm (sg_r10 (by decide)).symm
  exact ⟨o, oc, oR, h, hib0, hareas.2.1.2, hareas.1.2, hareas.2.2.2, hlok.ord, hio.st.wf2, hio.st.arena,
    PvRecs.strOK_of_arena hio.st.arena, handles_r10 hio, hnn0, hds, hbb⟩

omit [XHost] in
/-- The memory after a call whose post opens five ghost values under a pure fact. -/
theorem sat_open5_r10 {α β γ δ ε : Type} {A B F : SepProp} {φ : α → β → γ → δ → ε → Prop}
    {C : α → β → γ → δ → ε → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ∃∗ e, ⌜φ a b c d e⌝ ∗ C a b c d e) ∗ F)) :
    ∃ a b c d e, φ a b c d e ∧ m ⊨ A ∗ B ∗ (C a b c d e ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, d, e, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c d e⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, d, e, hh.1, h, hh.2, hk⟩

theorem wpS_open5_r10 {α β γ δ ε : Type} {pr : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {A B F : SepProp} {φ : α → β → γ → δ → ε → Prop}
    {C : α → β → γ → δ → ε → SepProp}
    (h : ∀ a b c d e, φ a b c d e → wpS pr Q E s (Satisfies (A ∗ B ∗ (C a b c d e ∗ F)))) :
    wpS pr Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ∃∗ e, ⌜φ a b c d e⌝ ∗ C a b c d e) ∗ F))) :=
  fun m hm => let ⟨a, b, c, d, e, hφ, hm'⟩ := sat_open5_r10 hm; h a b c d e hφ m hm'

/-! ## The image after `pa_ind` -/

/-- The reader's image after `pa_ind`: INDBUF, LISTBUF, RULEBUF and ORD with their new words, the new declaration
area; everything else (LREC included) as before. -/
def wiAfter_r10 (wi : LImg) (IW LW RW OW : List (BitVec 64)) (d' : DeclImg) : LImg :=
  { wi with c := { wi.c with LA := { wi.c.LA with W := LW }, IA := { wi.c.IA with W := IW },
                             RA := { wi.c.RA with W := RW } },
            ow := OW, d := d' }

omit [XHost] in
theorem xcap_after_r10 (wi : LImg) (IW LW RW OW : List (BitVec 64)) (d' : DeclImg) :
    (wiAfter_r10 wi IW LW RW OW d').xcap = wi.xcap := rfl

omit [XHost] in
/-- `LOK` of the image after `pa_ind` (the buffers keep their lengths; the store is the same). -/
theorem lok_after_r10 {p p' : PState} {wi : LImg} {IW LW RW OW : List (BitVec 64)} {d' : DeclImg}
    (h : LOKc cap p wi) (hst : p'.st = p.st) (hnm : p'.names = p.names) (hI : IW.length = wi.c.IA.W.length)
    (hL : LW.length = wi.c.LA.W.length) (hR : RW.length = wi.c.RA.W.length) (hO : OW.length = wi.ow.length)
    (hbb : d'.bb = wi.d.bb) (hbcap : d'.bcap = wi.d.bcap) (hdb : d'.db = wi.d.db) (hcap : d'.cap = wi.d.cap) :
    LOKc cap p' (wiAfter_r10 wi IW LW RW OW d') := by
  obtain ⟨hlit, hlr, ⟨⟨hLn, hLb⟩, ⟨hIn, hIb⟩, ⟨hRn, hRb⟩⟩, hsb, hc28, hxle, hord, hlw, hnn0, hib0, hbb64, hdb64, hdcap32⟩ := h
  refine ⟨?_, hlr, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hsb, hc28, hxle, ?_, ?_, ?_, hib0, ?_, ?_,
    by show d'.cap < 2 ^ 32; rw [hcap]; exact hdcap32⟩
  · show LitResOK p'.st wi.lit
    rw [hst]; exact hlit
  · show wi.c.LA.n ≤ LW.length
    omega
  · show wi.c.LA.b.toNat + 8 * LW.length < 2 ^ 64
    omega
  · show wi.c.IA.n ≤ IW.length
    omega
  · show wi.c.IA.b.toNat + 8 * IW.length < 2 ^ 64
    omega
  · show wi.c.RA.n ≤ RW.length
    omega
  · show wi.c.RA.b.toNat + 8 * RW.length < 2 ^ 64
    omega
  · show wi.ob.toNat + 8 * OW.length < 2 ^ 64
    omega
  · show LW.length < 2 ^ 32
    omega
  · rw [hnm]; exact hnn0
  · show d'.bb.toNat + 8 * d'.bcap < 2 ^ 64
    rw [hbb, hbcap]; exact hbb64
  · show d'.db.toNat + 32 * d'.cap < 2 ^ 64
    rw [hdb, hcap]; exact hdb64

/-- `LAcc` of the image after `pa_ind`. -/
theorem lacc_after_r10 {S : BitVec 64} {wi : LImg} {IW LW RW OW : List (BitVec 64)} {d' : DeclImg}
    (h : LAccC cap S wi) (hI : IW.length = wi.c.IA.W.length) (hL : LW.length = wi.c.LA.W.length)
    (hR : RW.length = wi.c.RA.W.length) (hO : OW.length = wi.ow.length) :
    LAccC cap S (wiAfter_r10 wi IW LW RW OW d') := by
  obtain ⟨h1, ⟨o1, o2, ⟨aL1, aL2⟩, ⟨aI1, aI2⟩, ⟨aR1, aR2⟩, o6⟩, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, ⟨o1, o2, ⟨?_, aL2⟩, ⟨?_, aI2⟩, ⟨?_, aR2⟩, o6⟩, h3, h4, ?_, h6, h7⟩
  · show WrOK wi.c.LA.b (8 * LW.length)
    rw [hL]; exact aL1
  · show WrOK wi.c.IA.b (8 * IW.length)
    rw [hI]; exact aI1
  · show WrOK wi.c.RA.b (8 * RW.length)
    rw [hR]; exact aR1
  · show WrOK wi.ob (8 * OW.length)
    rw [hO]; exact h5

/-- `DeclAcc` of the new declaration area (same places, same capacities). -/
theorem declAcc_after_r10 {S : BitVec 64} {ds ds' : Array DeclH} {d d' : DeclImg} (h : DeclAcc S d)
    (hd : DeclsOK ds d) (hd' : DeclsOK ds' d') (hdb : d'.db = d.db) (hcap : d'.cap = d.cap) (hbb : d'.bb = d.bb)
    (hbcap : d'.bcap = d.bcap) : DeclAcc S d' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ?_, ?_⟩
  · show WrOK d'.db (8 * d'.dw.length)
    rw [hdb, hd'.dlen, hcap, ← hd.dlen]; exact h2
  · show WrOK d'.bb (8 * d'.bw.length)
    rw [hbb, hd'.blen, hbcap, ← hd.blen]; exact h3

/-! ## The machine's side -/

/-- The callee's stack at a call from a cut of `pg_line` (`rsp` = `r`, the entry's `rsp` `r + 72`): its grant
`dc` and the return cell lie in the entry's grant of `dc + 80`. -/
theorem stk_call_r10 {dc : Nat} {r tr : BitVec 64} (hsp : tr = r + 72#64) (hstk : StackAt (dc + 80) tr) :
    StackAt dc (r - 8) := by
  subst hsp
  have e : r - 8 - BitVec.ofNat 64 dc = r + 72#64 - BitVec.ofNat 64 (dc + 80) := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dc = D; bv_omega
  refine ⟨hstk.1.within ?_, hstk.2.within ?_⟩ <;> rw [e, BitVec.sub_self, BitVec.toNat_zero] <;> omega

omit [XHost] in
theorem any_absorb_r10 {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

/-- `xdrop_r10 h`: from `h : m ⊨ anyHeap ∗ (A1 ∗ (A2 ∗ ... R))` the goal `m ⊨ anyHeap ∗ R`. -/
syntax "xdrop_r10 " ident : tactic
macro_rules
  | `(tactic| xdrop_r10 $h) => `(tactic| first | exact $h | (have h' := any_absorb_r10 $h; xdrop_r10 h'))

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
