import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR2C16TB
import ConLecheX86.F2.Prove.F1.Gap.PgCuts
import ConLecheX86.F2.Prove.F1.Gap.DecStep
import ConLecheX86.F2.Prove.F1.Gap.ListPack
import ConLecheX86.F2.Prove.F1.Gap.IndPack

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open_if_ns ConLecheX86.Prove.F1.Lines
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.F2.Prove.F1.PgView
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
variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

/-- `strImg_r2` of the reader's cells, the maps' image as it is. -/
abbrev strImg_r2 (wi : GImg) (ptr rax : BitVec 64) (buf' : List (BitVec 8)) : GImg := ⟨ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin.strImg_r2 wi.toLImg ptr rax buf', wi.ids⟩

/-- A give-up at `cl_reject` from a cut state `s` of `pg_line`. -/
theorem give_r2' {room : Room} {dc : Nat} {x : RArgs V cap pre} {R : SepProp} {ra : Int64} {t st : MachineData}
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st)
    (hm : st.dmem ⊨ anyHeap ∗ R) :
    (pgLineRT V cap pre room).Outcome (dc + 80) x R ra t ⟨st, Kraken.Labels.label! "cl_reject"⟩ :=
  Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.reject, h14, h15, hdf, hkept⟩, hm⟩

/-- A give-up of a callee called at `s` (`r14`, `r15` there as at the entry `t`): `pg_line`'s end. -/
theorem gend_r2' {room : Room} {dc : Nat} {x : RArgs V cap pre} {R : SepProp} {ra : Int64} {t s st : MachineData}
    {a : Int64} (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hkept : Kept t s)
    (hends : GiveUpAt s a st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (pgLineRT V cap pre room).Outcome (dc + 80) x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨hends.1, hends.2.1.trans h14, hends.2.2.1.trans h15, hends.2.2.2.1,
    ConLecheX86.Prove.Exit.kept_trans hkept hends.2.2.2.2⟩, hm⟩

/-- The measure goes down when the cursor moves forward (within the line). -/
theorem pm_lt_r2 {x : RArgs V cap pre} {a b rk1 rk2 : Nat} (hab : b < a) (ha : a ≤ x.L.length)
    (hrk : rk1 < 2 ^ 29) : pm V cap pre x a rk1 < pm V cap pre x b rk2 := by
  unfold pm K
  have h1 : x.L.length + 1 - a + 1 ≤ x.L.length + 1 - b := by omega
  have h2 := Nat.mul_le_mul_right (x.L.length + 2 ^ 29) h1
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

/-- **LInv for a new line state** whose image differs from the old one only in LREC and STRBUF. -/
theorem linv_mk_r2 {x : RArgs V cap pre} {B S : BitVec 64} {g : LS} (c' : Nat)
    (kvs' : List (String × Json)) (pl' : LinePayload) (wi' : GImg) (s16 s24 : BitVec 64)
    (hLI : LInv V cap pre x B S g) (hd : wi'.d = g.wi.d) (hok : LOKc cap x.p wi') (hacc : LAccC cap S wi')
    (hdec : DecG g.wi.ids kvs' g.idx pl')
    (hidx : (g.idx.isSome → plCode pl' ≠ 22 → PgLine.wn wi'.lr 1 = idxVal g.idx) ∧ (g.idx = none → wd wi'.lr 1 = 0#64))
    (hc : c' < x.L.length)
    (hnl : 0x0A#8 ∉ x.L.take c') (hk : LKeepC g.wi wi' := by first | exact LKeepC.refl _ | exact ⟨⟨rfl, rfl, Nat.le_refl _⟩, rfl, rfl, rfl, rfl⟩)
    (hsb : wi'.sbase = g.wi.sbase := by exact rfl)
    (hids : wi'.ids = g.wi.ids := by exact rfl) :
    LInv V cap pre x B S ⟨c', kvs', g.idx, pl', wi', s16, s24⟩ := by
  obtain ⟨⟨himg, hV, hD, -⟩, ⟨hSA, hVA, hIA, ⟨hDA, -⟩, hNA⟩, -, -, -, -, hkp⟩ := hLI
  have hD' : Decl.DeclsOK (pre ++ x.p.decls) wi'.d ∧ ConLecheX86.F2.Prove.F1.Masks.OwnL x.p.st wi'.d := by rw [hd]; exact hD
  have hDA' : Decl.DeclAcc S wi'.d := by rw [hd]; exact hDA
  obtain ⟨wl, i⟩ := wi'
  cases hids
  exact ⟨⟨himg, hV, hD', hok⟩, ⟨hSA, hVA, hIA, ⟨hDA', hacc⟩, hNA⟩, hdec, hidx, hc, hnl, ⟨LKeepCB.transC hkp.1 hk ⟨congrArg (·.db) hd, congrArg (·.bb) hd, hsb⟩, hkp.2⟩⟩

theorem pcells_r2 (x : RArgs V cap pre) (B S : BitVec 64) (wi : GImg) :
    PCells V (W cap pre) B S (qw V cap pre x wi) = ((StoreCells2 B S x.q.img ∗ (V.cells S x.q.vi ∗ IdCells S wi.ids)) ∗
      (ConLecheX86.Prove.F1.Decl.DeclCells S wi.d ∗ LCellsC cap S wi)) := rfl

/-- LREC's words replaced (12 of them): the image's facts kept. -/
theorem pok_lr_r2 {x : RArgs V cap pre} {p : PState} {wi : GImg} {lr' : List (BitVec 64)}
    (h : POK V (W cap pre) p (qw V cap pre x wi)) (hl : lr'.length = 12) :
    POK V (W cap pre) p (qw V cap pre x { wi with lr := lr' }) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2, h3, ⟨h4.lit, hl, h4.areas, h4.sbuf, h4.cap28, h4.xle, h4.ord, h4.lw32, h4.nn0, h4.ib0, h4.bb64, h4.db64, h4.dcap32⟩⟩

theorem pacc_lr_r2 {x : RArgs V cap pre} {B S : BitVec 64} {wi : GImg} {lr' : List (BitVec 64)}
    (h : PAcc V (W cap pre) B S (qw V cap pre x wi)) : PAcc V (W cap pre) B S (qw V cap pre x { wi with lr := lr' }) := h

omit [XHost] in
/-- A payload with kind code 0 is the absent one. -/
theorem pl_absent_r2 {pl : LinePayload} (h : plCode pl = 0) : pl = .absent := by
  cases pl with
  | absent => rfl
  | header => simp [plCode] at h
  | name r => cases r <;> simp [plCode] at h
  | level r => cases r <;> simp [plCode] at h
  | expr r => cases r <;> simp [plCode] at h
  | decl d => cases d <;> simp [plCode] at h

/-- **`PayPre` after `pg_line__payload`'s store of the key's code into LREC word 0.** -/
theorem paypre_mk_r2 {dc : Nat} {x : RArgs V cap pre} {t s1 : MachineData} {g : LS} {r cv : Nat}
    {w0 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 : BitVec 64}
    (hF : FRegs V cap pre dc x t s1) (hLI : LInv V cap pre x t.regs.r15.toBitVec t.regs.r14.toBitVec g)
    (hR12 : R12 V cap pre x g s1) (hpl : g.pl = .absent)
    (hlr : g.wi.lr = [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11])
    (hw2 : ∀ j, 2 ≤ j → j < 12 → wd g.wi.lr j = 0#64) (hw0 : w0.toNat = keyCode r)
    (hr26 : r < 27) (hLM : LMem x.L g.kvs (keySpell r) cv) (hcv : g.c < cv) (hAt : At x.L cv)
    (hdi : s1.regs.rdi.toBitVec = x.base + BitVec.ofNat 64 cv)
    (hbx : s1.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 cv)
    (hbp : s1.regs.rbp.toBitVec = PgTables.keysAddr + BitVec.ofNat 64 (32 * r)) :
    PayPre V cap pre dc x t ⟨g.c, g.kvs, g.idx, g.pl,
      { g.wi with lr := [w0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11] }, g.s16, g.s24⟩ r cv s1 := by
  obtain ⟨hok, hacc, hdec, hidx, hgc, hgnl⟩ := hLI
  refine ⟨hF, ⟨pok_lr_r2 hok rfl, pacc_lr_r2 hacc, hdec, ?_, hgc, hgnl⟩, hR12, hpl, hw0, ?_, hr26, hLM, hcv, hAt,
    hdi, hbx, hbp⟩
  · refine ⟨fun h1 h2 => ?_, fun h1 => ?_⟩
    · have := hidx.1 h1 h2
      rw [hlr] at this
      exact this
    · have := hidx.2 h1
      rw [hlr] at this
      exact this
  · intro j hj2 hj12
    have := hw2 j hj2 hj12
    rw [hlr] at this
    rcases j with _ | _ | j
    · omega
    · omega
    · exact this

omit [XHost] in
/-- LREC word 0 empty: the payload is absent and its words 2-11 are 0. -/
theorem pl0_r2 {base : BitVec 64} {L : List (BitVec 8)} {wi : GImg} {lr : List (BitVec 64)} {pl : LinePayload}
    {l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 : BitVec 64}
    (h : PlAt base L wi lr pl) (hlr : lr = [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11]) (h0 : l0 = 0#64) :
    pl = .absent ∧ ∀ j, 2 ≤ j → j < 12 → wd lr j = 0#64 := by
  have hc := plAt_code_pj h
  rw [hlr, h0] at hc
  have hpl : pl = .absent := pl_absent_r2 (by rw [← hc]; rfl)
  subst hpl
  exact ⟨rfl, h.2⟩

/-- The measure falls from `payload` to a value region at the same cursor. -/
theorem pm_pay_r2 {x : RArgs V cap pre} {cv : Nat} : pm V cap pre x cv 56 < pm V cap pre x cv 58 := by
  unfold pm
  exact Nat.add_lt_add_left (by decide) _

theorem r_strv' {k : Nat} (hk : XInfixAt tail k) (room : Room) (dc : Nat)
    (hstr : PsStrC16.psStrC.Meets dc (Kraken.Labels.label! "ps_str"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (r cv : Nat) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.strv g r cv) := by
  xenter hk
  obtain ⟨⟨hF, hLI, hR12, hpl, hw0, hw2, hr26, hLM, hcv, hAt, hdi, hbx, hbp⟩, ha6⟩ := hpre
  have hF0 := hF
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hF0
  have hLI0 := hLI
  obtain ⟨⟨himg, hVok, hD, hLOK⟩, ⟨hSA, hVA, hIA, ⟨hDA, hLAcc⟩, -⟩, hdec, hidx, hgc, hgnl⟩ := hLI0
  have hcvL : cv < x.L.length := hAt.1
  have hL64 : x.L.length < 2 ^ 64 := hLA.2
  have hlr12 : g.wi.lr.length = 12 := hLOK.lr
  have hstrL := strL_r2 hstr
  refine wpS_rd_r2 (a := x.base) (L := x.L) cv .W8 (addr := s.regs.rdi.toBitVec)
    (by simp only [FMem]; xent) (by simp only [Width.bytes]; omega) hdi (fun r0 => ?_)
  have hrd : RdOK s.regs.rdi.toBitVec 1 := by rw [hdi]; exact hrL.sub cv 1 (by omega)
  xrun hk
  · xend
    simp only [FMem] at hm
    exact give_r2' h14 h15 hdf hkept (by have h1 := give_mem_r2 hm; xdrop_r2 h1)
  rename_i hq
  have hq' : x.L[cv]? = some 0x22#8 := byte_eq_r2 hcvL hq
  have hnl1 : 0x0A#8 ∉ x.L.take (cv + 1) := nolf_succ_pj hAt.2.1 hq' (by decide)
  simp only [FMem, PCells, qw, wcells_r2, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def]
  rw [lrecS_r2 _ _ hlr12, ← h14, ← h15, lend_split_r2 x.base x.L (j := cv + 1) (by omega)]
  xcallHe hstrL with (⟨x.base + BitVec.ofNat 64 (cv + 1), x.L.drop (cv + 1), s.regs.r14.toBitVec + 1296#64,
    wd g.wi.lr 2, wd g.wi.lr 3, s.regs.r14.toBitVec, g.wi.sbase, g.wi.sbuf, cap⟩ : PsStrC16.StrArgs) (frame := fr1)
  case hd => omega
  case hmem =>
    simp only [strLC_r2, lendC, strOwn_r2, strQ_r2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
      pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨?_, rfl, rfl, ObjList.lineInv_drop ⟨by obtain ⟨⟨e, he, hlen⟩, h64⟩ := hLA; exact ⟨e, he, by omega⟩, hL64⟩
      hnl1, hLOK.sbuf, hLOK.cap28⟩
    show s.regs.rdi.toBitVec + 1#64 = _
    rw [hdi, addr_one_r2]
  case hacc =>
    have hW := hLAcc.1
    rw [← h14] at hW
    refine ⟨?_, hLAcc.2.2.2.2.2.2, ?_, ?_, hLAcc.2.2.1, ?_⟩
    · rw [List.length_drop]; exact hrL.sub (cv + 1) (x.L.length - (cv + 1)) (by omega)
    · exact RdOK.of_wr (hW.sub 1616 8 (by omega))
    · exact hW.sub 1296 16 (by omega)
    · exact RdOK.of_wr (hW.sub 2176 8 (by omega))
  case hstk => exact stk_call_r2 hsp hstk
  case hend =>
    intro ra' a' s' hends hm'
    repeat (replace hm' := any_absorb_r2 hm')
    simp only [strLC_r2, lendC, PsStrC16.psStrC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hends
    have hg : GiveUpAt s a' s' := by
      obtain ⟨g1, g2, g3, g4, g5⟩ := hends
      exact ⟨g1, g2, g3, g4, g5⟩
    exact Runs.done (Or.inl (gend_r2' h14 h15 hkept hg hm'))
  case hret =>
    intro s' hres
    simp only [strLC_r2, lendC, strQ'_r2]
    refine wpS_open2o_r2 (fun ptr buf' hsr => ?_)
    obtain ⟨n, str, hdx, hax, hn0, hnL, hnl2, hps, hpv, hsat⟩ :=
      str_step_r2 (wi := strImg_r2 g.wi ptr s'.regs.rax.toBitVec buf') rfl rfl hcvL hq' hAt.2.1 hsr rfl rfl
    have hax2 : s'.regs.rax.toBitVec = BitVec.ofNat 64 str.utf8ByteSize := hax
    have hdx2 : s'.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (cv + 1) + BitVec.ofNat 64 n := hdx
    have hsb' : buf'.length = cap := by
      obtain ⟨n', str', -, hwh⟩ := hsr
      rcases hwh with ⟨-, hb, -⟩ | ⟨-, hb, -⟩
      · rw [hb]; exact hLOK.sbuf
      · exact hb
    have hsz := strAt_size_r2 hsat hL64 hsb' hLOK.cap28
    have hcL : cv + 1 + n < x.L.length := lt_of_nolf_r2 hLA hnl2
    have h16 : keyCode r = 16 := (line_strval_pk hr26 ha6 str g.idx).2
    xrun hk
    xcut (.rdx ⟨cv + 1 + n, g.kvs ++ [(keySpell r, .str str)], g.idx, .expr (.strVal str),
      strImg_r2 g.wi ptr s'.regs.rax.toBitVec buf', g.s16, g.s24⟩)
    · refine ⟨⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩, ?_, ?_, hR12⟩, ?_, ?_⟩
      · refine linv_mk_r2 _ _ _ _ _ _ hLI rfl ⟨hLOK.lit, rfl, hLOK.areas, hsb', hLOK.cap28, hLOK.xle, hLOK.ord, hLOK.lw32, hLOK.nn0, hLOK.ib0, hLOK.bb64, hLOK.db64,
            hLOK.dcap32⟩
          hLAcc ?_ ?_ hcL hnl2
        · exact hdec.snoc hpl (fun j => (line_strval_pk hr26 ha6 str j).1) rfl
        · exact ⟨fun h1 _ => hidx.1 h1 (by rw [hpl]; decide), fun h1 => hidx.2 h1⟩
      · refine ⟨?_, ?_, hsat⟩
        · show (wd g.wi.lr 0).toNat = 16
          rw [← h16]; exact hw0
        · show (s'.regs.rax.toBitVec).toNat = _
          rw [hax2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz]
      · exact hLM (.str str) (cv + 1 + n) (by omega) (by omega) hnl2 hpv
      · show s'.regs.rdx.toBitVec = _
        rw [hdx2, addr_add_r2]
    · simp only [FMem, PCells, qw, wcells_r2, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin.strImg_r2, set23_r2,
        pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd, LImg.xcap]
      simp only [strOwn_r2, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc,
        BitVec.reduceAdd, Reg64s.get64, afterCall, LImg.xcap] at hm
      rw [lend_split_r2 x.base x.L (j := cv + 1) (by omega), ← h14, ← h15]
      xsep hm
    · exact pm_lt_r2 (by omega) (by omega) (by decide)

theorem r_payload' {k : Nat} (hk : XInfixAt tail k) (room : Room) (dc : Nat)
    (hmeta : PgMeta.metaC.Meets dc (Kraken.Labels.label! "pg_meta"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (r cv : Nat) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.payload g r cv) := by
  xenter hk
  obtain ⟨⟨hF, hLI, hPl, hR12⟩, hr26, ha1, hLM, hcv, hAt, hax, hcx, hbx, hbp⟩ := hpre
  have hF0 := hF
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hF0
  have hLI0 := hLI
  obtain ⟨⟨himg, hVok, hD, hLOK⟩, ⟨hSA, hVA, hIA, ⟨hDA, hLAcc⟩, -⟩, hdec, hidx, hgc, hgnl⟩ := hLI0
  have hcvL : cv < x.L.length := hAt.1
  have hL64 : x.L.length < 2 ^ 64 := hLA.2
  have hlok : LOKc cap x.p g.wi := hLOK
  have hwS : WrOK (s.regs.r14.toBitVec + 1280#64) 96 := by
    rw [h14]; exact hLAcc.1.sub 1280 96 (by omega)
  have hlr12 : g.wi.lr.length = 12 := hLOK.lr
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, hlr⟩ := len12_r2 hlr12
  have hka := keyAct_lt_r2 r
  have hw0 : (s.regs.rcx.toBitVec).toNat = keyCode r := by
    rw [hcx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := keyCode_lt_r2 r; omega)]
  simp only [FMem, pcells_r2, LCellsC_def, LCells_def]
  rw [lend_split_r2 x.base x.L (j := cv) (by omega), hlr, ← h14]
  simp only [pointsToWords64_cons, pointsToWords64_nil]
  xnormt
  xrun hk
  rw [lrec_cells_r2 s.regs.r14.toBitVec]
  generalize hlq : s.regs.r14.toBitVec + 1280#64 = lq at hwS ⊢
  xrun hk
  · xend
    exact give_r2' h14 h15 hdf hkept (by have h1 := give_mem_r2 hm; xdrop_r2 h1)
  · rename_i h0 hc4
    have hk4 := act_eq_r2 hax hka hc4 (by decide)
    obtain ⟨hpl0, hw2⟩ := pl0_r2 hPl hlr h0
    xcut (.obj ⟨g.c, g.kvs, g.idx, g.pl, { g.wi with lr := [s.regs.rcx.toBitVec, l1, l2, l3, l4, l5, l6, l7, l8, l9,
      l10, l11] }, g.s16, g.s24⟩ r cv)
    · exact ⟨paypre_mk_r2 ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ hLI hR12 hpl0 hlr hw2 hw0 hr26 hLM
        hcv hAt hbx hbx hbp, hk4⟩
    · simp only [FMem, pcells_r2, LCellsC_def, LCells_def, pointsToWords64_cons, pointsToWords64_nil, xcap_lr_r2]
      xnormt
      rw [← h14, lrec_cells_r2, hlq, lend_split_r2 x.base x.L (j := cv) (by omega)]
      xsep hm
    · exact pm_pay_r2
  · rename_i h0 hc4 hc2
    have hk2 := act_eq_r2 hax hka hc2 (by decide)
    obtain ⟨hpl0, hw2⟩ := pl0_r2 hPl hlr h0
    xcut (.nat ⟨g.c, g.kvs, g.idx, g.pl, { g.wi with lr := [s.regs.rcx.toBitVec, l1, l2, l3, l4, l5, l6, l7, l8, l9,
      l10, l11] }, g.s16, g.s24⟩ r cv)
    · exact ⟨paypre_mk_r2 ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ hLI hR12 hpl0 hlr hw2 hw0 hr26 hLM
        hcv hAt hbx hbx hbp, hk2⟩
    · simp only [FMem, pcells_r2, LCellsC_def, LCells_def, pointsToWords64_cons, pointsToWords64_nil, xcap_lr_r2]
      xnormt
      rw [← h14, lrec_cells_r2, hlq, lend_split_r2 x.base x.L (j := cv) (by omega)]
      xsep hm
    · exact pm_pay_r2
  · rename_i h0 hc4 hc2 hc3
    have hk3 := act_eq_r2 hax hka hc3 (by decide)
    obtain ⟨hpl0, hw2⟩ := pl0_r2 hPl hlr h0
    xcut (.pair ⟨g.c, g.kvs, g.idx, g.pl, { g.wi with lr := [s.regs.rcx.toBitVec, l1, l2, l3, l4, l5, l6, l7, l8, l9,
      l10, l11] }, g.s16, g.s24⟩ r cv)
    · exact ⟨paypre_mk_r2 ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ hLI hR12 hpl0 hlr hw2 hw0 hr26 hLM
        hcv hAt hbx hbx hbp, hk3⟩
    · simp only [FMem, pcells_r2, LCellsC_def, LCells_def, pointsToWords64_cons, pointsToWords64_nil, xcap_lr_r2]
      xnormt
      rw [← h14, lrec_cells_r2, hlq, lend_split_r2 x.base x.L (j := cv) (by omega)]
      xsep hm
    · exact pm_pay_r2
  · rename_i h0 hc4 hc2 hc3 hc5
    have hk5 := act_eq_r2 hax hka hc5 (by decide)
    obtain ⟨hpl0, hw2⟩ := pl0_r2 hPl hlr h0
    xcut (.qnat ⟨g.c, g.kvs, g.idx, g.pl, { g.wi with lr := [s.regs.rcx.toBitVec, l1, l2, l3, l4, l5, l6, l7, l8, l9,
      l10, l11] }, g.s16, g.s24⟩ r cv)
    · exact ⟨paypre_mk_r2 ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ hLI hR12 hpl0 hlr hw2 hw0 hr26 hLM
        hcv hAt hbx hbx hbp, hk5⟩
    · simp only [FMem, pcells_r2, LCellsC_def, LCells_def, pointsToWords64_cons, pointsToWords64_nil, xcap_lr_r2]
      xnormt
      rw [← h14, lrec_cells_r2, hlq, lend_split_r2 x.base x.L (j := cv) (by omega)]
      xsep hm
    · exact pm_pay_r2
  · rename_i h0 hc4 hc2 hc3 hc5 hc6
    have hk6 := act_eq_r2 hax hka hc6 (by decide)
    obtain ⟨hpl0, hw2⟩ := pl0_r2 hPl hlr h0
    xcut (.strv ⟨g.c, g.kvs, g.idx, g.pl, { g.wi with lr := [s.regs.rcx.toBitVec, l1, l2, l3, l4, l5, l6, l7, l8, l9,
      l10, l11] }, g.s16, g.s24⟩ r cv)
    · exact ⟨paypre_mk_r2 ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ hLI hR12 hpl0 hlr hw2 hw0 hr26 hLM
        hcv hAt hbx hbx hbp, hk6⟩
    · simp only [FMem, pcells_r2, LCellsC_def, LCells_def, pointsToWords64_cons, pointsToWords64_nil, xcap_lr_r2]
      xnormt
      rw [← h14, lrec_cells_r2, hlq, lend_split_r2 x.base x.L (j := cv) (by omega)]
      xsep hm
    · exact pm_pay_r2
  · rename_i h0 hc4 hc2 hc3 hc5 hc6 hc7
    have hk7 := act_eq_r2 hax hka hc7 (by decide)
    obtain ⟨hpl0, hw2⟩ := pl0_r2 hPl hlr h0
    xcut (.ind ⟨g.c, g.kvs, g.idx, g.pl, { g.wi with lr := [s.regs.rcx.toBitVec, l1, l2, l3, l4, l5, l6, l7, l8, l9,
      l10, l11] }, g.s16, g.s24⟩ r cv)
    · exact ⟨paypre_mk_r2 ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ hLI hR12 hpl0 hlr hw2 hw0 hr26 hLM
        hcv hAt hbx hbx hbp, hk7⟩
    · simp only [FMem, pcells_r2, LCellsC_def, LCells_def, pointsToWords64_cons, pointsToWords64_nil, xcap_lr_r2]
      xnormt
      rw [← h14, lrec_cells_r2, hlq, lend_split_r2 x.base x.L (j := cv) (by omega)]
      xsep hm
    · exact pm_pay_r2
  · rename_i h0 hc4 hc2 hc3 hc5 hc6 hc7 hc9
    have hk9 := act_eq_r2 hax hka hc9 (by decide)
    obtain ⟨hpl0, hw2⟩ := pl0_r2 hPl hlr h0
    xcut (.bytev ⟨g.c, g.kvs, g.idx, g.pl, { g.wi with lr := [s.regs.rcx.toBitVec, l1, l2, l3, l4, l5, l6, l7, l8, l9,
      l10, l11] }, g.s16, g.s24⟩ r cv)
    · exact ⟨paypre_mk_r2 ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ hLI hR12 hpl0 hlr hw2 hw0 hr26 hLM
        hcv hAt hbx hbx hbp, hk9⟩
    · simp only [FMem, pcells_r2, LCellsC_def, LCells_def, pointsToWords64_cons, pointsToWords64_nil, xcap_lr_r2]
      xnormt
      rw [← h14, lrec_cells_r2, hlq, lend_split_r2 x.base x.L (j := cv) (by omega)]
      xsep hm
    · exact pm_pay_r2
  · rename_i h0 hc4 hc2 hc3 hc5 hc6 hc7 hc9
    have hk8 : keyAct r = 8 := by
      have h18 := keyAct_pk hr26
      have n4 := act_ne_r2 hax hka hc4
      have n2 := act_ne_r2 hax hka hc2
      have n3 := act_ne_r2 hax hka hc3
      have n5 := act_ne_r2 hax hka hc5
      have n6 := act_ne_r2 hax hka hc6
      have n7 := act_ne_r2 hax hka hc7
      have n9 := act_ne_r2 hax hka hc9
      omega
    obtain ⟨hpl0, hw2⟩ := pl0_r2 hPl hlr h0
    have h23 : keyCode r = 23 := (act8_l_pk r (List.mem_range.mpr hr26) hk8).1
    have hrd : RdOK s.regs.rbx.toBitVec 1 := by rw [hbx]; exact hrL.sub cv 1 (by omega)
    refine wpS_rd_r2 (a := x.base + BitVec.ofNat 64 cv) (L := x.L.drop cv) 0 .W8 (addr := s.regs.rbx.toBitVec)
      (by xent) (by simp only [Width.bytes, List.length_drop]; omega) (by rw [hbx]; simp) (fun r0 => ?_)
    xrun hk
    · xend
      exact give_r2' h14 h15 hdf hkept (by have h1 := give_mem_r2 hm; xdrop_r2 h1)
    xcallHe hmeta with (⟨x.base + BitVec.ofNat 64 cv, x.L.drop cv, s.regs.r14.toBitVec, g.wi.xB, g.wi.xlim⟩ :
      PgMeta.MArgs) (frame := fr1)
    case hd => omega
    case hmem =>
      simp only [PgMeta.metaC, PgMeta.XCells, PgMeta.MArgs.cap, LImg.xcap, callEntry, MachineData.noMem,
        Reg64s.get64, Reg64s.set64]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      exact ⟨hbx, rfl, ObjList.lineInv_drop ⟨by obtain ⟨⟨e, he, hlen⟩, h64⟩ := hLA; exact ⟨e, he, by omega⟩, hL64⟩
        hAt.2.1, hlok.xle⟩
    case hacc =>
      have hW := hLAcc.1
      rw [← h14] at hW
      refine ⟨?_, RdOK.of_wr (hW.sub 680 16 (by omega)), RdOK.of_wr hLAcc.2.2.2.1, hLAcc.2.2.2.1⟩
      rw [List.length_drop]; exact hrL.sub cv (x.L.length - cv) (by omega)
    case hstk => exact stk_call_r2 hsp hstk
    case hend =>
      intro ra' a' s' hends hm'
      repeat (replace hm' := any_absorb_r2 hm')
      simp only [PgMeta.metaC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hends
      have hg : GiveUpAt s a' s' := by
        obtain ⟨g1, g2, g3, g4, g5⟩ := hends
        exact ⟨g1, g2, g3, g4, g5⟩
      exact Runs.done (Or.inl (gend_r2' h14 h15 hkept hg hm'))
    case hret =>
      intro s' hres
      obtain ⟨n, kvs', hdx, hnL, hnl, hpv⟩ := hres
      obtain ⟨hn0, hcn, hnl2, hpv2⟩ := meta_step_r2 (Nat.le_of_lt hcvL) hAt.2.1 hnL hnl hpv
      have hdx2 : s'.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 cv + BitVec.ofNat 64 n := hdx
      simp only [PgMeta.metaC]
      xrun hk
      xcut (.rdx ⟨cv + n, g.kvs ++ [(keySpell r, .obj kvs')], g.idx, .header,
        { g.wi with lr := [s.regs.rcx.toBitVec, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11] }, g.s16, g.s24⟩)
      · refine ⟨⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩, ?_, ?_, hR12⟩, ?_, ?_⟩
        · refine linv_mk_r2 _ _ _ _ _ _ hLI rfl
            ⟨hlok.lit, rfl, hlok.areas, hlok.sbuf, hlok.cap28, hlok.xle, hlok.ord, hlok.lw32, hlok.nn0, hlok.ib0, hlok.bb64, hlok.db64, hlok.dcap32⟩
            hLAcc ?_ ⟨fun h1 _ => ?_, fun h1 => ?_⟩ (lt_of_nolf_r2 hLA hnl2) hnl2
          · exact hdec.snoc hpl0 (fun j => (line_meta_pk hr26 hk8 kvs' j).1) trivial
          · have := hidx.1 h1 (by rw [hpl0]; decide)
            rw [hlr] at this
            exact this
          · have := hidx.2 h1
            rw [hlr] at this
            exact this
        · show (s.regs.rcx.toBitVec).toNat = 23
          rw [hw0, h23]
        · exact hLM (.obj kvs') (cv + n) (by omega) hcn hnl2 hpv2
        · show s'.regs.rdx.toBitVec = _
          rw [hdx2, addr_add_r2]
      · simp only [PgMeta.XCells, PgMeta.MArgs.cap] at hm
        simp only [FMem, pcells_r2, LCellsC_def, LCells_def, pointsToWords64_cons, pointsToWords64_nil, LImg.xcap]
        xnormt
        rw [← h14, lrec_cells_r2, hlq, lend_split_r2 x.base x.L (j := cv) (by omega)]
        xsep hm
      · exact pm_lt_r2 (by omega) (by omega) (by decide)

/-- Region `ind`: `pg_ind` at the value (an inductive's payload by places into the areas and LREC), to `rdx`. -/
theorem r_ind' {k : Nat} (hk : XInfixAt tail k) (room : Room) (dc : Nat)
    (hind : pgIndG.Meets dc (Kraken.Labels.label! "pg_ind"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (r cv : Nat) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.ind g r cv) := by
  xenter hk
  obtain ⟨⟨hF, hLI, hR12, hpl, hw0, hw2, hr26, hLM, hcv, hAt, hdi, hbx, hbp⟩, ha7⟩ := hpre
  have hF0 := hF
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hF0
  have hLI0 := hLI
  obtain ⟨⟨himg, hVok, hD, hLOK⟩, ⟨hSA, hVA, hIA, ⟨hDA, hLAcc⟩, -⟩, hdec, hidx, hgc, hgnl⟩ := hLI0
  have hcvL : cv < x.L.length := hAt.1
  have hL64 : x.L.length < 2 ^ 64 := hLA.2
  have hlr12 : g.wi.lr.length = 12 := hLOK.lr
  have hlok : LOKc cap x.p g.wi := hLOK
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, hlr⟩ := len12_r2 hlr12
  simp only [FMem, pcells_r2, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def]
  rw [lend_split_r2 x.base x.L (j := cv) (by omega), hlr, ← h14, ← h15]
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]
  xrun hk
  xcallHe hind with (⟨⟨x.base + BitVec.ofNat 64 cv, x.L.drop cv, s.regs.r14.toBitVec, g.wi.c,
    [l0, l1, l2, l3, l4, l5, l6, l7]⟩, g.wi.ids⟩ : IndGA) (frame := fr1)
  case hd => omega
  case hmem =>
    simp only [pgIndG, PgInd.pgIndC, PgInd.BaseCells_def, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨⟨hdi, ObjList.lineInv_drop ⟨by obtain ⟨⟨e, he, hlen⟩, h64⟩ := hLA; exact ⟨e, he, by omega⟩, hL64⟩
      hAt.2.1, rfl, hlok.areas.1.2, hlok.areas.2.1.2, hlok.areas.2.2.2, rfl⟩, himg.2, LineIn.drop (KeepG.has hLI.2.2.2.2.2.2) (Nat.le_of_lt hcvL)⟩
  case hacc =>
    have hW := hLAcc.1
    rw [← h14] at hW
    have hOA := hLAcc.2.1
    rw [← h14] at hOA
    refine ⟨⟨?_, hOA, RdOK.of_wr (hW.sub 752 8 (by omega)), RdOK.of_wr (hW.sub 776 8 (by omega)),
      RdOK.of_wr (hW.sub 800 8 (by omega)), hW.sub 1280 64 (by omega)⟩, hIA.2.1, hW, hIA.2.2⟩
    rw [List.length_drop]; exact hrL.sub cv (x.L.length - cv) (by omega)
  case hstk => exact stk_call_r2 hsp hstk
  case hend =>
    intro ra' a' s' hends hm'
    repeat (replace hm' := any_absorb_r2 hm')
    simp only [pgIndG, PgInd.pgIndC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hends
    have hg : GiveUpAt s a' s' := by
      obtain ⟨g1, g2, g3, g4, g5⟩ := hends
      exact ⟨g1, g2, g3, g4, g5⟩
    exact Runs.done (Or.inl (gend_r2' h14 h15 hkept hg hm'))
  case hret =>
    intro s' hres
    simp only [pgIndG]
    refine wpS_open1_r2 (fun c' hir => ?_)
    obtain ⟨q, v, dN, d, hdx, hqL, hnlq, hpv, hdv, hsp1, hlrec, hkeep, hcok, hapart⟩ := hir
    obtain ⟨hq0, hqL', hnl2, hpv2⟩ := ind_step_r2 hAt hqL hnlq hpv
    have hlrec0 := hlrec
    rw [Obj.IndLRec_def] at hlrec0
    obtain ⟨ts, cs, rs, hdeq, -⟩ := hlrec0
    subst hdeq
    have hdx2 : s'.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 cv + BitVec.ofNat 64 q := hdx
    have hLAb : c'.LA.b = g.wi.c.LA.b := hkeep.2.1.1
    have hIAb : c'.IA.b = g.wi.c.IA.b := hkeep.2.2.1.1
    have hRAb : c'.RA.b = g.wi.c.RA.b := hkeep.2.2.2.1.1
    have hLAW : c'.LA.W.length = g.wi.c.LA.W.length := hkeep.2.1.2.1
    have hcL : cv + q < x.L.length := lt_of_nolf_r2 hLA hnl2
    have htk : ((PgInd.lrecOf c'.IA.W ++ [l8, l9, l10, l11]).set 1 0#64).take 8 = PgInd.lrecOf c'.IA.W := rfl
    have hfu := Obj.Cells.Keep.fuel_le hkeep
    xrun hk
    xcut (.rdx ⟨cv + q, g.kvs ++ [(keySpell r, v)], g.idx, .decl (.ind ts cs rs),
      { g.wi with c := c', lr := PgInd.lrecOf c'.IA.W ++ [l8, l9, l10, l11] }, g.s16, g.s24⟩)
    · refine ⟨⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩, ?_, ?_, hR12⟩, ?_, ?_⟩
      · refine linv_mk_r2 _ _ _ _ _ _ hLI rfl
          ⟨hlok.lit, rfl, hcok, hlok.sbuf, hlok.cap28, hlok.xle, hlok.ord, by rw [hLAW]; exact hlok.lw32, hlok.nn0,
            by rw [hIAb]; exact hlok.ib0, hlok.bb64, hlok.db64, hlok.dcap32⟩
          ⟨hLAcc.1, objAcc_keep_r2 hLAcc.2.1 hkeep, hLAcc.2.2.1, hLAcc.2.2.2.1, hLAcc.2.2.2.2.1,
            hLAcc.2.2.2.2.2.1, hLAcc.2.2.2.2.2.2⟩ ?_ ?_ hcL hnl2
          (hk := ⟨⟨hkeep.1, rfl, hfu⟩, rfl, rfl, rfl, rfl⟩)
        · exact hdec.snoc hpl (fun j => (line_ind_pk hr26 ha7 hdv j).1) hsp1
        · exact ⟨fun _ h => (h rfl).elim, fun _ => rfl⟩
      · refine ⟨rfl, rfl, ?_, ?_⟩
        · show Obj.IndLRec (((PgInd.lrecOf c'.IA.W ++ [l8, l9, l10, l11]).set 1 0#64).take 8) c' _
          rw [htk]; exact hlrec
        · show Obj.IndApartAt (((PgInd.lrecOf c'.IA.W ++ [l8, l9, l10, l11]).set 1 0#64).take 8) c' _
          rw [htk]; exact hapart
      · exact hLM v (cv + q) (by omega) hqL' hnl2 hpv2
      · show s'.regs.rdx.toBitVec = _
        rw [hdx2, addr_add_r2]
    · simp only [FMem, pcells_r2, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def, PgInd.lrecOf, List.cons_append,
        List.nil_append, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc,
        BitVec.reduceAdd, LImg.xcap]
      simp only [PgInd.BaseCells_def, PgInd.lrecOf, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp,
        BitVec.add_assoc, BitVec.reduceAdd, LImg.xcap] at hm
      rw [hLAb, hIAb, hRAb, lend_split_r2 x.base x.L (j := cv) (by omega), ← h14, ← h15]
      xsep hm
    · exact pm_lt_r2 (by omega) (by omega) (by decide)

end ConLecheX86.F2.Prove.F1.Gap.PgL
