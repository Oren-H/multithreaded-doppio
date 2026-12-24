import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR7Oend90C16TB
import ConLecheX86.F2.Prove.F1.Gap.ObjStep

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

theorem pm_lt_w90 {x : RArgs V cap pre} {a b r1 r2 : Nat} (hab : a < b) (hb : b ≤ x.L.length)
    (hr : r1 < 2 ^ 29) : pm V cap pre x b r1 < pm V cap pre x a r2 := by
  unfold pm K
  have h1 : (x.L.length + 1 - b) + 1 ≤ x.L.length + 1 - a := by omega
  have h2 := Nat.mul_le_mul_right (x.L.length + 2 ^ 29) h1
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

/-- A give-up at `cl_reject` from a cut state of `pg_line`. -/
theorem give_w90' {room : Room} {dc : Nat} {x : RArgs V cap pre} {R : SepProp} {ra : Int64} {t st : MachineData}
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st)
    (hm : st.dmem ⊨ anyHeap ∗ R) :
    (pgLineRT V cap pre room).Outcome (dc + 80) x R ra t ⟨st, Kraken.Labels.label! "cl_reject"⟩ :=
  Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.reject, h14, h15, hdf, hkept⟩, hm⟩

theorem pcells_qw_w90 (x : RArgs V cap pre) (B S : BitVec 64) (wi : GImg) :
    PCells V (W cap pre) B S (qw V cap pre x wi) =
      ((StoreCells2 B S x.q.img ∗ (V.cells S x.q.vi ∗ IdCells S wi.ids)) ∗
        (ConLecheX86.Prove.F1.Decl.DeclCells S wi.d ∗ LCellsC cap S wi)) := rfl

/-- **LInv after the payload object's close**: the line one member further (the object key and its value), the
payload decoded, LREC's words changed but its length and word 1 kept. -/
theorem linv_close_w90 {x : RArgs V cap pre} {B S : BitVec 64} {g : LS} (h : LInv V cap pre x B S g)
    (hpl : g.pl = .absent) {k : String} {v : Json} {pl' plN : LinePayload}
    (hd : ∀ j, decodeLineMember k v j .absent = .ok (j, plN)) (hs : SamePl g.wi.ids plN pl')
    {lr' : List (BitVec 64)} (hlen : lr'.length = g.wi.lr.length) (h1 : wd lr' 1 = wd g.wi.lr 1)
    {c' : Nat} (hc : c' < x.L.length) (hnl : 0x0A#8 ∉ x.L.take c') :
    LInv V cap pre x B S
      { g with c := c', kvs := g.kvs ++ [(k, v)], pl := pl', wi := { g.wi with lr := lr' } } := by
  obtain ⟨⟨hi, hv, hdd, hl⟩, hacc, hdec, hidx, -, -, hkp⟩ := h
  refine ⟨⟨hi, hv, hdd, { hl with lr := hlen.trans hl.lr }⟩, hacc, hdec.snoc hpl hd hs, ⟨?_, ?_⟩, hc, hnl, hkp⟩
  · intro a _
    show (wd lr' 1).toNat = _
    rw [h1]; exact hidx.1 a (by rw [hpl]; decide)
  · intro a; show wd lr' 1 = _; rw [h1]; exact hidx.2 a

/-- Region `oend`: `}`, every required row seen; the payload stands (`PlAt`), to `after` (for `def` without a
`hints` row: the default hints word 2 first) or to `redo` (`def` with a `hints` row). -/
theorem r_oend' {k : Nat} (hk : XInfixAt tail k) (room : Room) (dc : Nat)
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (o : OS) (c2 : Nat) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.oend g o c2) := by
  xenter hk
  obtain ⟨hfr, hli, h12, hob, h13, hca, hws, hcc2, hc2, hnl2, hbx⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hRd, hstk, hdc⟩ := hfr'
  have hob' := hob
  obtain ⟨hpl, hr26, hact, hcode, hok, hlm, hbrace, hatcv, hcvc, hclen, hcnl, h0, henc, hdm, hlt, hsrc, hbp⟩ :=
    hob'
  have hl12 : g.wi.lr.length = 12 := hli.1.2.2.2.lr
  have hS : WrOK t.regs.r14.toBitVec 4096 := hli.2.1.2.2.2.1.2.1
  have hLAcc : LAccC cap t.regs.r14.toBitVec g.wi := hli.2.1.2.2.2.1.2
  have htab := (tab_rdok_pk hLAcc.2.2.2.2.2.1).2
  obtain ⟨hdh1, hn1, hn7, hdh4, hdh5⟩ := desc_hdr_pk hok
  simp only [FMem] at hmem ⊢
  rw [pcells_qw_w90, LCellsC_def, LCells_def] at hmem ⊢
  rw [← h14] at hS ⊢
  refine wpS_rd_w90 (a := x.base) (L := x.L) c2 .W8 (addr := s.regs.rbx.toBitVec)
    (by xent) (by simp only [Width.bytes]; omega) hbx (fun r0 => ?_)
  have hrd0 : RdOK s.regs.rbx.toBitVec 1 := by rw [hbx]; exact hRd.sub c2 1 (by omega)
  have hrd4 : RdOK (s.regs.rbp.toBitVec + 4#64) 4 := by
    rw [hbp, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; exact htab (kdesc o.k + 4) (by omega)
  refine wpS_dreq_w90 (kk := o.k) (by rw [show (W cap pre).ro = LRo from rfl, LRo_def]; xent) hok
    (addr := s.regs.rbp.toBitVec + 4#64) (by rw [hbp, BitVec.add_assoc, BitVec.ofNat_add_ofNat]) (fun rq => ?_)
  have hrd8 : RdOK (s.regs.r14.toBitVec + 1280#64) 8 := RdOK.of_wr (hS.sub 1280 8 (by omega))
  xrun hk
  · xend
    exact give_w90' h14 h15 hdf hkept (by have h1 := give_mem_w90 hm; xdrop_w90 h1)
  · xend
    exact give_w90' h14 h15 hdf hkept (by have h1 := give_mem_w90 hm; xdrop_w90 h1)
  rename_i hcb _ hcm
  have hwr8 : WrOK (s.regs.r14.toBitVec + 1280#64 + 56#64) 8 := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; exact hS.sub 1336 8 (by omega)
  generalize hlq : s.regs.r14.toBitVec + 1280#64 = lq at hrd8 hwr8 ⊢
  have hb7 : x.L[c2]? = some 0x7D#8 := by
    rw [byte_at_w90 (by omega)] at hcb
    rw [List.getElem?_eq_getElem (by omega), hcb]
  have hs32 : o.seen < 2 ^ 32 := Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
  have hreq : o.seen &&& dreq o.k = dreq o.k :=
    req_of_w90 h13 hs32 (by rw [hdh1]; exact UInt32.toNat_lt _) hcm
  have hnl' : 0x0A#8 ∉ x.L.take (c2 + 1) := nolf_succ_pj hnl2 hb7 (by decide)
  have hc21 : c2 + 1 < x.L.length := lt_of_nolf_w90 hLA (by omega) hnl'
  have hpv : parseValue (line (x.L.drop o.cv)) = some (.obj o.okvs, line (x.L.drop (c2 + 1))) :=
    oconta_close_pj hca hws hb7 hnl'
  have hka : LContA x.L (g.kvs ++ [(keySpell o.r, .obj o.okvs)]) (c2 + 1) :=
    hlm (.obj o.okvs) (c2 + 1) (by omega) (by omega) hnl' hpv
  have hrbx : s.regs.rbx.toBitVec + 1#64 = x.base + BitVec.ofNat 64 (c2 + 1) := by
    rw [hbx, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have hm42 : ∀ r, r < 2 ^ 29 → pm V cap pre x (c2 + 1) r < pm V cap pre x c2 42 := fun r hr =>
    pm_lt_w90 (by omega) (by omega) hr
  xrun hk
  ·
    rename_i hne
    have hk18 : o.k ≠ 18 := by
      intro e
      have : g.wi.lr.getD 0 0#64 = 18#64 := by
        apply BitVec.eq_of_toNat_eq; show ConLecheX86.Prove.F1.wn g.wi.lr 0 = _; rw [h0, e]; rfl
      rw [this] at hne; exact absurd hne (by decide)
    obtain ⟨_, hP⟩ := hdm.2
    obtain ⟨-, hplat⟩ := oenc_close_po hok hk18 henc hP hlt hreq h0
    obtain ⟨plN, hdo, hs⟩ := hdm.close hok hlt hreq
    have hd := fun j => dlm_obj_w90 (idx := j) hr26 hact hcode hdo
    xcut (.after ⟨c2 + 1, g.kvs ++ [(keySpell o.r, .obj o.okvs)], g.idx, (okind o.k).pay o.st, g.wi, g.s16, g.s24⟩)
    · exact ⟨⟨hfr, linv_close_w90 hli hpl hd hs rfl rfl hc21 hnl', hplat, h12⟩, hka, hrbx⟩
    · simp only [FMem]; rw [pcells_qw_w90, LCellsC_def, LCells_def, ← h14]; subst hlq; exact hm
    · exact hm42 28 (by decide)
  ·
    rename_i he18 _ hbit
    have hk18 : o.k = 18 := by
      have := congrArg BitVec.toNat he18
      rw [show (g.wi.lr.getD 0 0#64).toNat = ConLecheX86.Prove.F1.wn g.wi.lr 0 from rfl, h0] at this
      exact this
    have hh : o.seen.testBit 1 = true := by
      cases e : o.seen.testBit 1
      · exfalso
        have := (bit1_of_w90 h13 hs32).mpr e
        rw [this] at hbit; exact absurd hbit (by decide)
      · rfl
    obtain ⟨ok, orr, ocv, oc, okvs, seen, st, fresh⟩ := o
    simp only at hk18
    subst hk18
    obtain ⟨_, hP⟩ := hdm.2
    obtain ⟨-, h4, hb4, hv4, cvF2, v, hh', str, hpay, hget4, -, hcv, h6, h7, h8⟩ :=
      oenc_close_redo_po henc hP hlt hreq h0 hh
    obtain ⟨plN, hdo, hs⟩ := hdm.close hok hlt hreq
    obtain ⟨sb, str', rest, hs24, hget', hsb, hnlsb, hpsr⟩ := hsrc 4 h4 hb4 hv4
    obtain rfl : str = str' := by have := hget4.symm.trans hget'; injection this
    have hd := fun j => dlm_obj_w90 (idx := j) hr26 hact hcode hdo
    xcut (.redo ⟨c2 + 1, g.kvs ++ [(keySpell orr, .obj okvs)], g.idx, (okind 18).pay st, g.wi, g.s16, g.s24⟩ str)
    · exact ⟨hfr, linv_close_w90 hli hpl hd hs rfl rfl hc21 hnl', h12, hka, hrbx, hlq.symm,
        ⟨cvF2, v, hh', hpay, h0, hcv, h6, h7, h8⟩, sb, rest, hs24, hsb, hnlsb, hpsr⟩
    · simp only [FMem]; rw [pcells_qw_w90, LCellsC_def, LCells_def, ← h14]; subst hlq; exact hm
    · exact hm42 40 (by decide)
  ·
    rename_i he18 _ hbit
    have hk18 : o.k = 18 := by
      have := congrArg BitVec.toNat he18
      rw [show (g.wi.lr.getD 0 0#64).toNat = ConLecheX86.Prove.F1.wn g.wi.lr 0 from rfl, h0] at this
      exact this
    have hh : o.seen.testBit 1 = false := (bit1_of_w90 h13 hs32).mp hbit
    obtain ⟨ok, orr, ocv, oc, okvs, seen, st, fresh⟩ := o
    simp only at hk18
    subst hk18
    obtain ⟨_, hP⟩ := hdm.2
    obtain ⟨-, hplat⟩ := oenc_close_def_po henc hP hlt hreq h0 hl12 hh
    obtain ⟨plN, hdo, hs⟩ := hdm.close hok hlt hreq
    have hd := fun j => dlm_obj_w90 (idx := j) hr26 hact hcode hdo
    xcut (.after ⟨c2 + 1, g.kvs ++ [(keySpell orr, .obj okvs)], g.idx, (okind 18).pay st,
      { g.wi with lr := g.wi.lr.set 7 2#64 }, g.s16, g.s24⟩)
    · exact ⟨⟨hfr, linv_close_w90 hli hpl hd hs (by simp) (wd_set_ne_w90 _ _ (by decide)) hc21 hnl', hplat, h12⟩,
        hka, hrbx⟩
    · simp only [FMem]; rw [pcells_qw_w90, LCellsC_def, LCells_def, ← h14]; subst hlq; simp only [LImg.xcap] at hm ⊢; xsep hm
    · exact hm42 28 (by decide)

end ConLecheX86.F2.Prove.F1.Gap.PgL
