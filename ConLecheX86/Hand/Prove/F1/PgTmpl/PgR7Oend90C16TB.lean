import ConLecheX86.Hand.Prove.F1.PgTmpl.PgCutsC16B
import ConLecheX86.Prove.F1.SkipWs
import ConLecheX86.Prove.F1.PsStr
import ConLecheX86.Prove.F1.PsStrC16
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.F1.PgObj
import X86WP.Heap.LendContract
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgCutsC16TB
import ConLecheX86.F2.Prove.F10.PartTwinC
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.FrViewC16
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.Prove.F1.PgTmplCode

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

open ConLecheX86.Prove.F1.PgLine hiding W qw K pm FRegs FMem LInv R12 LAll PayPre OBase OVal LDone Cut cuts

namespace ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC LKeepCB.toC lineFcB lineFcB_ro lineFcB_cells lineFcB_ok lineFcB_acc lineFcB_keep)  
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LOKc.toLOK LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)

variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

omit [XHost] in
theorem wd_set_ne_w90 (l : List (BitVec 64)) {i w : Nat} (v : BitVec 64) (h : i ≠ w) :
    wd (l.set w v) i = wd l i := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

omit [XHost] in
/-- No LF among the first `e` bytes of a line: `e` is before its end. -/
theorem lt_of_nolf_w90 {L : List (BitVec 8)} {e : Nat} (hL : LineAt L) (he : e ≤ L.length)
    (hnl : 0x0A#8 ∉ L.take e) : e < L.length := by
  rcases Nat.lt_or_ge e L.length with h | h
  · exact h
  · exfalso
    obtain ⟨⟨eL, heL, -⟩, -⟩ := hL
    apply hnl
    rw [List.take_of_length_le h]
    exact List.mem_of_getElem? heL

/-- A load from read-only bytes inside the memory assertion of a WP goal. -/
theorem wpS_rd_w90 {pr : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M F : SepProp} {a addr : BitVec 64} {L : List (BitVec 8)} (o : Nat) (w : Width)
    (hM : M ⊢ (a ↦ᵣ L) ∗ F) (hb : o + w.bytes ≤ L.length) (haddr : addr = a + BitVec.ofNat 64 o)
    (h : X86WP.MemRd (Satisfies M) addr w (wordOfBytes w ((L.drop o).take w.bytes)) →
      wpS pr Q E s (Satisfies M)) :
    wpS pr Q E s (Satisfies M) := h (rd_at o w hM hb haddr)

theorem pm_lt_w90 {x : RArgs V cap pre} {a b r1 r2 : Nat} (hab : a < b) (hb : b ≤ x.L.length)
    (hr : r1 < 2 ^ 29) : pm V cap pre x b r1 < pm V cap pre x a r2 := by
  unfold pm K
  have h1 : (x.L.length + 1 - b) + 1 ≤ x.L.length + 1 - a := by omega
  have h2 := Nat.mul_le_mul_right (x.L.length + 2 ^ 29) h1
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

omit [XHost] in
theorem give_mem_w90 {m : DataMem} {A B : SepProp} (hm : m ⊨ A ∗ B) : m ⊨ anyHeap ∗ B :=
  SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

omit [XHost] in
theorem any_absorb_w90 {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

/-- `xdrop_w90 h`: from `h : m ⊨ anyHeap ∗ (A1 ∗ (A2 ∗ ... R))` the goal `m ⊨ anyHeap ∗ R`. -/
syntax "xdrop_w90 " ident : tactic
macro_rules
  | `(tactic| xdrop_w90 $h) => `(tactic| first | exact $h | (have h' := any_absorb_w90 $h; xdrop_w90 h'))

/-- A give-up at `cl_reject` from a cut state of `pg_line`. -/
theorem give_w90' {room : Room} {dc : Nat} {x : RArgs V cap pre} {R : SepProp} {ra : Int64} {t st : MachineData}
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st)
    (hm : st.dmem ⊨ anyHeap ∗ R) :
    (pgLineRT V cap pre room).Outcome (dc + 80) x R ra t ⟨st, Kraken.Labels.label! "cl_reject"⟩ :=
  Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.reject, h14, h15, hdf, hkept⟩, hm⟩

theorem wpS_dreq_w90 {pr : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M F : SepProp} {kk : Nat} (hM : M ⊢ PgTables.TabImg ∗ F) (hk : IsObjKind kk)
    {addr : BitVec 64} (haddr : addr = PgTables.descAddr + BitVec.ofNat 64 (kdesc kk + 4))
    (h : MemRd (Satisfies M) addr .W32 (BitVec.ofNat 32 (dreq kk)) → wpS pr Q E s (Satisfies M)) :
    wpS pr Q E s (Satisfies M) := by
  apply h; rw [haddr]; exact (desc_rd_pk hM hk).2.1

omit [XHost] in
theorem and2_w90 (n : Nat) : n &&& 2 = 0 ↔ n.testBit 1 = false := by
  constructor
  · intro h
    have e := Nat.testBit_and n 2 1
    rw [h, Nat.zero_testBit] at e
    have h2 : (2 : Nat).testBit 1 = true := by decide
    rw [h2, Bool.and_true] at e
    exact e.symm
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.zero_testBit, show (2 : Nat) = 2 ^ 1 by rfl, Nat.testBit_two_pow]
    by_cases hi : 1 = i
    · subst hi; rw [h]; rfl
    · simp [hi]

omit [XHost] in
theorem bv_and_w90 {seen d : Nat} (hs : seen < 2 ^ 32) (hd : d < 2 ^ 32) :
    ((BitVec.ofNat 64 seen).setWidth 32 &&& BitVec.ofNat 32 d).toNat = seen &&& d := by
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : seen < 2 ^ 64), Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hd]

omit [XHost] in
/-- A line member whose value is an object of kind `keyCode r` that decodes to `pl'`. -/
theorem dlm_obj_w90 {r kk : Nat} (hr : r < 27) (ha : keyAct r = 4) (hc : keyCode r = kk)
    {okvs : List (String × Json)} {pl' : LinePayload} {idx : Option (IdxKey × Nat)}
    (h : decodeObject (okind kk).fields (okind kk).req (okind kk).init (okind kk).pay (.obj okvs) = .ok pl') :
    decodeLineMember (keySpell r) (.obj okvs) idx .absent = .ok (idx, pl') := by
  subst hc; exact (line_obj_pk hr ha).2.2 _ _ _ h

theorem pcells_qw_w90 (x : RArgs V cap pre) (B S : BitVec 64) (wi : LImg) :
    PCells V (W cap pre) B S (qw V cap pre x wi) =
      ((StoreCells2 B S x.q.img ∗ (V.cells S x.q.vi ∗ IdCells S x.q.ids)) ∗
        (ConLecheX86.Prove.F1.Decl.DeclCells S wi.d ∗ LCellsC cap S wi)) := rfl

/-- **LInv after the payload object's close**: the line one member further (the object key and its value), the
payload decoded, LREC's words changed but its length and word 1 kept. -/
theorem linv_close_w90 {x : RArgs V cap pre} {B S : BitVec 64} {g : LS} (h : LInv V cap pre x B S g)
    (hpl : g.pl = .absent) {k : String} {v : Json} {pl' : LinePayload}
    (hd : decodeLineMember k v g.idx .absent = .ok (g.idx, pl'))
    {lr' : List (BitVec 64)} (hlen : lr'.length = g.wi.lr.length) (h1 : wd lr' 1 = wd g.wi.lr 1)
    {c' : Nat} (hc : c' < x.L.length) (hnl : 0x0A#8 ∉ x.L.take c') :
    LInv V cap pre x B S
      { g with c := c', kvs := g.kvs ++ [(k, v)], pl := pl', wi := { g.wi with lr := lr' } } := by
  obtain ⟨⟨hi, hv, hdd, hl⟩, hacc, hdec, hidx, -, -, hkp⟩ := h
  refine ⟨⟨hi, hv, hdd, { hl with lr := hlen.trans hl.lr }⟩, hacc, ?_, ⟨?_, ?_⟩, hc, hnl, hkp⟩
  · show decodeLineMembers (g.kvs ++ [(k, v)]) none .absent = .ok (g.idx, pl')
    rw [dlm_append_pj, hdec, hpl]; exact hd
  · intro a _
    show (wd lr' 1).toNat = _
    rw [h1]; exact hidx.1 a (by rw [hpl]; decide)
  · intro a; show wd lr' 1 = _; rw [h1]; exact hidx.2 a

omit [XHost] in
/-- The required mask test of `pg_line__oend` (`andl`, `cmpl` on r13d and the descriptor's word 1), in `Nat`. -/
theorem req_of_w90 {seen d : Nat} {r13 : BitVec 64} (h13 : r13 = BitVec.ofNat 64 seen) (hs : seen < 2 ^ 32)
    (hd : d < 2 ^ 32) (h : BitVec.setWidth 32 r13 &&& BitVec.ofNat 32 d = BitVec.ofNat 32 d) :
    seen &&& d = d := by
  have := congrArg BitVec.toNat h
  rw [h13, bv_and_w90 hs hd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd] at this
  exact this

omit [XHost] in
/-- The hints bit test (`testl $2, %r13d`), in `Nat`. -/
theorem bit1_of_w90 {seen : Nat} {r13 : BitVec 64} (h13 : r13 = BitVec.ofNat 64 seen) (hs : seen < 2 ^ 32) :
    (BitVec.setWidth 32 r13 &&& 2#32 = 0#32) ↔ seen.testBit 1 = false := by
  rw [← and2_w90, h13]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [show (2#32 : BitVec 32) = BitVec.ofNat 32 2 from rfl, bv_and_w90 hs (by decide)] at this
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [show (2#32 : BitVec 32) = BitVec.ofNat 32 2 from rfl, bv_and_w90 hs (by decide), h]
    rfl

omit [XHost] in
theorem byte_at_w90 {L : List (BitVec 8)} {o : Nat} (h : o < L.length) :
    wordOfBytes .W8 ((L.drop o).take 1) = L[o] := by
  rw [take1_of_lt h]
  exact BitVec.eq_of_toNat_eq (wob8_toNat _)

/-- Region `oend`: `}`, every required row seen; the payload stands (`PlAt`), to `after` (for `def` without a
`hints` row: the default hints word 2 first) or to `redo` (`def` with a `hints` row). -/
theorem r_oend' {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.tail k) (room : Room) (dc : Nat)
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
  have hS : WrOK t.regs.r14.toBitVec 4096 := hli.2.1.2.2.2.2.1
  have hLAcc : LAccC cap t.regs.r14.toBitVec g.wi := hli.2.1.2.2.2.2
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
    obtain ⟨hdo, hplat⟩ := oenc_close_po hok hk18 henc hdm hlt hreq h0
    have hd := dlm_obj_w90 (idx := g.idx) hr26 hact hcode hdo
    xcut (.after ⟨c2 + 1, g.kvs ++ [(keySpell o.r, .obj o.okvs)], g.idx, (okind o.k).pay o.st, g.wi, g.s16, g.s24⟩)
    · exact ⟨⟨hfr, linv_close_w90 hli hpl hd rfl rfl hc21 hnl', hplat, h12⟩, hka, hrbx⟩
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
    obtain ⟨hdo, h4, hb4, hv4, cvF2, v, hh', str, hpay, hget4, -, hcv, h6, h7, h8⟩ :=
      oenc_close_redo_po henc hdm hlt hreq h0 hh
    obtain ⟨sb, str', rest, hs24, hget', hsb, hnlsb, hpsr⟩ := hsrc 4 h4 hb4 hv4
    obtain rfl : str = str' := by have := hget4.symm.trans hget'; injection this
    have hd := dlm_obj_w90 (idx := g.idx) hr26 hact hcode hdo
    xcut (.redo ⟨c2 + 1, g.kvs ++ [(keySpell orr, .obj okvs)], g.idx, (okind 18).pay st, g.wi, g.s16, g.s24⟩ str)
    · exact ⟨hfr, linv_close_w90 hli hpl hd rfl rfl hc21 hnl', h12, hka, hrbx, hlq.symm,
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
    obtain ⟨hdo, hplat⟩ := oenc_close_def_po henc hdm hlt hreq h0 hl12 hh
    have hd := dlm_obj_w90 (idx := g.idx) hr26 hact hcode hdo
    xcut (.after ⟨c2 + 1, g.kvs ++ [(keySpell orr, .obj okvs)], g.idx, (okind 18).pay st,
      { g.wi with lr := g.wi.lr.set 7 2#64 }, g.s16, g.s24⟩)
    · exact ⟨⟨hfr, linv_close_w90 hli hpl hd (by simp) (wd_set_ne_w90 _ _ (by decide)) hc21 hnl', hplat, h12⟩,
        hka, hrbx⟩
    · simp only [FMem]; rw [pcells_qw_w90, LCellsC_def, LCells_def, ← h14]; subst hlq; simp only [LImg.xcap] at hm ⊢; xsep hm
    · exact hm42 28 (by decide)

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
