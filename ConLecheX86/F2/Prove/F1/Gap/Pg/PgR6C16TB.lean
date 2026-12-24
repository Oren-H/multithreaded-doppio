import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR6C16TB
import ConLecheX86.F2.Prove.F1.Gap.PgCuts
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
set_option maxRecDepth 8192
variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

/-- A give-up of a callee called at `s` (`r14`, `r15` there as at the entry `t`): `pg_line`'s end. -/
theorem pg_end_r6' {room : Room} {dc : Nat} {x : RArgs V cap pre} {R : SepProp} {ra : Int64}
    {t s st : MachineData} {a : Int64} (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15)
    (hkept : Kept t s) (hends : GiveUpAt s a st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (pgLineRT V cap pre room).Outcome (dc + 80) x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨hends.1, hends.2.1.trans h14, hends.2.2.1.trans h15, hends.2.2.2.1, Kept.trans' hkept hends.2.2.2.2⟩,
    hm⟩

/-- `pg_line`'s own give-up at `cl_reject`. -/
theorem pg_give_r6' {room : Room} {dc : Nat} {x : RArgs V cap pre} {R : SepProp} {ra : Int64}
    {t st : MachineData} (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false)
    (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (pgLineRT V cap pre room).Outcome (dc + 80) x R ra t ⟨st, Kraken.Labels.label! "cl_reject"⟩ :=
  Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.reject, h14, h15, hdf, hkept⟩, hm⟩

theorem pm_lt_r6 {x : RArgs V cap pre} {a b r1 r2 : Nat} (hab : a < b) (hb : b ≤ x.L.length + 1)
    (hr : r1 < 2 ^ 29 := by lia) : pm V cap pre x b r1 < pm V cap pre x a r2 := by
  simp only [pm, K]
  have h1 : x.L.length + 1 - b + 1 ≤ x.L.length + 1 - a := by lia
  have h2 := Nat.mul_le_mul_right (x.L.length + 2 ^ 29) h1
  rw [Nat.add_mul, Nat.one_mul] at h2
  lia

theorem pm_rk_r6 {x : RArgs V cap pre} {a r1 r2 : Nat} (h : r1 < r2) : pm V cap pre x a r1 < pm V cap pre x a r2 := by
  simp only [pm]; lia

theorem linv_wi_r6 {x : RArgs V cap pre} {B S : BitVec 64} {g : LS} {lr' : List (BitVec 64)}
    {sb' : List (BitVec 8)} (h : LInv V cap pre x B S g) (hl : lr'.length = 12) (hs : sb'.length = cap)
    (h1 : wd lr' 1 = wd g.wi.lr 1) :
    LInv V cap pre x B S { g with wi := { g.wi with lr := lr', sbuf := sb' } } := by
  obtain ⟨⟨hi, hv, hd, hok⟩, hacc, hdec, hw1, hc, hnl, hkp⟩ := h
  exact ⟨⟨hi, hv, hd, { hok with lr := hl, sbuf := hs }⟩, hacc, hdec,
    ⟨fun a b => (wn_congr_r6 h1).trans (hw1.1 a b), fun a => h1.trans (hw1.2 a)⟩, hc, hnl, hkp⟩

theorem obase_sbuf_r6 {x : RArgs V cap pre} {g : LS} {o : OS} {s s' : MachineData} {sb' : List (BitVec 8)}
    (h : OBase V cap pre x g o s) (hns : ∀ j < nrows o.k, drowVk o.k j ≠ 4) (hrbp : s'.regs.rbp = s.regs.rbp) :
    OBase V cap pre x { g with wi := { g.wi with sbuf := sb' } } o s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, oenc_sbuf_r6 h13 hns rfl, h14, h15, h16, hrbp ▸ h17⟩

theorem obase_hints_r6 {x : RArgs V cap pre} {g : LS} {o : OS} {s s' : MachineData} {j e : Nat} {v : Json}
    {hh : HintsRec} {wi' : GImg} {st' : (okind o.k).σ}
    (h : OBase V cap pre x g o s) (hj : j < nrows o.k) (hsj : o.seen.testBit j = false) (hvk : drowVk o.k j = 6)
    (hdm : ObjG wi'.ids o.k (o.okvs ++ [(descSpell o.k j, v)]) (o.seen ||| 2 ^ j) st')
    (hget : (okind o.k).get st' j = .hints hh)
    (hfr : ∀ j' < nrows o.k, j' ≠ j → (okind o.k).get st' j' = (okind o.k).get o.st j')
    (hc : wi'.c = g.wi.c) (hw : ∀ i, i ≠ 7 → i ≠ 8 → wd wi'.lr i = wd g.wi.lr i)
    (h7 : PgLine.wn wi'.lr 7 = hCode hh) (h8 : PgLine.wn wi'.lr 8 = hHeight hh)
    (hce : o.c < e) (he : e < x.L.length) (hnl : 0x0A#8 ∉ x.L.take e) (hrbp : s'.regs.rbp = s.regs.rbp) :
    OBase V cap pre x { g with wi := wi' }
      ⟨o.k, o.r, o.cv, e, o.okvs ++ [(descSpell o.k j, v)], o.seen ||| 2 ^ j, st', false⟩ s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7', h8', h9, -, -, h12, h13, -, h15, h16, h17⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7', h8', (show o.cv < e by lia), he, hnl,
    (wn_congr_r6 (hw 0 (by decide) (by decide))).trans h12,
    oenc_hints_r6 h13 h5 hj hsj hvk hget hfr hc hw h7 h8, hdm, ?_, ?_, hrbp ▸ h17⟩
  · exact Nat.or_lt_two_pow h15 (Nat.pow_lt_pow_right (by decide) hj)
  · intro j' hj' hb hv4
    by_cases hjj : j' = j
    · subst hjj; rw [hvk] at hv4; exact absurd hv4 (by decide)
    · rw [testBit_or_pow_r6] at hb
      simp only [hjj, decide_false, Bool.or_false] at hb
      obtain ⟨sb, str, rest, e1, e2, e3, e4, e5⟩ := h16 j' hj' hb hv4
      exact ⟨sb, str, rest, e1, (hfr j' hj' hjj).trans e2, e3, e4, e5⟩

/-- `oval 5` (`pg_line__obinfo`): a binder info string, checked by `ps_str`, its row on the BINFO table. -/
theorem r_obinfo' {k : Nat} (hk : XInfixAt tail k) (room : Room) (dc : Nat)
    (hstr : PsStrC16.psStrC.Meets dc (Kraken.Labels.label! "ps_str")) (hkey : Key.keyC.Meets dc (Kraken.Labels.label! "pi_key"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (o : OS) (j cv' : Nat) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.oval 5 g o j cv') := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩, hinv, h12, hob, ⟨hj, hsj, hom, hcc, hat, hdi, hsi, hs16⟩,
    hvk, -, -, h13, -⟩ := hpre
  have hcvl : cv' < x.L.length := hat.1
  have hrd : RdOK s.regs.rdi.toBitVec 1 := by
    rw [hdi]; exact hrL.sub cv' 1 (by lia)
  simp only [FMem] at hmem ⊢
  refine wpS_rd_r6 (a := x.base) (L := x.L) cv' .W8 (addr := s.regs.rdi.toBitVec) (by xent)
    (by simp only [Width.bytes]; lia) hdi (fun r0 => ?_)
  xrun hk
  · xend
    exact pg_give_r6' h14 h15 hdf hkept (by r6_drop hm)
  rename_i hq
  have hq' : x.L[cv']? = some 0x22#8 := byte_eq_r6 hcvl hq
  have hnl1 : 0x0A#8 ∉ x.L.take (cv' + 1) := nolf_succ_pj hat.2.1 hq' (by decide)
  have hla : LAccC cap t.regs.r14.toBitVec g.wi := hinv.2.1.2.2.2.1.2
  have hok : LOKc cap x.p g.wi := hinv.1.2.2.2
  have hfw := frame_wr_r6 hsp hstk hdc
  simp only [PCells, Wcells_r6, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def, qw]
  rw [← h14, ← h15]
  refine wpS_slot_r6 (r := s.regs.rsp.toBitVec) (by xent) (fun w0 w1 => ?_)
  xcallHe (lend_str_r6 hstr) with (⟨x.base + BitVec.ofNat 64 (cv' + 1), x.L.drop (cv' + 1), s.regs.rsp.toBitVec, w0, w1,
    s.regs.r14.toBitVec, g.wi.sbase, g.wi.sbuf, cap⟩ : PsStrC16.StrArgs) (frame := F1)
  case hd => lia
  case hmem =>
    simp only [lendC, strOwn_r6, strQ_r6, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [lend_split_r6 x.base x.L (j := cv' + 1) (by lia)]
    refine entails_trans (dup_r6 (D := ((x.base + BitVec.ofNat 64 (cv' + 1)) ↦ᵣ x.L.drop (cv' + 1)) ∗
      (PsStr.clsAddr ↦ᵣ PsStr.clsBytes)) (X := ?dX) ((ROPlain.pointsToBytesRO _ _).sepConj
      (ROPlain.pointsToBytesRO _ _)) ?da ?db) ?dc
    case da => xent
    case db => xent
    case dc => xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨?_, rfl, rfl, lineInv_drop_r6 hLA hnl1, hok.sbuf, hok.cap28⟩
    show s.regs.rdi.toBitVec + 1#64 = _
    rw [hdi, addr_add_r6]
  case hacc =>
    have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hla.1
    refine ⟨?_, hla.2.2.2.2.2.2, ?_, hfw.within (by simp), hla.2.2.1, by have h2176 := hla.rd_strbytes; rw [← h14] at h2176; exact h2176⟩
    · show RdOK (x.base + BitVec.ofNat 64 (cv' + 1)) (x.L.drop (cv' + 1)).length
      rw [List.length_drop]; exact hrL.sub (cv' + 1) _ (by lia)
    · show RdOK (s.regs.r14.toBitVec + 1616#64) 8
      exact RdOK.within_wr hS (by
        rw [show s.regs.r14.toBitVec + 1616#64 - s.regs.r14.toBitVec = 1616#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide)
  case hstk => exact stk_call_r6 hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (pg_end_r6' h14 h15 hkept hends (by r6_drop hm')))
  case hret =>
    intro s2 _
    simp only [lendC, strOwn_r6, strQ'_r6]
    refine wpS_openL_r6 (fun ptr buf' hφ => ?_)
    have hbl : buf'.length = cap := by
      obtain ⟨n, str, -, hwh⟩ := hφ
      rcases hwh with ⟨-, hb, -⟩ | ⟨-, hb, -⟩
      · rw [hb]; exact hok.sbuf
      · exact hb
    xrun hk
    xcallHe hkey with (⟨x.base + BitVec.ofNat 64 cv', x.L.drop cv', PgTables.binfoAddr, PgTables.binfoW, 4⟩ :
      Key.Args) (frame := F2)
    case hd => lia
    case hmem =>
      simp only [Key.keyC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, PgTables.TabImg_def]
      rw [← lend_split_r6 x.base x.L (j := cv' + 1) (by lia), lend_split_r6 x.base x.L (j := cv') (by lia)]
      xent
    case hal => exact hal
    case hdf => rfl
    case hargs =>
      refine ⟨hdi, lineInv_drop_r6 hLA hat.2.1, rfl, rfl, ?_, ?_⟩
      · show (4 : Nat) < 2 ^ 31; decide
      · show 4 * 4 ≤ PgTables.binfoW.length; rw [PgTables.binfoW_length]; decide
    case hacc =>
      refine ⟨?_, ?_⟩
      · show RdOK (x.base + BitVec.ofNat 64 cv') (x.L.drop cv').length
        rw [List.length_drop]; exact hrL.sub cv' _ (by lia)
      · show RdOK PgTables.binfoAddr (8 * PgTables.binfoW.length)
        rw [PgTables.binfoW_length]; exact hla.2.2.2.2.2.1.2.2.1
    case hstk => exact stk_call_r6 hsp hstk hdc
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (pg_end_r6' h14 h15 hkept hends (by r6_drop hm')))
    case hret =>
      intro s3 hres3
      simp only [Key.keyC]
      obtain ⟨n, cs, r, hdx3, hax3, hr4, hn2, hnl, hnlf, hq3, -, hpv, hlet, hl15, hpk⟩ :=
        key_step_pj (L := x.L) (a := cv') rfl (by lia) hat.2.1 hres3
      obtain ⟨b, hb, hbc⟩ := binfo_pk hr4 hlet hl15 hpk
      xrun hk
      xcut (.ostore { g with wi := { g.wi with sbuf := buf' } } o j cv' (cv' + n) (.str (String.ofList cs)) (.binfo b))
      · have hob' := obase_sbuf_r6 (s' := s) (sb' := buf') hob (binfo_nostr_r6 hob.2.2.2.2.1 hj hvk) rfl
        refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩, linv_wi_r6 hinv hok.lr hbl rfl, h12,
          hob', hj, hsj, Or.inr (Or.inr hvk), hom, hcc, hat, hpv, by lia, hnl, hnlf, ⟨.binfo b, ?_, rfl⟩, ?_, ?_, ?_, hs16, h13⟩
        · rw [hvk]; simp [rvOf, Json.binderInfo?, binderInfoOfString_spec, hb]
        · intro n' h'; cases h'
        · show _ = BitVec.ofNat 64 (biCode b); rw [hbc]; exact hax3
        · exact hdx3.trans (addr_add_r6 _ _ _)
      · simp only [Reg64s.get64] at hm
        simp only [FMem, qw, PCells, Wcells_r6, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def,
          PgTables.TabImg_def]
        rw [← h14, ← h15, lend_split_r6 x.base x.L (j := cv') (by lia)]
        refine sat_slotback_r6 (r := s.regs.rsp.toBitVec) (a := ptr) (b := s2.regs.rax.toBitVec) (by xent) ?_ hm
        rw [show (8 : BitVec 64) = 8#64 from rfl]
        simp only [LImg.xcap]
        xent
      · exact pm_lt_r6 (by lia) (by lia)

/-- `oval 6` (`pg_line__ohints`): a hints string (its row on the HSTR table into LREC word 7), or the object. -/
theorem r_ohints' {k : Nat} (hk : XInfixAt tail k) (room : Room) (dc : Nat)
    (hstr : PsStrC16.psStrC.Meets dc (Kraken.Labels.label! "ps_str")) (hkey : Key.keyC.Meets dc (Kraken.Labels.label! "pi_key"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (o : OS) (j cv' : Nat) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.oval 6 g o j cv') := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩, hinv, h12, hob, ⟨hj, hsj, hom, hcc, hat, hdi, hsi, hs16⟩,
    hvk, -, -, h13, -⟩ := hpre
  have hcvl : cv' < x.L.length := hat.1
  have hrd : RdOK s.regs.rdi.toBitVec 1 := by
    rw [hdi]; exact hrL.sub cv' 1 (by lia)
  simp only [FMem] at hmem ⊢
  refine wpS_rd_r6 (a := x.base) (L := x.L) cv' .W8 (addr := s.regs.rdi.toBitVec) (by xent)
    (by simp only [Width.bytes]; lia) hdi (fun r0 => ?_)
  xrun hk
  · xcut (.ohobj g o j cv')
    · exact ⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩, hinv, h12, hob,
        ⟨hj, hsj, hom, hcc, hat, hdi, hsi, hs16⟩, hvk, h13⟩
    · simp only [FMem]; exact hm
    · exact pm_rk_r6 (by decide)
  rename_i hq
  have hq' : x.L[cv']? = some 0x22#8 := byte_eq_r6 hcvl hq
  have hnl1 : 0x0A#8 ∉ x.L.take (cv' + 1) := nolf_succ_pj hat.2.1 hq' (by decide)
  have hla : LAccC cap t.regs.r14.toBitVec g.wi := hinv.2.1.2.2.2.1.2
  have hok : LOKc cap x.p g.wi := hinv.1.2.2.2
  have hfw := frame_wr_r6 hsp hstk hdc
  simp only [PCells, Wcells_r6, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def, qw]
  rw [← h14, ← h15]
  refine wpS_slot_r6 (r := s.regs.rsp.toBitVec) (by xent) (fun w0 w1 => ?_)
  xcallHe (lend_str_r6 hstr) with (⟨x.base + BitVec.ofNat 64 (cv' + 1), x.L.drop (cv' + 1), s.regs.rsp.toBitVec, w0, w1,
    s.regs.r14.toBitVec, g.wi.sbase, g.wi.sbuf, cap⟩ : PsStrC16.StrArgs) (frame := F1)
  case hd => lia
  case hmem =>
    simp only [lendC, strOwn_r6, strQ_r6, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [lend_split_r6 x.base x.L (j := cv' + 1) (by lia)]
    refine entails_trans (dup_r6 (D := ((x.base + BitVec.ofNat 64 (cv' + 1)) ↦ᵣ x.L.drop (cv' + 1)) ∗
      (PsStr.clsAddr ↦ᵣ PsStr.clsBytes)) (X := ?dX) ((ROPlain.pointsToBytesRO _ _).sepConj
      (ROPlain.pointsToBytesRO _ _)) ?da ?db) ?dc
    case da => xent
    case db => xent
    case dc => xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨?_, rfl, rfl, lineInv_drop_r6 hLA hnl1, hok.sbuf, hok.cap28⟩
    show s.regs.rdi.toBitVec + 1#64 = _
    rw [hdi, addr_add_r6]
  case hacc =>
    have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hla.1
    refine ⟨?_, hla.2.2.2.2.2.2, ?_, hfw.within (by simp), hla.2.2.1, by have h2176 := hla.rd_strbytes; rw [← h14] at h2176; exact h2176⟩
    · show RdOK (x.base + BitVec.ofNat 64 (cv' + 1)) (x.L.drop (cv' + 1)).length
      rw [List.length_drop]; exact hrL.sub (cv' + 1) _ (by lia)
    · show RdOK (s.regs.r14.toBitVec + 1616#64) 8
      exact RdOK.within_wr hS (by
        rw [show s.regs.r14.toBitVec + 1616#64 - s.regs.r14.toBitVec = 1616#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide)
  case hstk => exact stk_call_r6 hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (pg_end_r6' h14 h15 hkept hends (by r6_drop hm')))
  case hret =>
    intro s2 _
    simp only [lendC, strOwn_r6, strQ'_r6]
    refine wpS_openL_r6 (fun ptr buf' hφ => ?_)
    have hbl : buf'.length = cap := by
      obtain ⟨n, str, -, hwh⟩ := hφ
      rcases hwh with ⟨-, hb, -⟩ | ⟨-, hb, -⟩
      · rw [hb]; exact hok.sbuf
      · exact hb
    xrun hk
    xcallHe hkey with (⟨x.base + BitVec.ofNat 64 cv', x.L.drop cv', PgTables.hstrAddr, PgTables.hstrW, 2⟩ :
      Key.Args) (frame := F2)
    case hd => lia
    case hmem =>
      simp only [Key.keyC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, PgTables.TabImg_def]
      rw [← lend_split_r6 x.base x.L (j := cv' + 1) (by lia), lend_split_r6 x.base x.L (j := cv') (by lia)]
      xent
    case hal => exact hal
    case hdf => rfl
    case hargs =>
      refine ⟨hdi, lineInv_drop_r6 hLA hat.2.1, rfl, rfl, ?_, ?_⟩
      · show (2 : Nat) < 2 ^ 31; decide
      · show 4 * 2 ≤ PgTables.hstrW.length; rw [PgTables.hstrW_length]; decide
    case hacc =>
      refine ⟨?_, ?_⟩
      · show RdOK (x.base + BitVec.ofNat 64 cv') (x.L.drop cv').length
        rw [List.length_drop]; exact hrL.sub cv' _ (by lia)
      · show RdOK PgTables.hstrAddr (8 * PgTables.hstrW.length)
        rw [PgTables.hstrW_length]; exact hla.2.2.2.2.2.1.2.2.2.1
    case hstk => exact stk_call_r6 hsp hstk hdc
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (pg_end_r6' h14 h15 hkept hends (by r6_drop hm')))
    case hret =>
      intro s3 hres3
      simp only [Key.keyC]
      obtain ⟨n, cs, r, hdx3, hax3, hr4, hn2, hnl, hnlf, hq3, -, hpv, hlet, hl15, hpk⟩ :=
        key_step_pj (L := x.L) (a := cv') rfl (by lia) hat.2.1 hres3
      obtain ⟨hh, hhs, hhc, hhh⟩ := hstr_pk hr4 hlet hl15 hpk
      have hk' : IsObjKind o.k := hob.2.2.2.2.1
      have hrv : rvOf (drowVk o.k j) (.str (String.ofList cs)) = some (.hints hh) := by
        rw [hvk]; simp [rvOf, Json.hints?, hintsOfString_spec, hhs]
      obtain ⟨st', hdm', hget, hfr⟩ := ObjG.step_same hob.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hk' hj hsj hob.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hrv rfl
      obtain ⟨hz7, hz8⟩ := hints_zero_r6 hob.2.2.2.2.2.2.2.2.2.2.2.2.1 hj hsj hvk
      have hlr : g.wi.lr.length = 12 := hok.lr
      have he65 := lf_lt_r6 hLA hnlf
      have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hla.1
      have hW7 : WrOK (s.regs.r14.toBitVec + 1280#64 + 56#64) 8 := hS.within (by
        rw [show s.regs.r14.toBitVec + 1280#64 + 56#64 - s.regs.r14.toBitVec = 1336#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide)
      rw [lrec_mid_r6 (s.regs.r14.toBitVec + 1280#64) g.wi.lr hlr]
      xrun hk
      xcut (.oafter { g with wi := { g.wi with lr := g.wi.lr.set 7 (BitVec.ofNat 64 r), sbuf := buf' } }
        ⟨o.k, o.r, o.cv, cv' + n, o.okvs ++ [(descSpell o.k j, .str (String.ofList cs))], o.seen ||| 2 ^ j, st',
          false⟩)
      · have hw : ∀ i, i ≠ 7 → i ≠ 8 → wd (g.wi.lr.set 7 (BitVec.ofNat 64 r)) i = wd g.wi.lr i :=
          fun i h7 _ => wd_set_ne_r6 h7
        have hw7 : PgLine.wn (g.wi.lr.set 7 (BitVec.ofNat 64 r)) 7 = hCode hh := by
          show (wd (g.wi.lr.set 7 (BitVec.ofNat 64 r)) 7).toNat = _
          have hr2 : r < 2 := hr4
          rw [wd_set_eq_r6 (by lia), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia), hhc]
        have hw8 : PgLine.wn (g.wi.lr.set 7 (BitVec.ofNat 64 r)) 8 = hHeight hh := by
          show (wd (g.wi.lr.set 7 (BitVec.ofNat 64 r)) 8).toNat = _
          rw [wd_set_ne_r6 (by decide), hz8, hhh]; rfl
        have hob' := obase_hints_r6 (s' := s) (e := cv' + n)
          (wi' := { g.wi with lr := g.wi.lr.set 7 (BitVec.ofNat 64 r), sbuf := buf' }) hob hj hsj hvk hdm' hget hfr
          rfl hw hw7 hw8 (by lia) (by lia) hnlf rfl
        refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩,
          linv_wi_r6 hinv (by rw [List.length_set]; exact hlr) hbl (wd_set_ne_r6 (by decide)), h12, hob', h13,
          hom _ _ (by lia) hnl hnlf hpv, ?_⟩
        exact hdx3.trans (addr_add_r6 _ _ _)
      · have hax3' : s3.regs.rax.toBitVec = BitVec.ofNat 64 r := hax3
        simp only [FMem, qw, PCells, Wcells_r6, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def,
          PgTables.TabImg_def, LImg.xcap] at hm ⊢
        rw [← h14, ← h15, lend_split_r6 x.base x.L (j := cv') (by lia), lrec_set1n_r6 _ g.wi.lr hlr, ← hax3']
        refine sat_slotback_r6 (r := s.regs.rsp.toBitVec) (a := ptr) (b := s2.regs.rax.toBitVec) (by xent) ?_ hm
        xent
      · exact pm_lt_r6 (by lia) (by lia)

end ConLecheX86.F2.Prove.F1.Gap.PgL
