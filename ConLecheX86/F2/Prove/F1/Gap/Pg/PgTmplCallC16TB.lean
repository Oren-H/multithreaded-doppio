import ConLecheX86.F2.Prove.F1.Gap.PgCuts
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgR9C16TNStrB
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgR9bC16TB
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgR9c2C16TB
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgTmplTailDefsB

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines hiding streamM linesM lineStep headStep linesM_nil linesM_cons streamM_nil streamM_cons
open ConLecheX86.F2.Prove.F1.Lines
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.F2.Prove.F1.PgView
open ConLeche
open ConLeche.Frontend hiding Field Field.of Field.check appFields axiomFields binderFields closeLine constFields cvFields decodeApp decodeAxiom decodeConst decodeDef decodeForall decodeIndCtor decodeIndRec decodeIndType decodeInductive decodeLam decodeLet decodeLine decodeLineMember decodeLineMembers decodeList decodeNumName decodeObject decodeOpaque decodeProj decodeQuot decodeRule decodeStrName decodeThm defFields indCtorFields indFields indRecFields indTypeFields letFields lineRecord_eq_some_iff numNameFields opaqueFields projFields quotFields ruleFields strNameFields thmFields
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs parseText)
open ConLecheX86.Prove.F1 (line bytesU)
open ConLecheX86.Prove.Twin (IdKeep)
open ConLecheX86.F2.Prove.Twin (applyBCT)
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

set_option maxHeartbeats 4000000 in
/-- The applier call of kind 2 (`pa_nnum`) and the jump to `pg_line__ret`: the region `acall 2` without its label. -/
theorem call_nnum' (room : Room) (dc : Nat)
    (hnnum : (applyCT V .name nameEntryMkF2 PaNNum.regs).Meets dc (Kraken.Labels.label! "pa_nnum"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (hn5 : 5 < n) :
    CallH V cap pre dc x R ra t (AcPre3 V cap pre dc x t 2) cNNum
      ((cutsT V cap pre room dc x R ra t).Tgt ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t) n) := by
  intro g s Q hpre
  unfold cNNum
  obtain ⟨⟨hfr, hinv, hpl, h12⟩, hdone, hw0, -, hfirst, hdi, hsi, hdx⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  obtain ⟨hpok, hpacc, hdec, hidx, hc, hnl, hkpI⟩ := hinv
  obtain ⟨⟨M, hrec, hsame⟩, hs16, hne0, hcls⟩ := hdone
  have hcode : plCode g.pl = 2 := by rw [← plAt_code_r9 hpl]; exact hw0
  obtain ⟨v1, v2, hplE⟩ := pl_c2_r9 hcode
  have hsome : g.idx.isSome = true := idx_some_r9 (by rw [hcls, hcode]; decide)
  have hw1 : ConLecheX86.Prove.F1.wn g.wi.lr 1 = idxVal g.idx := by
    first | exact hidx.1 hsome (by rw [hcode]; decide) | exact hidx hsome (by rw [hcode]; decide) | exact hidx hsome
  rw [hplE] at hpl hsame
  obtain ⟨-, e1, e2⟩ := hpl
  simp only [FMem, PCells, qw] at ⊢
  rw [← h14, ← h15] at ⊢
  xcallHe hnnum with (⟨x.p, x.q.img, x.q.vi, g.wi.ids, idxVal g.idx, .num v1 v2, M⟩ : Args V NameRec)
    (frame := F)
  case hd => omega
  case hmem =>
    simp only [applyCT, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨hpok.1, hpok.2.1, ?_, ⟨?_, ?_⟩, hsame⟩
    · show s.regs.rdi.toBitVec.toNat = _
      rw [hdi]; exact hw1
    · show s.regs.rsi.toBitVec.toNat = v1
      rw [hsi]; exact e1
    · show s.regs.rdx.toBitVec.toNat = v2
      rw [hdx]; exact e2
  case hacc =>
    show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.q.img ∧ V.acc s.regs.r14.toBitVec x.q.vi ∧
      IdAcc g.wi.ids ∧ ConLecheX86.Prove.F1.Apply.NamAcc s.regs.r14.toBitVec
    rw [h14, h15]; exact ⟨hpacc.1, hpacc.2.1, hpacc.2.2.1, hpacc.2.2.2.2⟩
  case hstk => exact stk_call_r9 hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (pg_end_r9' h14 h15 hkept hends (by xdrop_r9 hm')))
  case hret =>
    intro s' _
    simp only [applyCT]
    refine wpS_open4_r9 (fun p' img' vi' ids' hφ => ?_)
    obtain ⟨hentry, hok', hvok', hgr', hsa', hva', hia', hidk⟩ := hφ
    xstep 1
    xcut (.ret ⟨img', vi', ids', g.wi.toLImg⟩ p' g.s16 g.s24)
    all_goals try exact hn5
    · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩, hs16, step_name_r9 hfirst hrec hkpI.2.1.m hentry,
        ⟨hok', hvok', wok_name_r9 hpok.2.2 hentry⟩, ⟨?_, ?_, hia', hpacc.2.2.2⟩, hgr', hkpI.1, hkpI.2.1.then hidk⟩
      · rw [← h14, ← h15]; exact hsa'
      · rw [← h14]; exact hva'
    · simp only [FMem, PCells]
      rw [← h14, ← h15]
      xsep hm

set_option maxHeartbeats 4000000 in
/-- The applier call of kind 1 (`pa_nstr`) and the jump to `pg_line__ret`: the region `acall 1` without its label. -/
theorem call_nstr' (room : Room) (dc : Nat)
    (hnstr : (paNStrCT V).Meets dc (Kraken.Labels.label! "pa_nstr"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (hn5 : 5 < n) :
    CallH V cap pre dc x R ra t (AcPre4 V cap pre dc x t 1) cNStr
      ((cutsT V cap pre room dc x R ra t).Tgt ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t) n) := by
  intro g s Q hpre
  unfold cNStr
  obtain ⟨⟨⟨hfr, hinv, hpl, h12⟩, hdone, hw0, -, hfirst, hdi, hsi, hdx⟩, hcx⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  obtain ⟨hpok, hpacc, hdec, hidx, hc, hnl, hkpI⟩ := hinv
  obtain ⟨⟨M, hrec, hsame⟩, hs16, hne0, hcls⟩ := hdone
  have hcode : plCode g.pl = 1 := by rw [← plAt_code_r9 hpl]; exact hw0
  obtain ⟨v1, str, hplE⟩ := pl_c1_r9 hcode
  have hsome : g.idx.isSome = true := idx_some_r9 (by rw [hcls, hcode]; decide)
  have hw1 : ConLecheX86.Prove.F1.wn g.wi.lr 1 = idxVal g.idx := by
    first | exact hidx.1 hsome (by rw [hcode]; decide) | exact hidx hsome (by rw [hcode]; decide) | exact hidx hsome
  rw [hplE] at hpl hsame
  obtain ⟨-, e1, e4, hsat⟩ := hpl
  have hlok : LOKc cap x.p g.wi := hpok.2.2.2
  have hlacc : LAccC cap t.regs.r14.toBitVec g.wi := hpacc.2.2.2.1.2
  have hlen : str.toUTF8.toList.length = str.utf8ByteSize := utf8_len_r9 str
  have hlen' : ((utf8Bytes str).map UInt8.toBitVec).length = str.utf8ByteSize := by
    rw [List.length_map, utf8Bytes_r9, hlen]
  simp only [FMem, PCells, qw, wcells_r9, LCellsC_def, LCells_def] at ⊢
  rw [← h14, ← h15] at ⊢
  rcases hsat with ⟨o, ho, hon, hb⟩ | ⟨ho, hb⟩
  ·
    rw [line_str_r9 x.base x.L hon hb, ← ho, ← hdx] at ⊢
    xcallHe hnstr with (⟨x.p, x.q.img, x.q.vi, g.wi.ids, idxVal g.idx, .str v1 str, M⟩ : Args V NameRec)
      (frame := F)
    case hd => omega
    case hmem =>
      simp only [paNStrCT, applyBCT, PaNStr.buf, utf8Bytes_r9, callEntry, MachineData.noMem,
        Reg64s.get64, Reg64s.set64]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      refine ⟨hpok.1, hpok.2.1, ?_, ⟨?_, ?_⟩, hsame⟩
      · show s.regs.rdi.toBitVec.toNat = _
        rw [hdi]; exact hw1
      · show s.regs.rsi.toBitVec.toNat = v1
        rw [hsi]; exact e1
      · show s.regs.rcx.toBitVec.toNat = ((utf8Bytes str).map UInt8.toBitVec).length
        rw [hcx, hlen']; exact e4
    case hacc =>
      refine ⟨?_, ?_, hpacc.2.2.1, by show ConLecheX86.Prove.F1.Apply.NamAcc s.regs.r14.toBitVec; rw [h14]; exact hpacc.2.2.2.2, ?_⟩
      · show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.q.img
        rw [h14, h15]; exact hpacc.1
      · show V.acc s.regs.r14.toBitVec x.q.vi
        rw [h14]; exact hpacc.2.1
      · show RdOK s.regs.rdx.toBitVec ((utf8Bytes str).map UInt8.toBitVec).length
        rw [hdx, ho, hlen']; exact hrL.sub o _ (by omega)
    case hstk => exact stk_call_r9 hsp hstk hdc
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (pg_end_r9' h14 h15 hkept hends (by xdrop_r9 hm')))
    case hret =>
      intro s' _
      simp only [paNStrCT, applyBCT, PaNStr.buf, utf8Bytes_r9]
      refine wpS_open4_r9 (fun p' img' vi' ids' hφ => ?_)
      obtain ⟨hentry, hok', hvok', hgr', hsa', hva', hia', hidk⟩ := hφ
      xstep 1
      xcut (.ret ⟨img', vi', ids', g.wi.toLImg⟩ p' g.s16 g.s24)
      all_goals try exact hn5
      · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩, hs16, step_name_r9 hfirst hrec hkpI.2.1.m hentry,
          ⟨hok', hvok', wok_name_r9 hpok.2.2 hentry⟩, ⟨?_, ?_, hia', hpacc.2.2.2⟩, hgr', hkpI.1, hkpI.2.1.then hidk⟩
        · rw [← h14, ← h15]; exact hsa'
        · rw [← h14]; exact hva'
      · simp only [FMem, PCells, wcells_r9, LCellsC_def, LCells_def]
        rw [← h14, ← h15, line_str_r9 x.base x.L hon hb, ← ho, ← hdx]
        xsep hm
  ·
    have hn28 : str.utf8ByteSize ≤ cap := sbuf_len_r9 hlok.sbuf hb hlen
    rw [sbuf_str_r9 g.wi.sbase g.wi.sbuf (n := str.utf8ByteSize) (by rw [hlok.sbuf]; exact hn28) hb, ← ho,
      ← hdx] at ⊢
    xcallHe (hns_r9' hnstr) with (⟨x.p, x.q.img, x.q.vi, g.wi.ids, idxVal g.idx, .str v1 str, M⟩ : Args V NameRec)
      (frame := F)
    case hd => omega
    case hmem =>
      simp only [lendC, aQ_r9, nsO_r9, utf8Bytes_r9, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      refine ⟨hpok.1, hpok.2.1, ?_, ⟨?_, ?_⟩, hsame⟩
      · show s.regs.rdi.toBitVec.toNat = _
        rw [hdi]; exact hw1
      · show s.regs.rsi.toBitVec.toNat = v1
        rw [hsi]; exact e1
      · show s.regs.rcx.toBitVec.toNat = ((utf8Bytes str).map UInt8.toBitVec).length
        rw [hcx, hlen']; exact e4
    case hacc =>
      refine ⟨?_, ?_, hpacc.2.2.1, by show ConLecheX86.Prove.F1.Apply.NamAcc s.regs.r14.toBitVec; rw [h14]; exact hpacc.2.2.2.2, ?_⟩
      · show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.q.img
        rw [h14, h15]; exact hpacc.1
      · show V.acc s.regs.r14.toBitVec x.q.vi
        rw [h14]; exact hpacc.2.1
      · show RdOK s.regs.rdx.toBitVec ((utf8Bytes str).map UInt8.toBitVec).length
        rw [hdx, ho, hlen']; exact RdOK.within_wr hlacc.2.2.1 (by rw [BitVec.sub_self, BitVec.toNat_zero]; omega)
    case hstk => exact stk_call_r9 hsp hstk hdc
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (pg_end_r9' h14 h15 hkept hends (by xdrop_r9 hm')))
    case hret =>
      intro s' _
      simp only [lendC, aQB'_r9', nsO_r9, utf8Bytes_r9]
      refine wpS_open4l_r9 (fun p' img' vi' ids' hφ => ?_)
      obtain ⟨hentry, hok', hvok', hgr', hsa', hva', hia', hidk⟩ := hφ
      xstep 1
      xcut (.ret ⟨img', vi', ids', g.wi.toLImg⟩ p' g.s16 g.s24)
      all_goals try exact hn5
      · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩, hs16, step_name_r9 hfirst hrec hkpI.2.1.m hentry,
          ⟨hok', hvok', wok_name_r9 hpok.2.2 hentry⟩, ⟨?_, ?_, hia', hpacc.2.2.2⟩, hgr', hkpI.1, hkpI.2.1.then hidk⟩
        · rw [← h14, ← h15]; exact hsa'
        · rw [← h14]; exact hva'
      · simp only [FMem, PCells, wcells_r9, LCellsC_def, LCells_def]
        rw [← h14, ← h15, sbuf_str_r9 g.wi.sbase g.wi.sbuf (n := str.utf8ByteSize)
          (by rw [hlok.sbuf]; exact hn28) hb, ← ho, ← hdx]
        xsep hm

set_option maxHeartbeats 4000000 in
/-- The applier call of kind 9 (`pa_const`) and the jump to `pg_line__ret`: the region `acall 9` without its label. -/
theorem call_const' (room : Room) (dc : Nat)
    (hconst : (paConstCT V).Meets dc (Kraken.Labels.label! "pa_const"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (hn5 : 5 < n) :
    CallH V cap pre dc x R ra t (AcPre4 V cap pre dc x t 9) cConst
      ((cutsT V cap pre room dc x R ra t).Tgt ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t) n) := by
  intro g s Q hpre
  unfold cConst
  obtain ⟨⟨⟨hfr, hinv, hpl, h12⟩, hdone, hw0, -, hfirst, hdi, hsi, hdx⟩, hcx⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  obtain ⟨hpok, hpacc, hdec, hidx, hc, hnl, hkpI⟩ := hinv
  obtain ⟨⟨M, hrec, hsame⟩, hs16, hne0, hcls⟩ := hdone
  have hcode : plCode g.pl = 9 := by rw [← plAt_code_r9 hpl]; exact hw0
  obtain ⟨v1, us, hplE⟩ := pl_c9_r9 hcode
  have hsome : g.idx.isSome = true := idx_some_r9 (by rw [hcls, hcode]; decide)
  have hw1 : ConLecheX86.Prove.F1.wn g.wi.lr 1 = idxVal g.idx := by
    first | exact hidx.1 hsome (by rw [hcode]; decide) | exact hidx hsome (by rw [hcode]; decide) | exact hidx hsome
  rw [hplE] at hpl hsame
  obtain ⟨-, e2, hcnt, hus, o, ho, hon, hW⟩ := hpl
  have hlok : LOKc cap x.p g.wi := hpok.2.2.2
  have hlacc : LAccC cap t.regs.r14.toBitVec g.wi := hpacc.2.2.2.1.2
  obtain ⟨hn, hb64⟩ := hlok.areas.1
  have hLW : WrOK g.wi.c.LA.b (8 * g.wi.c.LA.W.length) := hlacc.2.1.2.2.1.1
  have hon' : o + us.length ≤ g.wi.c.LA.W.length := by omega
  simp only [FMem, PCells, qw, wcells_r9, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def] at ⊢
  rw [← h14, ← h15] at ⊢
  rw [lw_split_r9 g.wi.c.LA.b g.wi.c.LA.W hon', hW, ← ho, ← hdx] at ⊢
  xcallHe hconst with (⟨x.p, x.q.img, x.q.vi, g.wi.ids, idxVal g.idx, .const v1 us, M⟩ : Args V ExprRec)
    (frame := F)
  case hd => omega
  case hmem =>
    simp only [paConstCT, applyBCT, PaConst.buf, PaConst.ids64, callEntry, MachineData.noMem,
      Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨hpok.1, hpok.2.1, ?_, ⟨?_, ?_, ?_, hus⟩, hsame⟩
    · show s.regs.rdi.toBitVec.toNat = _
      rw [hdi]; exact hw1
    · show s.regs.rsi.toBitVec.toNat = v1
      rw [hsi]; exact e2
    · show s.regs.rcx.toBitVec.toNat = us.length
      rw [hcx]; exact hcnt
    · omega
  case hacc =>
    refine ⟨?_, ?_, hpacc.2.2.1, by show ConLecheX86.Prove.F1.Apply.NamAcc s.regs.r14.toBitVec; rw [h14]; exact hpacc.2.2.2.2, ?_⟩
    · show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.q.img
      rw [h14, h15]; exact hpacc.1
    · show V.acc s.regs.r14.toBitVec x.q.vi
      rw [h14]; exact hpacc.2.1
    · show WrOK s.regs.rdx.toBitVec (8 * us.length)
      rw [hdx, ho]; exact hLW.sub (8 * o) (8 * us.length) (by omega)
  case hstk => exact stk_call_r9 hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (pg_end_r9' h14 h15 hkept hends (by xdrop_r9 hm')))
  case hret =>
    intro s' _
    simp only [paConstCT, applyBCT, PaConst.bufOut]
    refine wpS_open4_r9 (fun p' img' vi' ids' hφ => ?_)
    obtain ⟨hentry, hok', hvok', hgr', hsa', hva', hia', hidk⟩ := hφ
    refine wpS_words_r9 (by omega) (fun ws hws => ?_)
    have hlen := lw_len_r9 g.wi.c.LA.W ws hon' hws
    have hk' := wok_expr_g hpok.2.2 hentry
    xstep 1
    xcut (.ret ⟨img', vi', ids', ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiC_r9 g.wi.toLImg (g.wi.c.LA.W.take o ++ (ws ++ (g.wi.c.LA.W.drop o).drop us.length))⟩
      p' g.s16 g.s24)
    all_goals try exact hn5
    · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩, hs16, step_expr_r9 hfirst hrec hkpI.2.1.m hentry,
        ⟨hok', hvok', hk'.1, lok_wiC_r9 hk'.2 hlen⟩, ⟨?_, ?_, hia', ⟨hpacc.2.2.2.1.1, lacc_wiC_r9 hpacc.2.2.2.1.2 hlen⟩, hpacc.2.2.2.2⟩,
        hgr', hkpI.1, hkpI.2.1.then hidk⟩
      · rw [← h14, ← h15]; exact hsa'
      · rw [← h14]; exact hva'
    · simp only [FMem, PCells, wcells_r9, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, xcap_wiC_r9]
      simp only [ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiC_r9]
      rw [← h14, ← h15, hlen, lw_join_r9 g.wi.c.LA.b g.wi.c.LA.W ws hon' hws, ← ho, ← hdx]
      xsep hm

end ConLecheX86.F2.Prove.F1.Gap.PgL
