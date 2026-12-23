import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR9C16B
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgCutsC16TB
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR9EndC16TB
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR9LentC16TB
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.FrViewC16
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.Hand.Prove.F1.PgTmplCode

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines hiding streamM linesM lineStep headStep applyLineM_succ linesM_nil linesM_cons streamM_nil streamM_cons linesM_append streamM_append fold_cons loopM_rdSpec loopM_rdSpec_zero
open ConLecheX86.F2.Prove.F1.Lines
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

set_option maxHeartbeats 16000000 in
/-- Region `expr`: LREC words 1-6 into rdi, rdx, rcx, r8, r9, rsi; the dispatch on word 0 to `acall kc`
(codes 1-15), or `pa_strval` on the string (code 16; in the line, or in STRBUF lent read-only) and to `ret`. -/
theorem r_expr' {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.tail k) (room : Room) (dc : Nat)
    (hstrval : ∀ lr, (paStrValCT V lr).Meets dc (Kraken.Labels.label! "pa_strval"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.expr g) := by
  xenter hk
  obtain ⟨⟨hfr, hinv, hpl, h12⟩, hdone, hw0, hfirst, hsi, hax⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  have hinv' := hinv
  obtain ⟨hpok, hpacc, hdec, hidx, hc, hnl, hkpI⟩ := hinv'
  have hlok : LOKc cap x.p g.wi := hpok.2.2.2
  have hlacc : LAccC cap t.regs.r14.toBitVec g.wi := hpacc.2.2.2.2
  have hl12 : g.wi.lr.length = 12 := hlok.lr
  have hLR0 : RdOK (s.regs.r14.toBitVec + 1280#64) 96 := by
    rw [h14]; exact RdOK.of_wr (hlacc.1.sub 1280 96 (by omega))
  have hLR : RdOK s.regs.rsi.toBitVec 96 := by rw [hsi]; exact hLR0
  simp only [FMem, PCells, qw, wcells_r9, LCellsC_def, LCells_def] at hmem ⊢
  rw [← h14, ← h15] at hmem ⊢
  refine wpS_rdw_r9 (a := s.regs.r14.toBitVec + 1280#64) (ws := g.wi.lr) (addr := s.regs.rsi.toBitVec + 8#64) 1
    (by xent) (by omega) (by rw [hsi]; try rfl) (fun r1 => ?_)
  refine wpS_rdw_r9 (a := s.regs.r14.toBitVec + 1280#64) (ws := g.wi.lr) (addr := s.regs.rsi.toBitVec + 24#64) 3
    (by xent) (by omega) (by rw [hsi]; try rfl) (fun r3 => ?_)
  refine wpS_rdw_r9 (a := s.regs.r14.toBitVec + 1280#64) (ws := g.wi.lr) (addr := s.regs.rsi.toBitVec + 32#64) 4
    (by xent) (by omega) (by rw [hsi]; try rfl) (fun r4 => ?_)
  refine wpS_rdw_r9 (a := s.regs.r14.toBitVec + 1280#64) (ws := g.wi.lr) (addr := s.regs.rsi.toBitVec + 40#64) 5
    (by xent) (by omega) (by rw [hsi]; try rfl) (fun r5 => ?_)
  refine wpS_rdw_r9 (a := s.regs.r14.toBitVec + 1280#64) (ws := g.wi.lr) (addr := s.regs.rsi.toBitVec + 48#64) 6
    (by xent) (by omega) (by rw [hsi]; try rfl) (fun r6 => ?_)
  refine wpS_rdw_r9 (a := s.regs.r14.toBitVec + 1280#64) (ws := g.wi.lr) (addr := s.regs.rsi.toBitVec + 16#64) 2
    (by xent) (by omega) (by rw [hsi]; try rfl) (fun r2 => ?_)
  have k1 : RdOK (s.regs.rsi.toBitVec + 8#64) 8 := hLR.sub 8 8 (by omega)
  have k2 : RdOK (s.regs.rsi.toBitVec + 16#64) 8 := hLR.sub 16 8 (by omega)
  have k3 : RdOK (s.regs.rsi.toBitVec + 24#64) 8 := hLR.sub 24 8 (by omega)
  have k4 : RdOK (s.regs.rsi.toBitVec + 32#64) 8 := hLR.sub 32 8 (by omega)
  have k5 : RdOK (s.regs.rsi.toBitVec + 40#64) 8 := hLR.sub 40 8 (by omega)
  have k6 : RdOK (s.regs.rsi.toBitVec + 48#64) 8 := hLR.sub 48 8 (by omega)
  xrunH hk stops ["pg_line__a_app", "pg_line__a_pi", "pg_line__a_lam", "pg_line__a_const", "pg_line__a_nstr",
    "pg_line__a_nnum", "pg_line__a_lsucc", "pg_line__a_lmax", "pg_line__a_limax", "pg_line__a_lparam",
    "pg_line__a_bvar", "pg_line__a_sort", "pg_line__a_let", "pg_line__a_proj", "pg_line__a_natval", "pg_line__a_byteval"]
  · acut_r9 10
  · acut_r9 12
  · acut_r9 11
  · acut_r9 9
  · acut_r9 1
  · acut_r9 2
  · acut_r9 3
  · acut_r9 4
  · acut_r9 5
  · acut_r9 6
  · acut_r9 7
  · acut_r9 8
  · acut_r9 13
  · acut_r9 14
  · acut_r9 15
  · xcut (.abyte g)
    · exact ⟨⟨hfr, hinv, hpl, h12⟩, hdone, kc_r9 hax (by assumption) (by decide), hfirst, rfl, rfl, rfl⟩
    · simp only [FMem, PCells, qw, wcells_r9, LCellsC_def, LCells_def]
      rw [← h14, ← h15]
      first | exact hm | xsep hm
    all_goals omega
  rename_i b10 b12 b11 b9 b1 b2 b3 b4 b5 b6 b7 b8 b13 b14 b15 b24
  obtain ⟨hrec, hs16, hne0, hcls⟩ := hdone
  have h0 : ConLecheX86.Prove.F1.wn g.wi.lr 0 ≠ 0 := by rw [plAt_code_r9 hpl]; exact hne0
  have h16 : ConLecheX86.Prove.F1.wn g.wi.lr 0 = 16 := by
    have := nc_r9 hax b10 (by decide); have := nc_r9 hax b12 (by decide); have := nc_r9 hax b11 (by decide)
    have := nc_r9 hax b9 (by decide); have := nc_r9 hax b1 (by decide); have := nc_r9 hax b2 (by decide)
    have := nc_r9 hax b3 (by decide); have := nc_r9 hax b4 (by decide); have := nc_r9 hax b5 (by decide)
    have := nc_r9 hax b6 (by decide); have := nc_r9 hax b7 (by decide); have := nc_r9 hax b8 (by decide)
    have := nc_r9 hax b13 (by decide); have := nc_r9 hax b14 (by decide); have := nc_r9 hax b15 (by decide)
    have := nc_r9 hax b24 (by decide)
    omega
  have hcode : plCode g.pl = 16 := by rw [← plAt_code_r9 hpl]; exact h16
  obtain ⟨str, hplE⟩ := pl_c16_r9 hcode
  have hsome : g.idx.isSome = true := idx_some_r9 (by rw [hcls, hcode]; decide)
  have hw1 : ConLecheX86.Prove.F1.wn g.wi.lr 1 = idxVal g.idx := by
    first | exact hidx.1 hsome (by rw [hcode]; decide) | exact hidx hsome (by rw [hcode]; decide) | exact hidx hsome
  have hpl' := hpl
  rw [hplE] at hpl'
  obtain ⟨-, e3, hsat⟩ := hpl'
  have hlen : str.toUTF8.toList.length = str.utf8ByteSize := utf8_len_r9 str
  have hlen' : ((utf8Bytes str).map UInt8.toBitVec).length = str.utf8ByteSize := by
    rw [List.length_map, utf8Bytes_r9, hlen]
  rcases hsat with ⟨o, ho, hon, hb⟩ | ⟨ho, hb⟩
  ·
    have ho' : g.wi.lr.getD 2 0#64 = x.base + BitVec.ofNat 64 o := ho
    rw [line_str_r9 x.base x.L hon hb, ← ho']
    xcallHe (hstrval g.wi.lit) with
      (⟨x.p, x.q.img, x.q.vi, x.q.ids, idxVal g.idx, .strVal str⟩ : ConLecheX86.F2.Prove.F1.Apply.Args V ExprRec) (frame := Fz)
    case hd => omega
    case hmem =>
      simp only [paStrValCT, ConLecheX86.F2.Prove.Twin.applyBICT, PaStrVal.buf, utf8Bytes_r9, callEntry, MachineData.noMem,
        Reg64s.get64, Reg64s.set64]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      refine ⟨hpok.1, hpok.2.1, ?_, ?_, hlok.lit⟩
      · show (g.wi.lr.getD 1 0#64).toNat = _
        exact hw1
      · show (g.wi.lr.getD 3 0#64).toNat = ((utf8Bytes str).map UInt8.toBitVec).length
        rw [hlen']; exact e3
    case hacc =>
      refine ⟨?_, ?_, hpacc.2.2.1, ?_⟩
      · show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.q.img
        rw [h14, h15]; exact hpacc.1
      · show V.acc s.regs.r14.toBitVec x.q.vi
        rw [h14]; exact hpacc.2.1
      · show RdOK (g.wi.lr.getD 2 0#64) ((utf8Bytes str).map UInt8.toBitVec).length
        rw [ho', hlen']; exact hrL.sub o _ (by omega)
    case hstk => exact stk_call_r9 hsp hstk hdc
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (pg_end_r9' h14 h15 hkept hends (by xdrop_r9 hm')))
    case hret =>
      intro s' _
      simp only [paStrValCT, ConLecheX86.F2.Prove.Twin.applyBICT, PaStrVal.buf, utf8Bytes_r9]
      refine wpS_open4_r9 (fun p' img' vi' ids' hφ => ?_)
      obtain ⟨hentry, hok', hvok', hgr', hsa', hva', hia', -, hidk⟩ := hφ
      xrunH hk
      xcut (.ret ⟨img', vi', ids', g.wi⟩ p' g.s16 g.s24)
      · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩, hs16, step_expr_r9 hfirst hrec hplE hentry,
          ⟨hok', hvok', (W cap pre).keepE hpok.2.2 hentry⟩, ⟨?_, ?_, hia', hpacc.2.2.2⟩, hgr', hkpI, hidk⟩
        · rw [← h14, ← h15]; exact hsa'
        · rw [← h14]; exact hva'
      · simp only [FMem, PCells, wcells_r9, LCellsC_def, LCells_def]
        rw [← h14, ← h15, line_str_r9 x.base x.L hon hb, ← ho']
        xsep hm
  ·
    have ho' : g.wi.lr.getD 2 0#64 = g.wi.sbase := ho
    have hn28 : str.utf8ByteSize ≤ cap := sbuf_len_r9 hlok.sbuf hb hlen
    rw [sbuf_str_r9 g.wi.sbase g.wi.sbuf (n := str.utf8ByteSize) (by rw [hlok.sbuf]; exact hn28) hb, ← ho']
    xcallHe (hsv_r9' g.wi.lit (hstrval g.wi.lit)) with
      (⟨x.p, x.q.img, x.q.vi, x.q.ids, idxVal g.idx, .strVal str⟩ : ConLecheX86.F2.Prove.F1.Apply.Args V ExprRec) (frame := Fy)
    case hd => omega
    case hmem =>
      simp only [lendC, aQ_r9, svO_r9, svE_r9, utf8Bytes_r9, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      refine ⟨hpok.1, hpok.2.1, ?_, ?_, hlok.lit⟩
      · show (g.wi.lr.getD 1 0#64).toNat = _
        exact hw1
      · show (g.wi.lr.getD 3 0#64).toNat = ((utf8Bytes str).map UInt8.toBitVec).length
        rw [hlen']; exact e3
    case hacc =>
      refine ⟨?_, ?_, hpacc.2.2.1, ?_⟩
      · show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.q.img
        rw [h14, h15]; exact hpacc.1
      · show V.acc s.regs.r14.toBitVec x.q.vi
        rw [h14]; exact hpacc.2.1
      · show RdOK (g.wi.lr.getD 2 0#64) ((utf8Bytes str).map UInt8.toBitVec).length
        rw [ho', hlen']
        exact RdOK.within_wr hlacc.2.2.1 (by rw [BitVec.sub_self, BitVec.toNat_zero]; omega)
    case hstk => exact stk_call_r9 hsp hstk hdc
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (pg_end_r9' h14 h15 hkept hends (by xdrop_r9 hm')))
    case hret =>
      intro s' _
      simp only [lendC, aQ'_r9', svO_r9, svE_r9, utf8Bytes_r9]
      refine wpS_open4l_r9 (fun p' img' vi' ids' hφ => ?_)
      obtain ⟨hentry, hok', hvok', hgr', hsa', hva', hia', -, hidk⟩ := hφ
      xrunH hk
      xcut (.ret ⟨img', vi', ids', g.wi⟩ p' g.s16 g.s24)
      · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩, hs16, step_expr_r9 hfirst hrec hplE hentry,
          ⟨hok', hvok', (W cap pre).keepE hpok.2.2 hentry⟩, ⟨?_, ?_, hia', hpacc.2.2.2⟩, hgr', hkpI, hidk⟩
        · rw [← h14, ← h15]; exact hsa'
        · rw [← h14]; exact hva'
      · simp only [FMem, PCells, wcells_r9, LCellsC_def, LCells_def]
        rw [← h14, ← h15, sbuf_str_r9 g.wi.sbase g.wi.sbuf (n := str.utf8ByteSize)
          (by rw [hlok.sbuf]; exact hn28) hb, ← ho']
        xsep hm

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
