import ConLecheX86.F2.Prove.F1.Rn.PgApply.Cuts
import ConLecheX86.F2.Prove.F1.MakerTwinsA
import ConLecheX86.F2.Prove.F1.TwinMakersD
import ConLecheX86.F2.Prove.F1.TwinMakersC
import ConLecheX86.F2.Prove.F1.TwinMakersB

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.PgView
open ConLeche
open ConLeche.Frontend hiding Field Field.of Field.check appFields axiomFields binderFields closeLine constFields cvFields decodeApp decodeAxiom decodeConst decodeDef decodeForall decodeIndCtor decodeIndRec decodeIndType decodeInductive decodeLam decodeLet decodeLine decodeLineMember decodeLineMembers decodeList decodeNumName decodeObject decodeOpaque decodeProj decodeQuot decodeRule decodeStrName decodeThm defFields indCtorFields indFields indRecFields indTypeFields letFields lineRecord_eq_some_iff numNameFields opaqueFields projFields quotFields ruleFields strNameFields thmFields
open ConLecheX86.Prove.F1 (line bytesU)
open ConLecheX86.Prove.Twin (IdKeep)
open ConLecheX86.F2.Prove.Twin (applyCT applyBCT applyBICT)
open ConLecheX86.Prove.F1.PgLine hiding W qw K pm FRegs FMem LInv R12 LAll PayPre OBase OVal LDone Cut cuts aLab wn

namespace ConLecheX86.F2.Prove.F1.Rn.PgApply
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (LKeepCB LKeepCB.refl lineFcB)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAccC LCells LCellsC LCellsC_def LCells_def LImg LImg.xcap LOKc append_push)
open ConLecheX86.Prove.F1.Rn (RecAt)
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin (paNNumCT paNStrCT paNatValCT paStrValCT aQ'_r9' aQB'_r9' hsv_r9' hnv_r9' hns_r9' lend_bic_r9' lend_bc_r9')

variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

set_option hygiene false in
/-- A taken `je` of `pg_apply__expr` to the cut `acall n` (in `r_expr`'s context: its names are used). -/
macro "acut " n:num : tactic => `(tactic| (
  xcut (.acall $n)
  · exact ⟨⟨hfr, hrecAt, hpok, hpacc⟩, kc_r9 hax (by assumption) (by decide), by decide, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [FMem, PCells, xq, wcells_r9, LCellsC_def, LCells_def]
    rw [← h14, ← h15]
    first | exact hm | xsep hm
  all_goals omega))

set_option maxHeartbeats 16000000 in
/-- Region `expr`: LREC words 1-6 into rdi, rdx, rcx, r8, r9, rsi; the dispatch on word 0 to `acall kc`
(codes 1-15), or `pa_strval` on the string (code 16; in the line, or in STRBUF lent read-only) and to `ret`. -/
theorem r_expr {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (hstrval : ∀ lr, (paStrValCT V lr).Meets dc (Kraken.Labels.label! "pa_strval"))
    (x : ApArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V cap pre room dc x R ra t).Region ((pgApplyCT V cap pre room).Outcome (dc + 16) x R ra t)
      .expr := by
  xenter hk
  obtain ⟨⟨hfr, hrecAt, hpok, hpacc⟩, hw0, hsi, hax⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hsaved, hrL, hstk, hdc⟩ := hfr'
  have hpl := hrecAt.words
  have hcls := hrecAt.code
  have hlok : LOKc cap x.p (xwi x) := hpok.2.2.2
  have hlacc : LAccC cap t.regs.r14.toBitVec (xwi x) := hpacc.2.2.2.2
  have hl12 : (xwi x).lr.length = 12 := hlok.lr
  have hLR0 : RdOK (s.regs.r14.toBitVec + 1280#64) 96 := by
    rw [h14]; exact RdOK.of_wr (hlacc.1.sub 1280 96 (by omega))
  have hLR : RdOK s.regs.rsi.toBitVec 96 := by rw [hsi]; exact hLR0
  simp only [FMem, PCells, xq, wcells_r9, LCellsC_def, LCells_def] at hmem ⊢
  rw [← h14, ← h15] at hmem ⊢
  refine wpS_rdw_r9 (a := s.regs.r14.toBitVec + 1280#64) (ws := (xwi x).lr) (addr := s.regs.rsi.toBitVec + 8#64) 1
    (by xent) (by omega) (by rw [hsi]; try rfl) (fun r1 => ?_)
  refine wpS_rdw_r9 (a := s.regs.r14.toBitVec + 1280#64) (ws := (xwi x).lr) (addr := s.regs.rsi.toBitVec + 24#64) 3
    (by xent) (by omega) (by rw [hsi]; try rfl) (fun r3 => ?_)
  refine wpS_rdw_r9 (a := s.regs.r14.toBitVec + 1280#64) (ws := (xwi x).lr) (addr := s.regs.rsi.toBitVec + 32#64) 4
    (by xent) (by omega) (by rw [hsi]; try rfl) (fun r4 => ?_)
  refine wpS_rdw_r9 (a := s.regs.r14.toBitVec + 1280#64) (ws := (xwi x).lr) (addr := s.regs.rsi.toBitVec + 40#64) 5
    (by xent) (by omega) (by rw [hsi]; try rfl) (fun r5 => ?_)
  refine wpS_rdw_r9 (a := s.regs.r14.toBitVec + 1280#64) (ws := (xwi x).lr) (addr := s.regs.rsi.toBitVec + 48#64) 6
    (by xent) (by omega) (by rw [hsi]; try rfl) (fun r6 => ?_)
  refine wpS_rdw_r9 (a := s.regs.r14.toBitVec + 1280#64) (ws := (xwi x).lr) (addr := s.regs.rsi.toBitVec + 16#64) 2
    (by xent) (by omega) (by rw [hsi]; try rfl) (fun r2 => ?_)
  have k1 : RdOK (s.regs.rsi.toBitVec + 8#64) 8 := hLR.sub 8 8 (by omega)
  have k2 : RdOK (s.regs.rsi.toBitVec + 16#64) 8 := hLR.sub 16 8 (by omega)
  have k3 : RdOK (s.regs.rsi.toBitVec + 24#64) 8 := hLR.sub 24 8 (by omega)
  have k4 : RdOK (s.regs.rsi.toBitVec + 32#64) 8 := hLR.sub 32 8 (by omega)
  have k5 : RdOK (s.regs.rsi.toBitVec + 40#64) 8 := hLR.sub 40 8 (by omega)
  have k6 : RdOK (s.regs.rsi.toBitVec + 48#64) 8 := hLR.sub 48 8 (by omega)
  xrunH hk stops ["pg_apply__a_app", "pg_apply__a_pi", "pg_apply__a_lam", "pg_apply__a_const", "pg_apply__a_nstr",
    "pg_apply__a_nnum", "pg_apply__a_lsucc", "pg_apply__a_lmax", "pg_apply__a_limax", "pg_apply__a_lparam",
    "pg_apply__a_bvar", "pg_apply__a_sort", "pg_apply__a_let", "pg_apply__a_proj", "pg_apply__a_natval", "pg_apply__a_byteval"]
  · acut 10
  · acut 12
  · acut 11
  · acut 9
  · acut 1
  · acut 2
  · acut 3
  · acut 4
  · acut 5
  · acut 6
  · acut 7
  · acut 8
  · acut 13
  · acut 14
  · acut 15
  · xcut .abyte
    · exact ⟨⟨hfr, hrecAt, hpok, hpacc⟩, kc_r9 hax (by assumption) (by decide), rfl, rfl, rfl⟩
    · simp only [FMem, PCells, xq, wcells_r9, LCellsC_def, LCells_def]
      rw [← h14, ← h15]
      first | exact hm | xsep hm
    all_goals omega
  rename_i b10 b12 b11 b9 b1 b2 b3 b4 b5 b6 b7 b8 b13 b14 b15 b24
  have h0 : wn (xwi x).lr 0 ≠ 0 := by rw [plAt_code_r9 hpl]; exact hrecAt.ne
  have h16 : wn (xwi x).lr 0 = 16 := by
    have := nc_r9 hax b10 (by decide); have := nc_r9 hax b12 (by decide); have := nc_r9 hax b11 (by decide)
    have := nc_r9 hax b9 (by decide); have := nc_r9 hax b1 (by decide); have := nc_r9 hax b2 (by decide)
    have := nc_r9 hax b3 (by decide); have := nc_r9 hax b4 (by decide); have := nc_r9 hax b5 (by decide)
    have := nc_r9 hax b6 (by decide); have := nc_r9 hax b7 (by decide); have := nc_r9 hax b8 (by decide)
    have := nc_r9 hax b13 (by decide); have := nc_r9 hax b14 (by decide); have := nc_r9 hax b15 (by decide)
    have := nc_r9 hax b24 (by decide)
    omega
  have hcode : plCode x.pl = 16 := by rw [← plAt_code_r9 hpl]; exact h16
  obtain ⟨str, hplE⟩ := pl_c16_r9 hcode
  have hsome : x.idx.isSome = true := idx_some_r9 (by rw [hcls, hcode]; decide)
  have hw1 : wn (xwi x).lr 1 = idxVal x.idx := hrecAt.word1 hsome
  have hpl' := hpl
  rw [hplE] at hpl'
  obtain ⟨-, e3, hsat⟩ := hpl'
  have hlen : str.toUTF8.toList.length = str.utf8ByteSize := utf8_len_r9 str
  have hlen' : ((utf8Bytes str).map UInt8.toBitVec).length = str.utf8ByteSize := by
    rw [List.length_map, utf8Bytes_r9, hlen]
  rcases hsat with ⟨o, ho, hon, hb⟩ | ⟨ho, hb⟩
  ·
    have ho' : (xwi x).lr.getD 2 0#64 = x.base + BitVec.ofNat 64 o := ho
    rw [line_str_r9 x.base x.L hon hb, ← ho']
    xcallHe (hstrval (xwi x).lit) with
      (⟨x.p, x.q.img, x.q.vi, x.q.ids, idxVal x.idx, .strVal str⟩ : ConLecheX86.F2.Prove.F1.Apply.Args V ExprRec) (frame := Fz)
    case hd => omega
    case hmem =>
      simp only [paStrValCT, ConLecheX86.F2.Prove.Twin.applyBICT, PaStrVal.buf, utf8Bytes_r9, callEntry, MachineData.noMem,
        Reg64s.get64, Reg64s.set64]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      refine ⟨hpok.1, hpok.2.1, ?_, ?_, hlok.lit⟩
      · show ((xwi x).lr.getD 1 0#64).toNat = _
        exact hw1
      · show ((xwi x).lr.getD 3 0#64).toNat = ((utf8Bytes str).map UInt8.toBitVec).length
        rw [hlen']; exact e3
    case hacc =>
      refine ⟨?_, ?_, hpacc.2.2.1, ?_⟩
      · show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.q.img
        rw [h14, h15]; exact hpacc.1
      · show V.acc s.regs.r14.toBitVec x.q.vi
        rw [h14]; exact hpacc.2.1
      · show RdOK ((xwi x).lr.getD 2 0#64) ((utf8Bytes str).map UInt8.toBitVec).length
        rw [ho', hlen']; exact hrL.sub o _ (by omega)
    case hstk => exact stk_call hsp hstk
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (ap_end h14 h15 hkept hends (by xdrop_r9 hm')))
    case hret =>
      intro s' _
      simp only [paStrValCT, ConLecheX86.F2.Prove.Twin.applyBICT, PaStrVal.buf, utf8Bytes_r9]
      refine wpS_open4_r9 (fun p' img' vi' ids' hφ => ?_)
      obtain ⟨hentry, hok', hvok', hgr', hsa', hva', hia', -, hidk⟩ := hφ
      xrunH hk
      xcut (.ret ⟨img', vi', ids', (xwi x)⟩ p')
      · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hsaved, hrL, hstk, hdc⟩, step_expr hplE hentry,
          ⟨hok', hvok', (W cap pre).keepE hpok.2.2 hentry⟩, ⟨?_, ?_, hia', hpacc.2.2.2⟩, hgr', LKeepCB.refl _, hidk⟩
        · rw [← h14, ← h15]; exact hsa'
        · rw [← h14]; exact hva'
      · simp only [FMem, PCells, wcells_r9, LCellsC_def, LCells_def]
        rw [← h14, ← h15, line_str_r9 x.base x.L hon hb, ← ho']
        xsep hm
  ·
    have ho' : (xwi x).lr.getD 2 0#64 = (xwi x).sbase := ho
    have hn28 : str.utf8ByteSize ≤ cap := sbuf_len_r9 hlok.sbuf hb hlen
    rw [sbuf_str_r9 (xwi x).sbase (xwi x).sbuf (n := str.utf8ByteSize) (by rw [hlok.sbuf]; exact hn28) hb, ← ho']
    xcallHe (hsv_r9' (xwi x).lit (hstrval (xwi x).lit)) with
      (⟨x.p, x.q.img, x.q.vi, x.q.ids, idxVal x.idx, .strVal str⟩ : ConLecheX86.F2.Prove.F1.Apply.Args V ExprRec) (frame := Fy)
    case hd => omega
    case hmem =>
      simp only [lendC, aQ_r9, svO_r9, svE_r9, utf8Bytes_r9, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      refine ⟨hpok.1, hpok.2.1, ?_, ?_, hlok.lit⟩
      · show ((xwi x).lr.getD 1 0#64).toNat = _
        exact hw1
      · show ((xwi x).lr.getD 3 0#64).toNat = ((utf8Bytes str).map UInt8.toBitVec).length
        rw [hlen']; exact e3
    case hacc =>
      refine ⟨?_, ?_, hpacc.2.2.1, ?_⟩
      · show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.q.img
        rw [h14, h15]; exact hpacc.1
      · show V.acc s.regs.r14.toBitVec x.q.vi
        rw [h14]; exact hpacc.2.1
      · show RdOK ((xwi x).lr.getD 2 0#64) ((utf8Bytes str).map UInt8.toBitVec).length
        rw [ho', hlen']
        exact RdOK.within_wr hlacc.2.2.1 (by rw [BitVec.sub_self, BitVec.toNat_zero]; omega)
    case hstk => exact stk_call hsp hstk
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (ap_end h14 h15 hkept hends (by xdrop_r9 hm')))
    case hret =>
      intro s' _
      simp only [lendC, aQ'_r9', svO_r9, svE_r9, utf8Bytes_r9]
      refine wpS_open4l_r9 (fun p' img' vi' ids' hφ => ?_)
      obtain ⟨hentry, hok', hvok', hgr', hsa', hva', hia', -, hidk⟩ := hφ
      xrunH hk
      xcut (.ret ⟨img', vi', ids', (xwi x)⟩ p')
      · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hsaved, hrL, hstk, hdc⟩, step_expr hplE hentry,
          ⟨hok', hvok', (W cap pre).keepE hpok.2.2 hentry⟩, ⟨?_, ?_, hia', hpacc.2.2.2⟩, hgr', LKeepCB.refl _, hidk⟩
        · rw [← h14, ← h15]; exact hsa'
        · rw [← h14]; exact hva'
      · simp only [FMem, PCells, wcells_r9, LCellsC_def, LCells_def]
        rw [← h14, ← h15, sbuf_str_r9 (xwi x).sbase (xwi x).sbuf (n := str.utf8ByteSize)
          (by rw [hlok.sbuf]; exact hn28) hb, ← ho']
        xsep hm

end ConLecheX86.F2.Prove.F1.Rn.PgApply
