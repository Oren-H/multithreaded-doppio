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

/-! ## The region -/

/-- Region `acall 1` (`pg_apply__a_nstr`): `pa_nstr` on the line's name record, to `ret`. -/
theorem r_nstr {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (hnstr : (paNStrCT V).Meets dc (Kraken.Labels.label! "pa_nstr"))
    (x : ApArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V cap pre room dc x R ra t).Region ((pgApplyCT V cap pre room).Outcome (dc + 16) x R ra t)
      (.acall 1) := by
  xenter hk
  obtain ⟨⟨hfr, hrecAt, hpok, hpacc⟩, hw0, -, hdi, hsi, hdx, hcx, hr8, hr9⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hsaved, hrL, hstk, hdc⟩ := hfr'
  have hpl := hrecAt.words
  have hcls := hrecAt.code
  have hcode : plCode x.pl = 1 := by rw [← plAt_code_r9 hpl]; exact hw0
  obtain ⟨v1, str, hplE⟩ := pl_c1_r9 hcode
  have hsome : x.idx.isSome = true := idx_some_r9 (by rw [hcls, hcode]; decide)
  have hw1 : wn (xwi x).lr 1 = idxVal x.idx := hrecAt.word1 hsome
  rw [hplE] at hpl
  obtain ⟨-, e1, e4, hsat⟩ := hpl
  have hlok : LOKc cap x.p (xwi x) := hpok.2.2.2
  have hlacc : LAccC cap t.regs.r14.toBitVec (xwi x) := hpacc.2.2.2.2
  have hlen : str.toUTF8.toList.length = str.utf8ByteSize := utf8_len_r9 str
  have hlen' : ((utf8Bytes str).map UInt8.toBitVec).length = str.utf8ByteSize := by
    rw [List.length_map, utf8Bytes_r9, hlen]
  simp only [FMem, PCells, xq, wcells_r9, LCellsC_def, LCells_def] at hmem ⊢
  rw [← h14, ← h15] at hmem ⊢
  rcases hsat with ⟨o, ho, hon, hb⟩ | ⟨ho, hb⟩
  ·
    rw [line_str_r9 x.base x.L hon hb, ← ho, ← hdx] at hmem ⊢
    xrunH hk
    xcallHe hnstr with (⟨x.p, x.q.img, x.q.vi, x.q.ids, idxVal x.idx, .str v1 str⟩ : ConLecheX86.F2.Prove.F1.Apply.Args V NameRec)
      (frame := F)
    case hd => omega
    case hmem =>
      simp only [paNStrCT, applyBCT, PaNStr.buf, utf8Bytes_r9, callEntry, MachineData.noMem,
        Reg64s.get64, Reg64s.set64]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      refine ⟨hpok.1, hpok.2.1, ?_, ?_, ?_⟩
      · show s.regs.rdi.toBitVec.toNat = _
        rw [hdi]; exact hw1
      · show s.regs.rsi.toBitVec.toNat = v1
        rw [hsi]; exact e1
      · show s.regs.rcx.toBitVec.toNat = ((utf8Bytes str).map UInt8.toBitVec).length
        rw [hcx, hlen']; exact e4
    case hacc =>
      refine ⟨?_, ?_, hpacc.2.2.1, ?_⟩
      · show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.q.img
        rw [h14, h15]; exact hpacc.1
      · show V.acc s.regs.r14.toBitVec x.q.vi
        rw [h14]; exact hpacc.2.1
      · show RdOK s.regs.rdx.toBitVec ((utf8Bytes str).map UInt8.toBitVec).length
        rw [hdx, ho, hlen']; exact hrL.sub o _ (by omega)
    case hstk => exact stk_call hsp hstk
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (ap_end h14 h15 hkept hends (by xdrop_r9 hm')))
    case hret =>
      intro s' _
      simp only [paNStrCT, applyBCT, PaNStr.buf, utf8Bytes_r9]
      refine wpS_open4_r9 (fun p' img' vi' ids' hφ => ?_)
      obtain ⟨hentry, hok', hvok', hgr', hsa', hva', hia', hidk⟩ := hφ
      xrunH hk
      xcut (.ret ⟨img', vi', ids', (xwi x)⟩ p')
      · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hsaved, hrL, hstk, hdc⟩, step_name hplE hentry,
          ⟨hok', hvok', wok_name_r9 hpok.2.2 hentry⟩, ⟨?_, ?_, hia', hpacc.2.2.2⟩, hgr', LKeepCB.refl _, hidk⟩
        · rw [← h14, ← h15]; exact hsa'
        · rw [← h14]; exact hva'
      · simp only [FMem, PCells, wcells_r9, LCellsC_def, LCells_def]
        rw [← h14, ← h15, line_str_r9 x.base x.L hon hb, ← ho, ← hdx]
        xsep hm
  ·
    have hn28 : str.utf8ByteSize ≤ cap := sbuf_len_r9 hlok.sbuf hb hlen
    rw [sbuf_str_r9 (xwi x).sbase (xwi x).sbuf (n := str.utf8ByteSize) (by rw [hlok.sbuf]; exact hn28) hb, ← ho,
      ← hdx] at hmem ⊢
    xrunH hk
    xcallHe (hns_r9' hnstr) with (⟨x.p, x.q.img, x.q.vi, x.q.ids, idxVal x.idx, .str v1 str⟩ : ConLecheX86.F2.Prove.F1.Apply.Args V NameRec)
      (frame := F)
    case hd => omega
    case hmem =>
      simp only [lendC, aQ_r9, nsO_r9, utf8Bytes_r9, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      refine ⟨hpok.1, hpok.2.1, ?_, ?_, ?_⟩
      · show s.regs.rdi.toBitVec.toNat = _
        rw [hdi]; exact hw1
      · show s.regs.rsi.toBitVec.toNat = v1
        rw [hsi]; exact e1
      · show s.regs.rcx.toBitVec.toNat = ((utf8Bytes str).map UInt8.toBitVec).length
        rw [hcx, hlen']; exact e4
    case hacc =>
      refine ⟨?_, ?_, hpacc.2.2.1, ?_⟩
      · show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.q.img
        rw [h14, h15]; exact hpacc.1
      · show V.acc s.regs.r14.toBitVec x.q.vi
        rw [h14]; exact hpacc.2.1
      · show RdOK s.regs.rdx.toBitVec ((utf8Bytes str).map UInt8.toBitVec).length
        rw [hdx, ho, hlen']; exact RdOK.within_wr hlacc.2.2.1 (by rw [BitVec.sub_self, BitVec.toNat_zero]; omega)
    case hstk => exact stk_call hsp hstk
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (ap_end h14 h15 hkept hends (by xdrop_r9 hm')))
    case hret =>
      intro s' _
      simp only [lendC, aQB'_r9', nsO_r9, utf8Bytes_r9]
      refine wpS_open4l_r9 (fun p' img' vi' ids' hφ => ?_)
      obtain ⟨hentry, hok', hvok', hgr', hsa', hva', hia', hidk⟩ := hφ
      xrunH hk
      xcut (.ret ⟨img', vi', ids', (xwi x)⟩ p')
      · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hsaved, hrL, hstk, hdc⟩, step_name hplE hentry,
          ⟨hok', hvok', wok_name_r9 hpok.2.2 hentry⟩, ⟨?_, ?_, hia', hpacc.2.2.2⟩, hgr', LKeepCB.refl _, hidk⟩
        · rw [← h14, ← h15]; exact hsa'
        · rw [← h14]; exact hva'
      · simp only [FMem, PCells, wcells_r9, LCellsC_def, LCells_def]
        rw [← h14, ← h15, sbuf_str_r9 (xwi x).sbase (xwi x).sbuf (n := str.utf8ByteSize)
          (by rw [hlok.sbuf]; exact hn28) hb, ← ho, ← hdx]
        xsep hm

end ConLecheX86.F2.Prove.F1.Rn.PgApply
