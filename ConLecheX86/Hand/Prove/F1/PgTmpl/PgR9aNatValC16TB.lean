import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR9C16B
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgCutsC16TB
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR9LentC16TB
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR9EndC16TB
import ConLecheX86.F2.Prove.F10.PartTwinC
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
open ConLecheX86.Prove.F1 (line bytesU)
open ConLecheX86.Prove.F1.PgLine hiding W qw K pm FRegs FMem LInv R12 LAll PayPre OBase OVal LDone Cut cuts
open ConLecheX86.F2.Prove.Twin (applyBICT pgLineCT)

namespace ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC LKeepCB.toC lineFcB lineFcB_ro lineFcB_cells lineFcB_ok lineFcB_acc lineFcB_keep)  
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LOKc.toLOK LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)

variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

/-- Region `acall 15` (`pg_line__a_natval`): `pa_natval` on the literal's digits (in the line, or in STRBUF
lent read-only), to `ret` -- with the id image's places kept. -/
theorem r_acall_natval' {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.tail k) (room : Room) (dc : Nat)
    (hnatval : ∀ lr, (paNatValCT V lr).Meets dc (Kraken.Labels.label! "pa_natval"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.acall 15 g) := by
  xenter hk
  obtain ⟨⟨hfr, hinv, hpl, h12⟩, hdone, hw0, -, hfirst, hdi, hsi, hdx, hcx, hr8, hr9⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  obtain ⟨hpok, hpacc, hdec, hidx, hc, hnl, hkpI⟩ := hinv
  obtain ⟨hrec, hs16, hne0, hcls⟩ := hdone
  have hcode : plCode g.pl = 15 := by rw [← plAt_code_r9 hpl]; exact hw0
  obtain ⟨v1, hplE⟩ := pl_c15_r9 hcode
  have hsome : g.idx.isSome = true := idx_some_r9 (by rw [hcls, hcode]; decide)
  have hw1 : ConLecheX86.Prove.F1.wn g.wi.lr 1 = idxVal g.idx := by
    first | exact hidx.1 hsome (by rw [hcode]; decide) | exact hidx hsome (by rw [hcode]; decide) | exact hidx hsome
  rw [hplE] at hpl
  obtain ⟨-, str, hdv, e3, hsat⟩ := hpl
  have hlok : LOKc cap x.p g.wi := hpok.2.2.2
  have hlacc : LAccC cap t.regs.r14.toBitVec g.wi := hpacc.2.2.2.2
  have hlen : str.toUTF8.toList.length = str.utf8ByteSize := utf8_len_r9 str
  simp only [FMem, PCells, qw, wcells_r9, LCellsC_def, LCells_def] at hmem ⊢
  rw [← h14, ← h15] at hmem ⊢
  rcases hsat with ⟨o, ho, hon, hb⟩ | ⟨ho, hb⟩
  ·
    rw [line_str_r9 x.base x.L hon hb, ← ho, ← hsi] at hmem ⊢
    xrunH hk
    xcallHe (hnatval g.wi.lit) with
      (⟨x.p, x.q.img, x.q.vi, x.q.ids, idxVal g.idx, str.toUTF8.toList⟩ : ConLecheX86.F2.Prove.F1.Apply.Args V (List UInt8)) (frame := F)
    case hd => omega
    case hmem =>
      simp only [paNatValCT, applyBICT, PaNatVal.buf, PaNatVal.Bs, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      refine ⟨hpok.1, hpok.2.1, ?_, ?_, hlok.lit⟩
      · show s.regs.rdi.toBitVec.toNat = _
        rw [hdi]; exact hw1
      · show s.regs.rdx.toBitVec.toNat = str.toUTF8.toList.length
        rw [hdx, hlen]; exact e3
    case hacc =>
      refine ⟨?_, ?_, hpacc.2.2.1, ?_⟩
      · show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.q.img
        rw [h14, h15]; exact hpacc.1
      · show V.acc s.regs.r14.toBitVec x.q.vi
        rw [h14]; exact hpacc.2.1
      · show RdOK s.regs.rsi.toBitVec str.toUTF8.toList.length
        rw [hsi, ho, hlen]; exact hrL.sub o _ (by omega)
    case hstk => exact stk_call_r9 hsp hstk hdc
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (pg_end_r9' h14 h15 hkept hends (by xdrop_r9 hm')))
    case hret =>
      intro s' _
      simp only [paNatValCT, applyBICT, PaNatVal.buf, PaNatVal.Bs]
      refine wpS_open4_r9 (fun p' img' vi' ids' hφ => ?_)
      obtain ⟨hentry, hok', hvok', hgr', hsa', hva', hia', -, hidk⟩ := hφ
      have he := natent_r9 hdv hentry
      xrunH hk
      xcut (.ret ⟨img', vi', ids', g.wi⟩ p' g.s16 g.s24)
      · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩, hs16, step_expr_r9 hfirst hrec hplE he,
          ⟨hok', hvok', (W cap pre).keepE hpok.2.2 he⟩, ⟨?_, ?_, hia', hpacc.2.2.2⟩, hgr', hkpI, hidk⟩
        · rw [← h14, ← h15]; exact hsa'
        · rw [← h14]; exact hva'
      · simp only [FMem, PCells, wcells_r9, LCellsC_def, LCells_def]
        rw [← h14, ← h15, line_str_r9 x.base x.L hon hb, ← ho, ← hsi]
        xsep hm
  ·
    have hn28 : str.utf8ByteSize ≤ cap := sbuf_len_r9 hlok.sbuf hb hlen
    rw [sbuf_str_r9 g.wi.sbase g.wi.sbuf (n := str.utf8ByteSize) (by rw [hlok.sbuf]; exact hn28) hb, ← ho,
      ← hsi] at hmem ⊢
    xrunH hk
    xcallHe (hnv_r9' g.wi.lit (hnatval g.wi.lit)) with
      (⟨x.p, x.q.img, x.q.vi, x.q.ids, idxVal g.idx, str.toUTF8.toList⟩ : ConLecheX86.F2.Prove.F1.Apply.Args V (List UInt8)) (frame := F)
    case hd => omega
    case hmem =>
      simp only [lendC, aQ_r9, PaNatVal.Bs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      refine ⟨hpok.1, hpok.2.1, ?_, ?_, hlok.lit⟩
      · show s.regs.rdi.toBitVec.toNat = _
        rw [hdi]; exact hw1
      · show s.regs.rdx.toBitVec.toNat = str.toUTF8.toList.length
        rw [hdx, hlen]; exact e3
    case hacc =>
      refine ⟨?_, ?_, hpacc.2.2.1, ?_⟩
      · show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.q.img
        rw [h14, h15]; exact hpacc.1
      · show V.acc s.regs.r14.toBitVec x.q.vi
        rw [h14]; exact hpacc.2.1
      · show RdOK s.regs.rsi.toBitVec str.toUTF8.toList.length
        rw [hsi, ho, hlen]; exact RdOK.within_wr hlacc.2.2.1 (by rw [BitVec.sub_self, BitVec.toNat_zero]; omega)
    case hstk => exact stk_call_r9 hsp hstk hdc
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (pg_end_r9' h14 h15 hkept hends (by xdrop_r9 hm')))
    case hret =>
      intro s' _
      simp only [lendC, aQ'_r9', PaNatVal.Bs]
      refine wpS_open4l_r9 (fun p' img' vi' ids' hφ => ?_)
      obtain ⟨hentry, hok', hvok', hgr', hsa', hva', hia', -, hidk⟩ := hφ
      have he := natent_r9 hdv hentry
      xrunH hk
      xcut (.ret ⟨img', vi', ids', g.wi⟩ p' g.s16 g.s24)
      · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩, hs16, step_expr_r9 hfirst hrec hplE he,
          ⟨hok', hvok', (W cap pre).keepE hpok.2.2 he⟩, ⟨?_, ?_, hia', hpacc.2.2.2⟩, hgr', hkpI, hidk⟩
        · rw [← h14, ← h15]; exact hsa'
        · rw [← h14]; exact hva'
      · simp only [FMem, PCells, wcells_r9, LCellsC_def, LCells_def]
        rw [← h14, ← h15, sbuf_str_r9 g.wi.sbase g.wi.sbuf (n := str.utf8ByteSize)
          (by rw [hlok.sbuf]; exact hn28) hb, ← ho, ← hsi]
        xsep hm

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
