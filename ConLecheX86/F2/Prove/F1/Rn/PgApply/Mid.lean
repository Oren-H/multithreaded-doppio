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

/-- Region `acall 13` (`pg_apply__a_let`): `pa_let` on the line's record, to `ret`. -/
theorem r_let {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (hlet : (PaLet.paLetCT V).Meets dc (Kraken.Labels.label! "pa_let"))
    (x : ApArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V cap pre room dc x R ra t).Region ((pgApplyCT V cap pre room).Outcome (dc + 16) x R ra t)
      (.acall 13) := by
  xenter hk
  obtain ⟨⟨hfr, hrecAt, hpok, hpacc⟩, hw0, -, hdi, hsi, hdx, hcx, hr8, hr9⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hsaved, hrL, hstk, hdc⟩ := hfr'
  have hpl := hrecAt.words
  have hcls := hrecAt.code
  have hcode : plCode x.pl = 13 := by rw [← plAt_code_r9 hpl]; exact hw0
  obtain ⟨v1, v2, v3, v4, v5, hplE⟩ := pl_c13_r9 hcode
  have hsome : x.idx.isSome = true := idx_some_r9 (by rw [hcls, hcode]; decide)
  have hw1 : wn (xwi x).lr 1 = idxVal x.idx := hrecAt.word1 hsome
  rw [hplE] at hpl
  obtain ⟨-, -, e2, e3, e4, -⟩ := hpl
  simp only [FMem, PCells, xq] at hmem ⊢
  rw [← h14, ← h15] at hmem ⊢
  xrun hk
  xcallHe hlet with (⟨x.p, x.q.img, x.q.vi, x.q.ids, idxVal x.idx, .letE v1 v2 v3 v4 v5⟩ : ConLecheX86.F2.Prove.F1.Apply.Args V ExprRec)
    (frame := F)
  case hd => omega
  case hmem =>
    simp only [PaLet.paLetCT, ConLecheX86.F2.Prove.Twin.applyCT, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨hpok.1, hpok.2.1, ?_, ?_, ?_, ?_⟩
    · show s.regs.rdi.toBitVec.toNat = _
      rw [hdi]; exact hw1
    · show s.regs.rdx.toBitVec.toNat = v2
      rw [hdx]; exact e2
    · show s.regs.rcx.toBitVec.toNat = v3
      rw [hcx]; exact e3
    · show s.regs.r8.toBitVec.toNat = v4
      rw [hr8]; exact e4
  case hacc =>
    show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.q.img ∧ V.acc s.regs.r14.toBitVec x.q.vi ∧
      IdAcc x.q.ids
    rw [h14, h15]; exact ⟨hpacc.1, hpacc.2.1, hpacc.2.2.1⟩
  case hstk => exact stk_call hsp hstk
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (ap_end h14 h15 hkept hends (by xdrop_r9 hm')))
  case hret =>
    intro s' _
    simp only [PaLet.paLetCT, ConLecheX86.F2.Prove.Twin.applyCT]
    refine wpS_open4_r9 (fun p' img' vi' ids' hφ => ?_)
    obtain ⟨hentry, hok', hvok', hgr', hsa', hva', hia', hidk⟩ := hφ
    xrun hk
    xcut (.ret ⟨img', vi', ids', (xwi x)⟩ p')
    · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hsaved, hrL, hstk, hdc⟩, step_expr hplE hentry,
        ⟨hok', hvok', (W cap pre).keepE hpok.2.2 hentry⟩, ⟨?_, ?_, hia', hpacc.2.2.2⟩, hgr', LKeepCB.refl _, hidk⟩
      · rw [← h14, ← h15]; exact hsa'
      · rw [← h14]; exact hva'
    · simp only [FMem, PCells]
      rw [← h14, ← h15]
      xsep hm

/-- Region `acall 14` (`pg_apply__a_proj`): `pa_proj` on the line's record, to `ret`. -/
theorem r_proj {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (hproj : (PaProj.paProjCT V).Meets dc (Kraken.Labels.label! "pa_proj"))
    (x : ApArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V cap pre room dc x R ra t).Region ((pgApplyCT V cap pre room).Outcome (dc + 16) x R ra t)
      (.acall 14) := by
  xenter hk
  obtain ⟨⟨hfr, hrecAt, hpok, hpacc⟩, hw0, -, hdi, hsi, hdx, hcx, hr8, hr9⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hsaved, hrL, hstk, hdc⟩ := hfr'
  have hpl := hrecAt.words
  have hcls := hrecAt.code
  have hcode : plCode x.pl = 14 := by rw [← plAt_code_r9 hpl]; exact hw0
  obtain ⟨v1, v2, v3, hplE⟩ := pl_c14_r9 hcode
  have hsome : x.idx.isSome = true := idx_some_r9 (by rw [hcls, hcode]; decide)
  have hw1 : wn (xwi x).lr 1 = idxVal x.idx := hrecAt.word1 hsome
  rw [hplE] at hpl
  obtain ⟨-, e1, e2, e3⟩ := hpl
  simp only [FMem, PCells, xq] at hmem ⊢
  rw [← h14, ← h15] at hmem ⊢
  xrun hk
  xcallHe hproj with (⟨x.p, x.q.img, x.q.vi, x.q.ids, idxVal x.idx, .proj v1 v2 v3⟩ : ConLecheX86.F2.Prove.F1.Apply.Args V ExprRec)
    (frame := F)
  case hd => omega
  case hmem =>
    simp only [PaProj.paProjCT, ConLecheX86.F2.Prove.Twin.applyCT, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨hpok.1, hpok.2.1, ?_, ?_, ?_, ?_⟩
    · show s.regs.rdi.toBitVec.toNat = _
      rw [hdi]; exact hw1
    · show s.regs.rsi.toBitVec.toNat = v1
      rw [hsi]; exact e1
    · show s.regs.rdx.toBitVec.toNat = v2
      rw [hdx]; exact e2
    · show s.regs.rcx.toBitVec.toNat = v3
      rw [hcx]; exact e3
  case hacc =>
    show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.q.img ∧ V.acc s.regs.r14.toBitVec x.q.vi ∧
      IdAcc x.q.ids
    rw [h14, h15]; exact ⟨hpacc.1, hpacc.2.1, hpacc.2.2.1⟩
  case hstk => exact stk_call hsp hstk
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (ap_end h14 h15 hkept hends (by xdrop_r9 hm')))
  case hret =>
    intro s' _
    simp only [PaProj.paProjCT, ConLecheX86.F2.Prove.Twin.applyCT]
    refine wpS_open4_r9 (fun p' img' vi' ids' hφ => ?_)
    obtain ⟨hentry, hok', hvok', hgr', hsa', hva', hia', hidk⟩ := hφ
    xrun hk
    xcut (.ret ⟨img', vi', ids', (xwi x)⟩ p')
    · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hsaved, hrL, hstk, hdc⟩, step_expr hplE hentry,
        ⟨hok', hvok', (W cap pre).keepE hpok.2.2 hentry⟩, ⟨?_, ?_, hia', hpacc.2.2.2⟩, hgr', LKeepCB.refl _, hidk⟩
      · rw [← h14, ← h15]; exact hsa'
      · rw [← h14]; exact hva'
    · simp only [FMem, PCells]
      rw [← h14, ← h15]
      xsep hm

/-- Region `acall 9` (`pg_apply__a_const`): `pa_const` on the level ids in LISTBUF, to `ret`. -/
theorem r_const {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (hconst : (PaConst.paConstCT V).Meets dc (Kraken.Labels.label! "pa_const"))
    (x : ApArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V cap pre room dc x R ra t).Region ((pgApplyCT V cap pre room).Outcome (dc + 16) x R ra t)
      (.acall 9) := by
  xenter hk
  obtain ⟨⟨hfr, hrecAt, hpok, hpacc⟩, hw0, -, hdi, hsi, hdx, hcx, hr8, hr9⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hsaved, hrL, hstk, hdc⟩ := hfr'
  have hpl := hrecAt.words
  have hcls := hrecAt.code
  have hcode : plCode x.pl = 9 := by rw [← plAt_code_r9 hpl]; exact hw0
  obtain ⟨v1, us, hplE⟩ := pl_c9_r9 hcode
  have hsome : x.idx.isSome = true := idx_some_r9 (by rw [hcls, hcode]; decide)
  have hw1 : wn (xwi x).lr 1 = idxVal x.idx := hrecAt.word1 hsome
  rw [hplE] at hpl
  obtain ⟨-, e2, hcnt, hus, o, ho, hon, hW⟩ := hpl
  have hlok : LOKc cap x.p (xwi x) := hpok.2.2.2
  have hlacc : LAccC cap t.regs.r14.toBitVec (xwi x) := hpacc.2.2.2.2
  obtain ⟨hn, hb64⟩ := hlok.areas.1
  have hLW : WrOK (xwi x).c.LA.b (8 * (xwi x).c.LA.W.length) := hlacc.2.1.2.2.1.1
  have hon' : o + us.length ≤ (xwi x).c.LA.W.length := by omega
  simp only [FMem, PCells, xq, wcells_r9, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def] at hmem ⊢
  rw [← h14, ← h15] at hmem ⊢
  rw [lw_split_r9 (xwi x).c.LA.b (xwi x).c.LA.W hon', hW, ← ho, ← hdx] at hmem ⊢
  xrun hk
  xcallHe hconst with (⟨x.p, x.q.img, x.q.vi, x.q.ids, idxVal x.idx, .const v1 us⟩ : ConLecheX86.F2.Prove.F1.Apply.Args V ExprRec)
    (frame := F)
  case hd => omega
  case hmem =>
    simp only [PaConst.paConstCT, ConLecheX86.F2.Prove.Twin.applyBCT, PaConst.buf, PaConst.ids64, callEntry, MachineData.noMem,
      Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨hpok.1, hpok.2.1, ?_, ?_, ?_, ?_, hus⟩
    · show s.regs.rdi.toBitVec.toNat = _
      rw [hdi]; exact hw1
    · show s.regs.rsi.toBitVec.toNat = v1
      rw [hsi]; exact e2
    · show s.regs.rcx.toBitVec.toNat = us.length
      rw [hcx]; exact hcnt
    · omega
  case hacc =>
    refine ⟨?_, ?_, hpacc.2.2.1, ?_⟩
    · show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.q.img
      rw [h14, h15]; exact hpacc.1
    · show V.acc s.regs.r14.toBitVec x.q.vi
      rw [h14]; exact hpacc.2.1
    · show WrOK s.regs.rdx.toBitVec (8 * us.length)
      rw [hdx, ho]; exact hLW.sub (8 * o) (8 * us.length) (by omega)
  case hstk => exact stk_call hsp hstk
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (ap_end h14 h15 hkept hends (by xdrop_r9 hm')))
  case hret =>
    intro s' _
    simp only [PaConst.paConstCT, ConLecheX86.F2.Prove.Twin.applyBCT, PaConst.bufOut]
    refine wpS_open4_r9 (fun p' img' vi' ids' hφ => ?_)
    obtain ⟨hentry, hok', hvok', hgr', hsa', hva', hia', hidk⟩ := hφ
    refine wpS_words_r9 (by omega) (fun ws hws => ?_)
    have hlen := lw_len_r9 (xwi x).c.LA.W ws hon' hws
    have hk' := (W cap pre).keepE hpok.2.2 hentry
    xrun hk
    xcut (.ret ⟨img', vi', ids', wiC_r9 (xwi x) ((xwi x).c.LA.W.take o ++ (ws ++ ((xwi x).c.LA.W.drop o).drop us.length))⟩
      p')
    · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hsaved, hrL, hstk, hdc⟩, step_expr hplE hentry,
        ⟨hok', hvok', hk'.1, lok_wiC_r9 hk'.2 hlen⟩, ⟨?_, ?_, hia', hpacc.2.2.2.1, lacc_wiC_r9 hpacc.2.2.2.2 hlen⟩,
        hgr', LKeepCB.refl _, hidk⟩
      · rw [← h14, ← h15]; exact hsa'
      · rw [← h14]; exact hva'
    · simp only [FMem, PCells, wcells_r9, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, xcap_wiC_r9]
      simp only [wiC_r9]
      rw [← h14, ← h15, hlen, lw_join_r9 (xwi x).c.LA.b (xwi x).c.LA.W ws hon' hws, ← ho, ← hdx]
      xsep hm

end ConLecheX86.F2.Prove.F1.Rn.PgApply
