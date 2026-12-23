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

/-- Region `acall 8` (`pg_apply__a_sort`): `pa_sort` on the line's record, to `ret`. -/
theorem r_sort {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (hsort : (PaSort.paSortCT V).Meets dc (Kraken.Labels.label! "pa_sort"))
    (x : ApArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V cap pre room dc x R ra t).Region ((pgApplyCT V cap pre room).Outcome (dc + 16) x R ra t)
      (.acall 8) := by
  xenter hk
  obtain ⟨⟨hfr, hrecAt, hpok, hpacc⟩, hw0, -, hdi, hsi, hdx, hcx, hr8, hr9⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hsaved, hrL, hstk, hdc⟩ := hfr'
  have hpl := hrecAt.words
  have hcls := hrecAt.code
  have hcode : plCode x.pl = 8 := by rw [← plAt_code_r9 hpl]; exact hw0
  obtain ⟨v1, hplE⟩ := pl_c8_r9 hcode
  have hsome : x.idx.isSome = true := idx_some_r9 (by rw [hcls, hcode]; decide)
  have hw1 : wn (xwi x).lr 1 = idxVal x.idx := hrecAt.word1 hsome
  rw [hplE] at hpl
  obtain ⟨-, e1⟩ := hpl
  simp only [FMem, PCells, xq] at hmem ⊢
  rw [← h14, ← h15] at hmem ⊢
  xrun hk
  xcallHe hsort with (⟨x.p, x.q.img, x.q.vi, x.q.ids, idxVal x.idx, .sort v1⟩ : ConLecheX86.F2.Prove.F1.Apply.Args V ExprRec)
    (frame := F)
  case hd => omega
  case hmem =>
    simp only [PaSort.paSortCT, ConLecheX86.F2.Prove.Twin.applyCT, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨hpok.1, hpok.2.1, ?_, ?_⟩
    · show s.regs.rdi.toBitVec.toNat = _
      rw [hdi]; exact hw1
    · show s.regs.rsi.toBitVec.toNat = v1
      rw [hsi]; exact e1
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
    simp only [PaSort.paSortCT, ConLecheX86.F2.Prove.Twin.applyCT]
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

/-- Region `acall 10` (`pg_apply__a_app`): `pa_app` on the line's record, to `ret`. -/
theorem r_app {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (happ : (PaApp.paAppCT V).Meets dc (Kraken.Labels.label! "pa_app"))
    (x : ApArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V cap pre room dc x R ra t).Region ((pgApplyCT V cap pre room).Outcome (dc + 16) x R ra t)
      (.acall 10) := by
  xenter hk
  obtain ⟨⟨hfr, hrecAt, hpok, hpacc⟩, hw0, -, hdi, hsi, hdx, hcx, hr8, hr9⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hsaved, hrL, hstk, hdc⟩ := hfr'
  have hpl := hrecAt.words
  have hcls := hrecAt.code
  have hcode : plCode x.pl = 10 := by rw [← plAt_code_r9 hpl]; exact hw0
  obtain ⟨v1, v2, hplE⟩ := pl_c10_r9 hcode
  have hsome : x.idx.isSome = true := idx_some_r9 (by rw [hcls, hcode]; decide)
  have hw1 : wn (xwi x).lr 1 = idxVal x.idx := hrecAt.word1 hsome
  rw [hplE] at hpl
  obtain ⟨-, e1, e2⟩ := hpl
  simp only [FMem, PCells, xq] at hmem ⊢
  rw [← h14, ← h15] at hmem ⊢
  xrun hk
  xcallHe happ with (⟨x.p, x.q.img, x.q.vi, x.q.ids, idxVal x.idx, .app v1 v2⟩ : ConLecheX86.F2.Prove.F1.Apply.Args V ExprRec)
    (frame := F)
  case hd => omega
  case hmem =>
    simp only [PaApp.paAppCT, ConLecheX86.F2.Prove.Twin.applyCT, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨hpok.1, hpok.2.1, ?_, ?_, ?_⟩
    · show s.regs.rdi.toBitVec.toNat = _
      rw [hdi]; exact hw1
    · show s.regs.rsi.toBitVec.toNat = v1
      rw [hsi]; exact e1
    · show s.regs.rdx.toBitVec.toNat = v2
      rw [hdx]; exact e2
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
    simp only [PaApp.paAppCT, ConLecheX86.F2.Prove.Twin.applyCT]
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

/-- Region `acall 11` (`pg_apply__a_lam`): `pa_lam` on the line's record, to `ret`. -/
theorem r_lam {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (hlam : (PaLam.paLamCT V).Meets dc (Kraken.Labels.label! "pa_lam"))
    (x : ApArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V cap pre room dc x R ra t).Region ((pgApplyCT V cap pre room).Outcome (dc + 16) x R ra t)
      (.acall 11) := by
  xenter hk
  obtain ⟨⟨hfr, hrecAt, hpok, hpacc⟩, hw0, -, hdi, hsi, hdx, hcx, hr8, hr9⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hsaved, hrL, hstk, hdc⟩ := hfr'
  have hpl := hrecAt.words
  have hcls := hrecAt.code
  have hcode : plCode x.pl = 11 := by rw [← plAt_code_r9 hpl]; exact hw0
  obtain ⟨v1, v2, v3, v4, hplE⟩ := pl_c11_r9 hcode
  have hsome : x.idx.isSome = true := idx_some_r9 (by rw [hcls, hcode]; decide)
  have hw1 : wn (xwi x).lr 1 = idxVal x.idx := hrecAt.word1 hsome
  rw [hplE] at hpl
  obtain ⟨-, -, -, e3, e4⟩ := hpl
  simp only [FMem, PCells, xq] at hmem ⊢
  rw [← h14, ← h15] at hmem ⊢
  xrun hk
  xcallHe hlam with (⟨x.p, x.q.img, x.q.vi, x.q.ids, idxVal x.idx, .lam v1 v2 v3 v4⟩ : ConLecheX86.F2.Prove.F1.Apply.Args V ExprRec)
    (frame := F)
  case hd => omega
  case hmem =>
    simp only [PaLam.paLamCT, ConLecheX86.F2.Prove.Twin.applyCT, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨hpok.1, hpok.2.1, ?_, ?_, ?_⟩
    · show s.regs.rdi.toBitVec.toNat = _
      rw [hdi]; exact hw1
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
    simp only [PaLam.paLamCT, ConLecheX86.F2.Prove.Twin.applyCT]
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

/-- Region `acall 12` (`pg_apply__a_pi`): `pa_pi` on the line's record, to `ret`. -/
theorem r_pi {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (hpi : (PaPi.paPiCT V).Meets dc (Kraken.Labels.label! "pa_pi"))
    (x : ApArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V cap pre room dc x R ra t).Region ((pgApplyCT V cap pre room).Outcome (dc + 16) x R ra t)
      (.acall 12) := by
  xenter hk
  obtain ⟨⟨hfr, hrecAt, hpok, hpacc⟩, hw0, -, hdi, hsi, hdx, hcx, hr8, hr9⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hsaved, hrL, hstk, hdc⟩ := hfr'
  have hpl := hrecAt.words
  have hcls := hrecAt.code
  have hcode : plCode x.pl = 12 := by rw [← plAt_code_r9 hpl]; exact hw0
  obtain ⟨v1, v2, v3, v4, hplE⟩ := pl_c12_r9 hcode
  have hsome : x.idx.isSome = true := idx_some_r9 (by rw [hcls, hcode]; decide)
  have hw1 : wn (xwi x).lr 1 = idxVal x.idx := hrecAt.word1 hsome
  rw [hplE] at hpl
  obtain ⟨-, -, -, e3, e4⟩ := hpl
  simp only [FMem, PCells, xq] at hmem ⊢
  rw [← h14, ← h15] at hmem ⊢
  xrun hk
  xcallHe hpi with (⟨x.p, x.q.img, x.q.vi, x.q.ids, idxVal x.idx, .forallE v1 v2 v3 v4⟩ : ConLecheX86.F2.Prove.F1.Apply.Args V ExprRec)
    (frame := F)
  case hd => omega
  case hmem =>
    simp only [PaPi.paPiCT, ConLecheX86.F2.Prove.Twin.applyCT, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨hpok.1, hpok.2.1, ?_, ?_, ?_⟩
    · show s.regs.rdi.toBitVec.toNat = _
      rw [hdi]; exact hw1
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
    simp only [PaPi.paPiCT, ConLecheX86.F2.Prove.Twin.applyCT]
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

end ConLecheX86.F2.Prove.F1.Rn.PgApply
