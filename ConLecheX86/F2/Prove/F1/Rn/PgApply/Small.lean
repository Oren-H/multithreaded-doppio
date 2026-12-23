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

/-- Region `acall 2` (`pg_apply__a_nnum`): `pa_nnum` on the line's record, to `ret`. -/
theorem r_nnum {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (hnnum : (ConLecheX86.F2.Prove.Twin.applyCT V nameEntryMkF2 PaNNum.regs).Meets dc (Kraken.Labels.label! "pa_nnum"))
    (x : ApArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V cap pre room dc x R ra t).Region ((pgApplyCT V cap pre room).Outcome (dc + 16) x R ra t)
      (.acall 2) := by
  xenter hk
  obtain ⟨⟨hfr, hrecAt, hpok, hpacc⟩, hw0, -, hdi, hsi, hdx, hcx, hr8, hr9⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hsaved, hrL, hstk, hdc⟩ := hfr'
  have hpl := hrecAt.words
  have hcls := hrecAt.code
  have hcode : plCode x.pl = 2 := by rw [← plAt_code_r9 hpl]; exact hw0
  obtain ⟨v1, v2, hplE⟩ := pl_c2_r9 hcode
  have hsome : x.idx.isSome = true := idx_some_r9 (by rw [hcls, hcode]; decide)
  have hw1 : wn (xwi x).lr 1 = idxVal x.idx := hrecAt.word1 hsome
  rw [hplE] at hpl
  obtain ⟨-, e1, e2⟩ := hpl
  simp only [FMem, PCells, xq] at hmem ⊢
  rw [← h14, ← h15] at hmem ⊢
  xrun hk
  xcallHe hnnum with (⟨x.p, x.q.img, x.q.vi, x.q.ids, idxVal x.idx, .num v1 v2⟩ : ConLecheX86.F2.Prove.F1.Apply.Args V NameRec)
    (frame := F)
  case hd => omega
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Twin.applyCT, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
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
    simp only [ConLecheX86.F2.Prove.Twin.applyCT]
    refine wpS_open4_r9 (fun p' img' vi' ids' hφ => ?_)
    obtain ⟨hentry, hok', hvok', hgr', hsa', hva', hia', hidk⟩ := hφ
    xrun hk
    xcut (.ret ⟨img', vi', ids', (xwi x)⟩ p')
    · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hsaved, hrL, hstk, hdc⟩, step_name hplE hentry,
        ⟨hok', hvok', wok_name_r9 hpok.2.2 hentry⟩, ⟨?_, ?_, hia', hpacc.2.2.2⟩, hgr', LKeepCB.refl _, hidk⟩
      · rw [← h14, ← h15]; exact hsa'
      · rw [← h14]; exact hva'
    · simp only [FMem, PCells]
      rw [← h14, ← h15]
      xsep hm

/-- Region `acall 3` (`pg_apply__a_lsucc`): `pa_lsucc` on the line's record, to `ret`. -/
theorem r_lsucc {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (hlsucc : (ConLecheX86.F2.Prove.Twin.applyCT V levelEntryF2 PaLSucc.regs).Meets dc (Kraken.Labels.label! "pa_lsucc"))
    (x : ApArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V cap pre room dc x R ra t).Region ((pgApplyCT V cap pre room).Outcome (dc + 16) x R ra t)
      (.acall 3) := by
  xenter hk
  obtain ⟨⟨hfr, hrecAt, hpok, hpacc⟩, hw0, -, hdi, hsi, hdx, hcx, hr8, hr9⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hsaved, hrL, hstk, hdc⟩ := hfr'
  have hpl := hrecAt.words
  have hcls := hrecAt.code
  have hcode : plCode x.pl = 3 := by rw [← plAt_code_r9 hpl]; exact hw0
  obtain ⟨v1, hplE⟩ := pl_c3_r9 hcode
  have hsome : x.idx.isSome = true := idx_some_r9 (by rw [hcls, hcode]; decide)
  have hw1 : wn (xwi x).lr 1 = idxVal x.idx := hrecAt.word1 hsome
  rw [hplE] at hpl
  obtain ⟨-, e1⟩ := hpl
  simp only [FMem, PCells, xq] at hmem ⊢
  rw [← h14, ← h15] at hmem ⊢
  xrun hk
  xcallHe hlsucc with (⟨x.p, x.q.img, x.q.vi, x.q.ids, idxVal x.idx, .succ v1⟩ : ConLecheX86.F2.Prove.F1.Apply.Args V LevelRec)
    (frame := F)
  case hd => omega
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Twin.applyCT, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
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
    simp only [ConLecheX86.F2.Prove.Twin.applyCT]
    refine wpS_open4_r9 (fun p' img' vi' ids' hφ => ?_)
    obtain ⟨hentry, hok', hvok', hgr', hsa', hva', hia', hidk⟩ := hφ
    xrun hk
    xcut (.ret ⟨img', vi', ids', (xwi x)⟩ p')
    · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hsaved, hrL, hstk, hdc⟩, step_level hplE hentry,
        ⟨hok', hvok', wok_level_r9 hpok.2.2 hentry⟩, ⟨?_, ?_, hia', hpacc.2.2.2⟩, hgr', LKeepCB.refl _, hidk⟩
      · rw [← h14, ← h15]; exact hsa'
      · rw [← h14]; exact hva'
    · simp only [FMem, PCells]
      rw [← h14, ← h15]
      xsep hm

/-- Region `acall 4` (`pg_apply__a_lmax`): `pa_lmax` on the line's record, to `ret`. -/
theorem r_lmax {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (hlmax : (ConLecheX86.F2.Prove.Twin.applyCT V levelEntryF2 PaLMax.regs).Meets dc (Kraken.Labels.label! "pa_lmax"))
    (x : ApArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V cap pre room dc x R ra t).Region ((pgApplyCT V cap pre room).Outcome (dc + 16) x R ra t)
      (.acall 4) := by
  xenter hk
  obtain ⟨⟨hfr, hrecAt, hpok, hpacc⟩, hw0, -, hdi, hsi, hdx, hcx, hr8, hr9⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hsaved, hrL, hstk, hdc⟩ := hfr'
  have hpl := hrecAt.words
  have hcls := hrecAt.code
  have hcode : plCode x.pl = 4 := by rw [← plAt_code_r9 hpl]; exact hw0
  obtain ⟨v1, v2, hplE⟩ := pl_c4_r9 hcode
  have hsome : x.idx.isSome = true := idx_some_r9 (by rw [hcls, hcode]; decide)
  have hw1 : wn (xwi x).lr 1 = idxVal x.idx := hrecAt.word1 hsome
  rw [hplE] at hpl
  obtain ⟨-, e1, e2⟩ := hpl
  simp only [FMem, PCells, xq] at hmem ⊢
  rw [← h14, ← h15] at hmem ⊢
  xrun hk
  xcallHe hlmax with (⟨x.p, x.q.img, x.q.vi, x.q.ids, idxVal x.idx, .max v1 v2⟩ : ConLecheX86.F2.Prove.F1.Apply.Args V LevelRec)
    (frame := F)
  case hd => omega
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Twin.applyCT, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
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
    simp only [ConLecheX86.F2.Prove.Twin.applyCT]
    refine wpS_open4_r9 (fun p' img' vi' ids' hφ => ?_)
    obtain ⟨hentry, hok', hvok', hgr', hsa', hva', hia', hidk⟩ := hφ
    xrun hk
    xcut (.ret ⟨img', vi', ids', (xwi x)⟩ p')
    · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hsaved, hrL, hstk, hdc⟩, step_level hplE hentry,
        ⟨hok', hvok', wok_level_r9 hpok.2.2 hentry⟩, ⟨?_, ?_, hia', hpacc.2.2.2⟩, hgr', LKeepCB.refl _, hidk⟩
      · rw [← h14, ← h15]; exact hsa'
      · rw [← h14]; exact hva'
    · simp only [FMem, PCells]
      rw [← h14, ← h15]
      xsep hm

/-- Region `acall 5` (`pg_apply__a_limax`): `pa_limax` on the line's record, to `ret`. -/
theorem r_limax {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (hlimax : (ConLecheX86.F2.Prove.Twin.applyCT V levelEntryF2 PaLIMax.regs).Meets dc (Kraken.Labels.label! "pa_limax"))
    (x : ApArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V cap pre room dc x R ra t).Region ((pgApplyCT V cap pre room).Outcome (dc + 16) x R ra t)
      (.acall 5) := by
  xenter hk
  obtain ⟨⟨hfr, hrecAt, hpok, hpacc⟩, hw0, -, hdi, hsi, hdx, hcx, hr8, hr9⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hsaved, hrL, hstk, hdc⟩ := hfr'
  have hpl := hrecAt.words
  have hcls := hrecAt.code
  have hcode : plCode x.pl = 5 := by rw [← plAt_code_r9 hpl]; exact hw0
  obtain ⟨v1, v2, hplE⟩ := pl_c5_r9 hcode
  have hsome : x.idx.isSome = true := idx_some_r9 (by rw [hcls, hcode]; decide)
  have hw1 : wn (xwi x).lr 1 = idxVal x.idx := hrecAt.word1 hsome
  rw [hplE] at hpl
  obtain ⟨-, e1, e2⟩ := hpl
  simp only [FMem, PCells, xq] at hmem ⊢
  rw [← h14, ← h15] at hmem ⊢
  xrun hk
  xcallHe hlimax with (⟨x.p, x.q.img, x.q.vi, x.q.ids, idxVal x.idx, .imax v1 v2⟩ : ConLecheX86.F2.Prove.F1.Apply.Args V LevelRec)
    (frame := F)
  case hd => omega
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Twin.applyCT, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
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
    simp only [ConLecheX86.F2.Prove.Twin.applyCT]
    refine wpS_open4_r9 (fun p' img' vi' ids' hφ => ?_)
    obtain ⟨hentry, hok', hvok', hgr', hsa', hva', hia', hidk⟩ := hφ
    xrun hk
    xcut (.ret ⟨img', vi', ids', (xwi x)⟩ p')
    · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hsaved, hrL, hstk, hdc⟩, step_level hplE hentry,
        ⟨hok', hvok', wok_level_r9 hpok.2.2 hentry⟩, ⟨?_, ?_, hia', hpacc.2.2.2⟩, hgr', LKeepCB.refl _, hidk⟩
      · rw [← h14, ← h15]; exact hsa'
      · rw [← h14]; exact hva'
    · simp only [FMem, PCells]
      rw [← h14, ← h15]
      xsep hm

/-- Region `acall 6` (`pg_apply__a_lparam`): `pa_lparam` on the line's record, to `ret`. -/
theorem r_lparam {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (hlparam : (ConLecheX86.F2.Prove.Twin.applyCT V levelEntryF2 PaLParam.regs).Meets dc (Kraken.Labels.label! "pa_lparam"))
    (x : ApArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V cap pre room dc x R ra t).Region ((pgApplyCT V cap pre room).Outcome (dc + 16) x R ra t)
      (.acall 6) := by
  xenter hk
  obtain ⟨⟨hfr, hrecAt, hpok, hpacc⟩, hw0, -, hdi, hsi, hdx, hcx, hr8, hr9⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hsaved, hrL, hstk, hdc⟩ := hfr'
  have hpl := hrecAt.words
  have hcls := hrecAt.code
  have hcode : plCode x.pl = 6 := by rw [← plAt_code_r9 hpl]; exact hw0
  obtain ⟨v1, hplE⟩ := pl_c6_r9 hcode
  have hsome : x.idx.isSome = true := idx_some_r9 (by rw [hcls, hcode]; decide)
  have hw1 : wn (xwi x).lr 1 = idxVal x.idx := hrecAt.word1 hsome
  rw [hplE] at hpl
  obtain ⟨-, e1⟩ := hpl
  simp only [FMem, PCells, xq] at hmem ⊢
  rw [← h14, ← h15] at hmem ⊢
  xrun hk
  xcallHe hlparam with (⟨x.p, x.q.img, x.q.vi, x.q.ids, idxVal x.idx, .param v1⟩ : ConLecheX86.F2.Prove.F1.Apply.Args V LevelRec)
    (frame := F)
  case hd => omega
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Twin.applyCT, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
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
    simp only [ConLecheX86.F2.Prove.Twin.applyCT]
    refine wpS_open4_r9 (fun p' img' vi' ids' hφ => ?_)
    obtain ⟨hentry, hok', hvok', hgr', hsa', hva', hia', hidk⟩ := hφ
    xrun hk
    xcut (.ret ⟨img', vi', ids', (xwi x)⟩ p')
    · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hsaved, hrL, hstk, hdc⟩, step_level hplE hentry,
        ⟨hok', hvok', wok_level_r9 hpok.2.2 hentry⟩, ⟨?_, ?_, hia', hpacc.2.2.2⟩, hgr', LKeepCB.refl _, hidk⟩
      · rw [← h14, ← h15]; exact hsa'
      · rw [← h14]; exact hva'
    · simp only [FMem, PCells]
      rw [← h14, ← h15]
      xsep hm

/-- Region `acall 7` (`pg_apply__a_bvar`): `pa_bvar` on the line's record, to `ret`. -/
theorem r_bvar {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (hbvar : (ConLecheX86.F2.Prove.Twin.applyCT V exprEntryF2 PaBVar.regs).Meets dc (Kraken.Labels.label! "pa_bvar"))
    (x : ApArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V cap pre room dc x R ra t).Region ((pgApplyCT V cap pre room).Outcome (dc + 16) x R ra t)
      (.acall 7) := by
  xenter hk
  obtain ⟨⟨hfr, hrecAt, hpok, hpacc⟩, hw0, -, hdi, hsi, hdx, hcx, hr8, hr9⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hsaved, hrL, hstk, hdc⟩ := hfr'
  have hpl := hrecAt.words
  have hcls := hrecAt.code
  have hcode : plCode x.pl = 7 := by rw [← plAt_code_r9 hpl]; exact hw0
  obtain ⟨v1, hplE⟩ := pl_c7_r9 hcode
  have hsome : x.idx.isSome = true := idx_some_r9 (by rw [hcls, hcode]; decide)
  have hw1 : wn (xwi x).lr 1 = idxVal x.idx := hrecAt.word1 hsome
  rw [hplE] at hpl
  obtain ⟨-, e1⟩ := hpl
  simp only [FMem, PCells, xq] at hmem ⊢
  rw [← h14, ← h15] at hmem ⊢
  xrun hk
  xcallHe hbvar with (⟨x.p, x.q.img, x.q.vi, x.q.ids, idxVal x.idx, .bvar v1⟩ : ConLecheX86.F2.Prove.F1.Apply.Args V ExprRec)
    (frame := F)
  case hd => omega
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Twin.applyCT, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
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
    simp only [ConLecheX86.F2.Prove.Twin.applyCT]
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
