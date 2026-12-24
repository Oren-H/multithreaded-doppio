import ConLecheX86.F2.Prove.F1.Gap.PgCuts
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgR9C16B
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgR9EndC16TB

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
open ConLecheX86.Prove.F1 (line bytesU)
open ConLecheX86.Prove.F1.PgLine hiding W

namespace ConLecheX86.F2.Prove.F1.Gap.PgL
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl ConLecheX86.Hand.Prove.F1.PgTmplCode
open_if_ns ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open ConLecheX86.Model.Renum (RenMap renLine)
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC lineFcB lineFcB_ro)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

/-- Region `acall 2` (`pg_line__a_nnum`): `pa_nnum` on the line's record, to `ret`. -/
theorem r_acall_nnum' {k : Nat} (hk : XInfixAt tail k) (room : Room) (dc : Nat)
    (hnnum : (applyCT V .name nameEntryMkF2 PaNNum.regs).Meets dc (Kraken.Labels.label! "pa_nnum"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.acall 2 g) := by
  xenter hk
  obtain ⟨⟨hfr, hinv, hpl, h12⟩, hdone, hw0, -, hfirst, hdi, hsi, hdx, hcx, hr8, hr9⟩ := hpre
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
  simp only [FMem, PCells, qw] at hmem ⊢
  rw [← h14, ← h15] at hmem ⊢
  xrun hk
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
    xrun hk
    xcut (.ret ⟨img', vi', ids', g.wi.toLImg⟩ p' g.s16 g.s24)
    · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩, hs16, step_name_r9 hfirst hrec hkpI.2.1.m hentry,
        ⟨hok', hvok', wok_name_r9 hpok.2.2 hentry⟩, ⟨?_, ?_, hia', hpacc.2.2.2⟩, hgr', hkpI.1, hkpI.2.1.then hidk⟩
      · rw [← h14, ← h15]; exact hsa'
      · rw [← h14]; exact hva'
    · simp only [FMem, PCells]
      rw [← h14, ← h15]
      xsep hm

/-- Region `acall 3` (`pg_line__a_lsucc`): `pa_lsucc` on the line's record, to `ret`. -/
theorem r_acall_lsucc' {k : Nat} (hk : XInfixAt tail k) (room : Room) (dc : Nat)
    (hlsucc : (applyCT V .level levelEntryF2 PaLSucc.regs).Meets dc (Kraken.Labels.label! "pa_lsucc"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.acall 3 g) := by
  xenter hk
  obtain ⟨⟨hfr, hinv, hpl, h12⟩, hdone, hw0, -, hfirst, hdi, hsi, hdx, hcx, hr8, hr9⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  obtain ⟨hpok, hpacc, hdec, hidx, hc, hnl, hkpI⟩ := hinv
  obtain ⟨⟨M, hrec, hsame⟩, hs16, hne0, hcls⟩ := hdone
  have hcode : plCode g.pl = 3 := by rw [← plAt_code_r9 hpl]; exact hw0
  obtain ⟨v1, hplE⟩ := pl_c3_r9 hcode
  have hsome : g.idx.isSome = true := idx_some_r9 (by rw [hcls, hcode]; decide)
  have hw1 : ConLecheX86.Prove.F1.wn g.wi.lr 1 = idxVal g.idx := by
    first | exact hidx.1 hsome (by rw [hcode]; decide) | exact hidx hsome (by rw [hcode]; decide) | exact hidx hsome
  rw [hplE] at hpl hsame
  obtain ⟨-, e1⟩ := hpl
  simp only [FMem, PCells, qw] at hmem ⊢
  rw [← h14, ← h15] at hmem ⊢
  xrun hk
  xcallHe hlsucc with (⟨x.p, x.q.img, x.q.vi, g.wi.ids, idxVal g.idx, .succ v1, M⟩ : Args V LevelRec)
    (frame := F)
  case hd => omega
  case hmem =>
    simp only [applyCT, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨hpok.1, hpok.2.1, ?_, ?_, hsame⟩
    · show s.regs.rdi.toBitVec.toNat = _
      rw [hdi]; exact hw1
    · show s.regs.rsi.toBitVec.toNat = v1
      rw [hsi]; exact e1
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
    xrun hk
    xcut (.ret ⟨img', vi', ids', g.wi.toLImg⟩ p' g.s16 g.s24)
    · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩, hs16, step_level_r9 hfirst hrec hkpI.2.1.m hentry,
        ⟨hok', hvok', wok_level_r9 hpok.2.2 hentry⟩, ⟨?_, ?_, hia', hpacc.2.2.2⟩, hgr', hkpI.1, hkpI.2.1.then hidk⟩
      · rw [← h14, ← h15]; exact hsa'
      · rw [← h14]; exact hva'
    · simp only [FMem, PCells]
      rw [← h14, ← h15]
      xsep hm

/-- Region `acall 4` (`pg_line__a_lmax`): `pa_lmax` on the line's record, to `ret`. -/
theorem r_acall_lmax' {k : Nat} (hk : XInfixAt tail k) (room : Room) (dc : Nat)
    (hlmax : (applyCT V .level levelEntryF2 PaLMax.regs).Meets dc (Kraken.Labels.label! "pa_lmax"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.acall 4 g) := by
  xenter hk
  obtain ⟨⟨hfr, hinv, hpl, h12⟩, hdone, hw0, -, hfirst, hdi, hsi, hdx, hcx, hr8, hr9⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  obtain ⟨hpok, hpacc, hdec, hidx, hc, hnl, hkpI⟩ := hinv
  obtain ⟨⟨M, hrec, hsame⟩, hs16, hne0, hcls⟩ := hdone
  have hcode : plCode g.pl = 4 := by rw [← plAt_code_r9 hpl]; exact hw0
  obtain ⟨v1, v2, hplE⟩ := pl_c4_r9 hcode
  have hsome : g.idx.isSome = true := idx_some_r9 (by rw [hcls, hcode]; decide)
  have hw1 : ConLecheX86.Prove.F1.wn g.wi.lr 1 = idxVal g.idx := by
    first | exact hidx.1 hsome (by rw [hcode]; decide) | exact hidx hsome (by rw [hcode]; decide) | exact hidx hsome
  rw [hplE] at hpl hsame
  obtain ⟨-, e1, e2⟩ := hpl
  simp only [FMem, PCells, qw] at hmem ⊢
  rw [← h14, ← h15] at hmem ⊢
  xrun hk
  xcallHe hlmax with (⟨x.p, x.q.img, x.q.vi, g.wi.ids, idxVal g.idx, .max v1 v2, M⟩ : Args V LevelRec)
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
    xrun hk
    xcut (.ret ⟨img', vi', ids', g.wi.toLImg⟩ p' g.s16 g.s24)
    · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩, hs16, step_level_r9 hfirst hrec hkpI.2.1.m hentry,
        ⟨hok', hvok', wok_level_r9 hpok.2.2 hentry⟩, ⟨?_, ?_, hia', hpacc.2.2.2⟩, hgr', hkpI.1, hkpI.2.1.then hidk⟩
      · rw [← h14, ← h15]; exact hsa'
      · rw [← h14]; exact hva'
    · simp only [FMem, PCells]
      rw [← h14, ← h15]
      xsep hm

/-- Region `acall 5` (`pg_line__a_limax`): `pa_limax` on the line's record, to `ret`. -/
theorem r_acall_limax' {k : Nat} (hk : XInfixAt tail k) (room : Room) (dc : Nat)
    (hlimax : (applyCT V .level levelEntryF2 PaLIMax.regs).Meets dc (Kraken.Labels.label! "pa_limax"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.acall 5 g) := by
  xenter hk
  obtain ⟨⟨hfr, hinv, hpl, h12⟩, hdone, hw0, -, hfirst, hdi, hsi, hdx, hcx, hr8, hr9⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  obtain ⟨hpok, hpacc, hdec, hidx, hc, hnl, hkpI⟩ := hinv
  obtain ⟨⟨M, hrec, hsame⟩, hs16, hne0, hcls⟩ := hdone
  have hcode : plCode g.pl = 5 := by rw [← plAt_code_r9 hpl]; exact hw0
  obtain ⟨v1, v2, hplE⟩ := pl_c5_r9 hcode
  have hsome : g.idx.isSome = true := idx_some_r9 (by rw [hcls, hcode]; decide)
  have hw1 : ConLecheX86.Prove.F1.wn g.wi.lr 1 = idxVal g.idx := by
    first | exact hidx.1 hsome (by rw [hcode]; decide) | exact hidx hsome (by rw [hcode]; decide) | exact hidx hsome
  rw [hplE] at hpl hsame
  obtain ⟨-, e1, e2⟩ := hpl
  simp only [FMem, PCells, qw] at hmem ⊢
  rw [← h14, ← h15] at hmem ⊢
  xrun hk
  xcallHe hlimax with (⟨x.p, x.q.img, x.q.vi, g.wi.ids, idxVal g.idx, .imax v1 v2, M⟩ : Args V LevelRec)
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
    xrun hk
    xcut (.ret ⟨img', vi', ids', g.wi.toLImg⟩ p' g.s16 g.s24)
    · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩, hs16, step_level_r9 hfirst hrec hkpI.2.1.m hentry,
        ⟨hok', hvok', wok_level_r9 hpok.2.2 hentry⟩, ⟨?_, ?_, hia', hpacc.2.2.2⟩, hgr', hkpI.1, hkpI.2.1.then hidk⟩
      · rw [← h14, ← h15]; exact hsa'
      · rw [← h14]; exact hva'
    · simp only [FMem, PCells]
      rw [← h14, ← h15]
      xsep hm

/-- Region `acall 6` (`pg_line__a_lparam`): `pa_lparam` on the line's record, to `ret`. -/
theorem r_acall_lparam' {k : Nat} (hk : XInfixAt tail k) (room : Room) (dc : Nat)
    (hlparam : (applyCT V .level levelEntryF2 PaLParam.regs).Meets dc (Kraken.Labels.label! "pa_lparam"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.acall 6 g) := by
  xenter hk
  obtain ⟨⟨hfr, hinv, hpl, h12⟩, hdone, hw0, -, hfirst, hdi, hsi, hdx, hcx, hr8, hr9⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  obtain ⟨hpok, hpacc, hdec, hidx, hc, hnl, hkpI⟩ := hinv
  obtain ⟨⟨M, hrec, hsame⟩, hs16, hne0, hcls⟩ := hdone
  have hcode : plCode g.pl = 6 := by rw [← plAt_code_r9 hpl]; exact hw0
  obtain ⟨v1, hplE⟩ := pl_c6_r9 hcode
  have hsome : g.idx.isSome = true := idx_some_r9 (by rw [hcls, hcode]; decide)
  have hw1 : ConLecheX86.Prove.F1.wn g.wi.lr 1 = idxVal g.idx := by
    first | exact hidx.1 hsome (by rw [hcode]; decide) | exact hidx hsome (by rw [hcode]; decide) | exact hidx hsome
  rw [hplE] at hpl hsame
  obtain ⟨-, e1⟩ := hpl
  simp only [FMem, PCells, qw] at hmem ⊢
  rw [← h14, ← h15] at hmem ⊢
  xrun hk
  xcallHe hlparam with (⟨x.p, x.q.img, x.q.vi, g.wi.ids, idxVal g.idx, .param v1, M⟩ : Args V LevelRec)
    (frame := F)
  case hd => omega
  case hmem =>
    simp only [applyCT, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨hpok.1, hpok.2.1, ?_, ?_, hsame⟩
    · show s.regs.rdi.toBitVec.toNat = _
      rw [hdi]; exact hw1
    · show s.regs.rsi.toBitVec.toNat = v1
      rw [hsi]; exact e1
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
    xrun hk
    xcut (.ret ⟨img', vi', ids', g.wi.toLImg⟩ p' g.s16 g.s24)
    · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩, hs16, step_level_r9 hfirst hrec hkpI.2.1.m hentry,
        ⟨hok', hvok', wok_level_r9 hpok.2.2 hentry⟩, ⟨?_, ?_, hia', hpacc.2.2.2⟩, hgr', hkpI.1, hkpI.2.1.then hidk⟩
      · rw [← h14, ← h15]; exact hsa'
      · rw [← h14]; exact hva'
    · simp only [FMem, PCells]
      rw [← h14, ← h15]
      xsep hm

/-- Region `acall 7` (`pg_line__a_bvar`): `pa_bvar` on the line's record, to `ret`. -/
theorem r_acall_bvar' {k : Nat} (hk : XInfixAt tail k) (room : Room) (dc : Nat)
    (hbvar : (applyCT V .expr exprEntryF2 PaBVar.regs).Meets dc (Kraken.Labels.label! "pa_bvar"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.acall 7 g) := by
  xenter hk
  obtain ⟨⟨hfr, hinv, hpl, h12⟩, hdone, hw0, -, hfirst, hdi, hsi, hdx, hcx, hr8, hr9⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  obtain ⟨hpok, hpacc, hdec, hidx, hc, hnl, hkpI⟩ := hinv
  obtain ⟨⟨M, hrec, hsame⟩, hs16, hne0, hcls⟩ := hdone
  have hcode : plCode g.pl = 7 := by rw [← plAt_code_r9 hpl]; exact hw0
  obtain ⟨v1, hplE⟩ := pl_c7_r9 hcode
  have hsome : g.idx.isSome = true := idx_some_r9 (by rw [hcls, hcode]; decide)
  have hw1 : ConLecheX86.Prove.F1.wn g.wi.lr 1 = idxVal g.idx := by
    first | exact hidx.1 hsome (by rw [hcode]; decide) | exact hidx hsome (by rw [hcode]; decide) | exact hidx hsome
  rw [hplE] at hpl hsame
  obtain ⟨-, e1⟩ := hpl
  simp only [FMem, PCells, qw] at hmem ⊢
  rw [← h14, ← h15] at hmem ⊢
  xrun hk
  xcallHe hbvar with (⟨x.p, x.q.img, x.q.vi, g.wi.ids, idxVal g.idx, .bvar v1, M⟩ : Args V ExprRec)
    (frame := F)
  case hd => omega
  case hmem =>
    simp only [applyCT, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨hpok.1, hpok.2.1, ?_, ?_, hsame⟩
    · show s.regs.rdi.toBitVec.toNat = _
      rw [hdi]; exact hw1
    · show s.regs.rsi.toBitVec.toNat = v1
      rw [hsi]; exact e1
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
    xrun hk
    xcut (.ret ⟨img', vi', ids', g.wi.toLImg⟩ p' g.s16 g.s24)
    · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩, hs16, step_expr_r9 hfirst hrec hkpI.2.1.m hentry,
        ⟨hok', hvok', wok_expr_g hpok.2.2 hentry⟩, ⟨?_, ?_, hia', hpacc.2.2.2⟩, hgr', hkpI.1, hkpI.2.1.then hidk⟩
      · rw [← h14, ← h15]; exact hsa'
      · rw [← h14]; exact hva'
    · simp only [FMem, PCells]
      rw [← h14, ← h15]
      xsep hm

end ConLecheX86.F2.Prove.F1.Gap.PgL
