import ConLecheX86.Prove.F1.PaApp
import ConLecheX86.F2.Prove.F1.ApplySteps
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Link2
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F10.PartTwinC
import ConLecheX86.Prove.F1.PaBVar
import ConLecheX86.F2.Prove.F1.ApplySteps2F104
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Prove.F1.ApplyLN
import ConLecheX86.Prove.F1.PaLIMax
import ConLecheX86.F2.Prove.F1.PaConst
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Prove.F1.PaPi
import ConLecheX86.Prove.F1.PaProj
import ConLecheX86.Prove.F1.PaSort
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.Prove.F1.PaStrVal
import ConLecheX86.F2.Prove.F1.ApplyStepsWalk02
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Prove.F1.ApplyB
import ConLecheX86.Prove.F1.ApplyB
import ConLecheX86.Prove.Store.GenMakers
import ConLecheX86.Prove.F1.PaLMax
import ConLecheX86.Prove.F1.PaLParam
import ConLecheX86.Prove.F1.PaLSucc
import ConLecheX86.Prove.F1.PaLam
import ConLecheX86.Prove.F1.PaLet
import ConLecheX86.Prove.F1.PaNNum
import ConLecheX86.Prove.F1.PaNStr
import ConLecheX86.F2.Prove.F1.PaNatVal
import ConLecheX86.F2.Prove.F1.Gap.PgCuts
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgR9C16B
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgR9EndC16TB

open Kraken.X64

set_option autoImplicit false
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
open ConLecheX86.Prove.F1.PgLine hiding W

namespace ConLecheX86.F2.Prove.F1.Gap.PgL
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl ConLecheX86.Hand.Prove.F1.PgTmplCode
open_if_ns ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open ConLecheX86.Model.Renum (RenMap renLine)
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC lineFcB lineFcB_ro)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

/-- Region `acall 8` (`pg_line__a_sort`): `pa_sort` on the line's record, to `ret`. -/
theorem r_acall_sort' {k : Nat} (hk : XInfixAt tail k) (room : Room) (dc : Nat)
    (hsort : (paSortCT V).Meets dc (Kraken.Labels.label! "pa_sort"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.acall 8 g) := by
  xenter hk
  obtain ⟨⟨hfr, hinv, hpl, h12⟩, hdone, hw0, -, hfirst, hdi, hsi, hdx, hcx, hr8, hr9⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  obtain ⟨hpok, hpacc, hdec, hidx, hc, hnl, hkpI⟩ := hinv
  obtain ⟨⟨M, hrec, hsame⟩, hs16, hne0, hcls⟩ := hdone
  have hcode : plCode g.pl = 8 := by rw [← plAt_code_r9 hpl]; exact hw0
  obtain ⟨v1, hplE⟩ := pl_c8_r9 hcode
  have hsome : g.idx.isSome = true := idx_some_r9 (by rw [hcls, hcode]; decide)
  have hw1 : ConLecheX86.Prove.F1.wn g.wi.lr 1 = idxVal g.idx := by
    first | exact hidx.1 hsome (by rw [hcode]; decide) | exact hidx hsome (by rw [hcode]; decide) | exact hidx hsome
  rw [hplE] at hpl hsame
  obtain ⟨-, e1⟩ := hpl
  simp only [FMem, PCells, qw] at hmem ⊢
  rw [← h14, ← h15] at hmem ⊢
  xrun hk
  xcallHe hsort with (⟨x.p, x.q.img, x.q.vi, g.wi.ids, idxVal g.idx, .sort v1, M⟩ : Args V ExprRec)
    (frame := F)
  case hd => omega
  case hmem =>
    simp only [paSortCT, applyCT, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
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
    simp only [paSortCT, applyCT]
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

/-- Region `acall 10` (`pg_line__a_app`): `pa_app` on the line's record, to `ret`. -/
theorem r_acall_app' {k : Nat} (hk : XInfixAt tail k) (room : Room) (dc : Nat)
    (happ : (paAppCT V).Meets dc (Kraken.Labels.label! "pa_app"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.acall 10 g) := by
  xenter hk
  obtain ⟨⟨hfr, hinv, hpl, h12⟩, hdone, hw0, -, hfirst, hdi, hsi, hdx, hcx, hr8, hr9⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  obtain ⟨hpok, hpacc, hdec, hidx, hc, hnl, hkpI⟩ := hinv
  obtain ⟨⟨M, hrec, hsame⟩, hs16, hne0, hcls⟩ := hdone
  have hcode : plCode g.pl = 10 := by rw [← plAt_code_r9 hpl]; exact hw0
  obtain ⟨v1, v2, hplE⟩ := pl_c10_r9 hcode
  have hsome : g.idx.isSome = true := idx_some_r9 (by rw [hcls, hcode]; decide)
  have hw1 : ConLecheX86.Prove.F1.wn g.wi.lr 1 = idxVal g.idx := by
    first | exact hidx.1 hsome (by rw [hcode]; decide) | exact hidx hsome (by rw [hcode]; decide) | exact hidx hsome
  rw [hplE] at hpl hsame
  obtain ⟨-, e1, e2⟩ := hpl
  simp only [FMem, PCells, qw] at hmem ⊢
  rw [← h14, ← h15] at hmem ⊢
  xrun hk
  xcallHe happ with (⟨x.p, x.q.img, x.q.vi, g.wi.ids, idxVal g.idx, .app v1 v2, M⟩ : Args V ExprRec)
    (frame := F)
  case hd => omega
  case hmem =>
    simp only [paAppCT, applyCT, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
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
    simp only [paAppCT, applyCT]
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

/-- Region `acall 11` (`pg_line__a_lam`): `pa_lam` on the line's record, to `ret`. -/
theorem r_acall_lam' {k : Nat} (hk : XInfixAt tail k) (room : Room) (dc : Nat)
    (hlam : (paLamCT V).Meets dc (Kraken.Labels.label! "pa_lam"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.acall 11 g) := by
  xenter hk
  obtain ⟨⟨hfr, hinv, hpl, h12⟩, hdone, hw0, -, hfirst, hdi, hsi, hdx, hcx, hr8, hr9⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  obtain ⟨hpok, hpacc, hdec, hidx, hc, hnl, hkpI⟩ := hinv
  obtain ⟨⟨M, hrec, hsame⟩, hs16, hne0, hcls⟩ := hdone
  have hcode : plCode g.pl = 11 := by rw [← plAt_code_r9 hpl]; exact hw0
  obtain ⟨v1, v2, v3, v4, hplE⟩ := pl_c11_r9 hcode
  have hsome : g.idx.isSome = true := idx_some_r9 (by rw [hcls, hcode]; decide)
  have hw1 : ConLecheX86.Prove.F1.wn g.wi.lr 1 = idxVal g.idx := by
    first | exact hidx.1 hsome (by rw [hcode]; decide) | exact hidx hsome (by rw [hcode]; decide) | exact hidx hsome
  rw [hplE] at hpl hsame
  obtain ⟨-, -, -, e3, e4⟩ := hpl
  simp only [FMem, PCells, qw] at hmem ⊢
  rw [← h14, ← h15] at hmem ⊢
  xrun hk
  xcallHe hlam with (⟨x.p, x.q.img, x.q.vi, g.wi.ids, idxVal g.idx, .lam v1 v2 v3 v4, M⟩ : Args V ExprRec)
    (frame := F)
  case hd => omega
  case hmem =>
    simp only [paLamCT, applyCT, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨hpok.1, hpok.2.1, ?_, ⟨?_, ?_⟩, hsame⟩
    · show s.regs.rdi.toBitVec.toNat = _
      rw [hdi]; exact hw1
    · show s.regs.rcx.toBitVec.toNat = v3
      rw [hcx]; exact e3
    · show s.regs.r8.toBitVec.toNat = v4
      rw [hr8]; exact e4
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
    simp only [paLamCT, applyCT]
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

/-- Region `acall 12` (`pg_line__a_pi`): `pa_pi` on the line's record, to `ret`. -/
theorem r_acall_pi' {k : Nat} (hk : XInfixAt tail k) (room : Room) (dc : Nat)
    (hpi : (paPiCT V).Meets dc (Kraken.Labels.label! "pa_pi"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.acall 12 g) := by
  xenter hk
  obtain ⟨⟨hfr, hinv, hpl, h12⟩, hdone, hw0, -, hfirst, hdi, hsi, hdx, hcx, hr8, hr9⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  obtain ⟨hpok, hpacc, hdec, hidx, hc, hnl, hkpI⟩ := hinv
  obtain ⟨⟨M, hrec, hsame⟩, hs16, hne0, hcls⟩ := hdone
  have hcode : plCode g.pl = 12 := by rw [← plAt_code_r9 hpl]; exact hw0
  obtain ⟨v1, v2, v3, v4, hplE⟩ := pl_c12_r9 hcode
  have hsome : g.idx.isSome = true := idx_some_r9 (by rw [hcls, hcode]; decide)
  have hw1 : ConLecheX86.Prove.F1.wn g.wi.lr 1 = idxVal g.idx := by
    first | exact hidx.1 hsome (by rw [hcode]; decide) | exact hidx hsome (by rw [hcode]; decide) | exact hidx hsome
  rw [hplE] at hpl hsame
  obtain ⟨-, -, -, e3, e4⟩ := hpl
  simp only [FMem, PCells, qw] at hmem ⊢
  rw [← h14, ← h15] at hmem ⊢
  xrun hk
  xcallHe hpi with (⟨x.p, x.q.img, x.q.vi, g.wi.ids, idxVal g.idx, .forallE v1 v2 v3 v4, M⟩ : Args V ExprRec)
    (frame := F)
  case hd => omega
  case hmem =>
    simp only [paPiCT, applyCT, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨hpok.1, hpok.2.1, ?_, ⟨?_, ?_⟩, hsame⟩
    · show s.regs.rdi.toBitVec.toNat = _
      rw [hdi]; exact hw1
    · show s.regs.rcx.toBitVec.toNat = v3
      rw [hcx]; exact e3
    · show s.regs.r8.toBitVec.toNat = v4
      rw [hr8]; exact e4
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
    simp only [paPiCT, applyCT]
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
