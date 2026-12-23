import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR9C16B
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgCutsC16TB
import ConLecheX86.F2.Prove.F10.PartTwinC
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR9EndC16TB
import ConLecheX86.F2.Prove.F1.MakerTwinsA
import ConLecheX86.F2.Prove.F1.TwinMakersD
import ConLecheX86.F2.Prove.F1.TwinMakersB
import ConLecheX86.F2.Prove.F1.TwinMakersC
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.FrViewC16
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.Prove.F1.PgTmplCode

open Kraken.X64

set_option autoImplicit false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines hiding streamM linesM lineStep headStep applyLineM_succ linesM_nil linesM_cons streamM_nil streamM_cons linesM_append streamM_append fold_cons loopM_rdSpec loopM_rdSpec_zero
open ConLecheX86.F2.Prove.F1.Lines
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.F2.Prove.F1.PgView
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LOKc.toLOK LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLeche
open ConLeche.Frontend hiding Field Field.of Field.check appFields axiomFields binderFields closeLine constFields cvFields decodeApp decodeAxiom decodeConst decodeDef decodeForall decodeIndCtor decodeIndRec decodeIndType decodeInductive decodeLam decodeLet decodeLine decodeLineMember decodeLineMembers decodeList decodeNumName decodeObject decodeOpaque decodeProj decodeQuot decodeRule decodeStrName decodeThm defFields indCtorFields indFields indRecFields indTypeFields letFields lineRecord_eq_some_iff numNameFields opaqueFields projFields quotFields ruleFields strNameFields thmFields
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs parseText)
open ConLecheX86.Prove.F1 (line bytesU)

open ConLecheX86.Prove.F1.PgLine hiding W qw K pm FRegs FMem LInv R12 LAll PayPre OBase OVal LDone Cut cuts

namespace ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC LKeepCB.toC lineFcB lineFcB_ro lineFcB_cells lineFcB_ok lineFcB_acc lineFcB_keep)  
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16

namespace Twin

variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

/-- Region `acall 13` (`pg_line__a_let`): `pa_let` on the line's record, to `ret`. -/
theorem r_acall_let' {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.tail k) (room : Room) (dc : Nat)
    (hlet : (PaLet.paLetCT V).Meets dc (Kraken.Labels.label! "pa_let"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.acall 13 g) := by
  xenter hk
  obtain ⟨⟨hfr, hinv, hpl, h12⟩, hdone, hw0, -, hfirst, hdi, hsi, hdx, hcx, hr8, hr9⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  obtain ⟨hpok, hpacc, hdec, hidx, hc, hnl, hkpI⟩ := hinv
  obtain ⟨hrec, hs16, hne0, hcls⟩ := hdone
  have hcode : plCode g.pl = 13 := by rw [← plAt_code_r9 hpl]; exact hw0
  obtain ⟨v1, v2, v3, v4, v5, hplE⟩ := pl_c13_r9 hcode
  have hsome : g.idx.isSome = true := idx_some_r9 (by rw [hcls, hcode]; decide)
  have hw1 : ConLecheX86.Prove.F1.wn g.wi.lr 1 = idxVal g.idx := by
    first | exact hidx.1 hsome (by rw [hcode]; decide) | exact hidx hsome (by rw [hcode]; decide) | exact hidx hsome
  rw [hplE] at hpl
  obtain ⟨-, -, e2, e3, e4, -⟩ := hpl
  simp only [FMem, PCells, qw] at hmem ⊢
  rw [← h14, ← h15] at hmem ⊢
  xrun hk
  xcallHe hlet with (⟨x.p, x.q.img, x.q.vi, x.q.ids, idxVal g.idx, .letE v1 v2 v3 v4 v5⟩ : ConLecheX86.F2.Prove.F1.Apply.Args V ExprRec)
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
  case hstk => exact stk_call_r9 hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (pg_end_r9' h14 h15 hkept hends (by xdrop_r9 hm')))
  case hret =>
    intro s' _
    simp only [PaLet.paLetCT, ConLecheX86.F2.Prove.Twin.applyCT]
    refine wpS_open4_r9 (fun p' img' vi' ids' hφ => ?_)
    obtain ⟨hentry, hok', hvok', hgr', hsa', hva', hia', hidk⟩ := hφ
    xrun hk
    xcut (.ret ⟨img', vi', ids', g.wi⟩ p' g.s16 g.s24)
    · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩, hs16, step_expr_r9 hfirst hrec hplE hentry,
        ⟨hok', hvok', (W cap pre).keepE hpok.2.2 hentry⟩, ⟨?_, ?_, hia', hpacc.2.2.2⟩, hgr', hkpI, hidk⟩
      · rw [← h14, ← h15]; exact hsa'
      · rw [← h14]; exact hva'
    · simp only [FMem, PCells]
      rw [← h14, ← h15]
      xsep hm

/-- Region `acall 14` (`pg_line__a_proj`): `pa_proj` on the line's record, to `ret`. -/
theorem r_acall_proj' {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.tail k) (room : Room) (dc : Nat)
    (hproj : (PaProj.paProjCT V).Meets dc (Kraken.Labels.label! "pa_proj"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.acall 14 g) := by
  xenter hk
  obtain ⟨⟨hfr, hinv, hpl, h12⟩, hdone, hw0, -, hfirst, hdi, hsi, hdx, hcx, hr8, hr9⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  obtain ⟨hpok, hpacc, hdec, hidx, hc, hnl, hkpI⟩ := hinv
  obtain ⟨hrec, hs16, hne0, hcls⟩ := hdone
  have hcode : plCode g.pl = 14 := by rw [← plAt_code_r9 hpl]; exact hw0
  obtain ⟨v1, v2, v3, hplE⟩ := pl_c14_r9 hcode
  have hsome : g.idx.isSome = true := idx_some_r9 (by rw [hcls, hcode]; decide)
  have hw1 : ConLecheX86.Prove.F1.wn g.wi.lr 1 = idxVal g.idx := by
    first | exact hidx.1 hsome (by rw [hcode]; decide) | exact hidx hsome (by rw [hcode]; decide) | exact hidx hsome
  rw [hplE] at hpl
  obtain ⟨-, e1, e2, e3⟩ := hpl
  simp only [FMem, PCells, qw] at hmem ⊢
  rw [← h14, ← h15] at hmem ⊢
  xrun hk
  xcallHe hproj with (⟨x.p, x.q.img, x.q.vi, x.q.ids, idxVal g.idx, .proj v1 v2 v3⟩ : ConLecheX86.F2.Prove.F1.Apply.Args V ExprRec)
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
  case hstk => exact stk_call_r9 hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (pg_end_r9' h14 h15 hkept hends (by xdrop_r9 hm')))
  case hret =>
    intro s' _
    simp only [PaProj.paProjCT, ConLecheX86.F2.Prove.Twin.applyCT]
    refine wpS_open4_r9 (fun p' img' vi' ids' hφ => ?_)
    obtain ⟨hentry, hok', hvok', hgr', hsa', hva', hia', hidk⟩ := hφ
    xrun hk
    xcut (.ret ⟨img', vi', ids', g.wi⟩ p' g.s16 g.s24)
    · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩, hs16, step_expr_r9 hfirst hrec hplE hentry,
        ⟨hok', hvok', (W cap pre).keepE hpok.2.2 hentry⟩, ⟨?_, ?_, hia', hpacc.2.2.2⟩, hgr', hkpI, hidk⟩
      · rw [← h14, ← h15]; exact hsa'
      · rw [← h14]; exact hva'
    · simp only [FMem, PCells]
      rw [← h14, ← h15]
      xsep hm

/-- Region `acall 9` (`pg_line__a_const`): `pa_const` on the level ids in LISTBUF, to `ret`. -/
theorem r_acall_const' {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.tail k) (room : Room) (dc : Nat)
    (hconst : (PaConst.paConstCT V).Meets dc (Kraken.Labels.label! "pa_const"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.acall 9 g) := by
  xenter hk
  obtain ⟨⟨hfr, hinv, hpl, h12⟩, hdone, hw0, -, hfirst, hdi, hsi, hdx, hcx, hr8, hr9⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  obtain ⟨hpok, hpacc, hdec, hidx, hc, hnl, hkpI⟩ := hinv
  obtain ⟨hrec, hs16, hne0, hcls⟩ := hdone
  have hcode : plCode g.pl = 9 := by rw [← plAt_code_r9 hpl]; exact hw0
  obtain ⟨v1, us, hplE⟩ := pl_c9_r9 hcode
  have hsome : g.idx.isSome = true := idx_some_r9 (by rw [hcls, hcode]; decide)
  have hw1 : ConLecheX86.Prove.F1.wn g.wi.lr 1 = idxVal g.idx := by
    first | exact hidx.1 hsome (by rw [hcode]; decide) | exact hidx hsome (by rw [hcode]; decide) | exact hidx hsome
  rw [hplE] at hpl
  obtain ⟨-, e2, hcnt, hus, o, ho, hon, hW⟩ := hpl
  have hlok : LOKc cap x.p g.wi := hpok.2.2.2
  have hlacc : LAccC cap t.regs.r14.toBitVec g.wi := hpacc.2.2.2.2
  obtain ⟨hn, hb64⟩ := hlok.areas.1
  have hLW : WrOK g.wi.c.LA.b (8 * g.wi.c.LA.W.length) := hlacc.2.1.2.2.1.1
  have hon' : o + us.length ≤ g.wi.c.LA.W.length := by omega
  simp only [FMem, PCells, qw, wcells_r9, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def] at hmem ⊢
  rw [← h14, ← h15] at hmem ⊢
  rw [lw_split_r9 g.wi.c.LA.b g.wi.c.LA.W hon', hW, ← ho, ← hdx] at hmem ⊢
  xrun hk
  xcallHe hconst with (⟨x.p, x.q.img, x.q.vi, x.q.ids, idxVal g.idx, .const v1 us⟩ : ConLecheX86.F2.Prove.F1.Apply.Args V ExprRec)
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
  case hstk => exact stk_call_r9 hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (pg_end_r9' h14 h15 hkept hends (by xdrop_r9 hm')))
  case hret =>
    intro s' _
    simp only [PaConst.paConstCT, ConLecheX86.F2.Prove.Twin.applyBCT, PaConst.bufOut]
    refine wpS_open4_r9 (fun p' img' vi' ids' hφ => ?_)
    obtain ⟨hentry, hok', hvok', hgr', hsa', hva', hia', hidk⟩ := hφ
    refine wpS_words_r9 (by omega) (fun ws hws => ?_)
    have hlen := lw_len_r9 g.wi.c.LA.W ws hon' hws
    have hk' := (W cap pre).keepE hpok.2.2 hentry
    xrun hk
    xcut (.ret ⟨img', vi', ids', wiC_r9 g.wi (g.wi.c.LA.W.take o ++ (ws ++ (g.wi.c.LA.W.drop o).drop us.length))⟩
      p' g.s16 g.s24)
    · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩, hs16, step_expr_r9 hfirst hrec hplE hentry,
        ⟨hok', hvok', hk'.1, lok_wiC_r9 hk'.2 hlen⟩, ⟨?_, ?_, hia', hpacc.2.2.2.1, lacc_wiC_r9 hpacc.2.2.2.2 hlen⟩,
        hgr', hkpI, hidk⟩
      · rw [← h14, ← h15]; exact hsa'
      · rw [← h14]; exact hva'
    · simp only [FMem, PCells, wcells_r9, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, xcap_wiC_r9]
      simp only [wiC_r9]
      rw [← h14, ← h15, hlen, lw_join_r9 g.wi.c.LA.b g.wi.c.LA.W ws hon' hws, ← ho, ← hdx]
      xsep hm

end Twin

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
