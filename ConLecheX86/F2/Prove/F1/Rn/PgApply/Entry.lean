import ConLecheX86.F2.Prove.F1.Rn.PgApply.Cuts
import ConLecheX86.F2.Prove.F1.MakerTwinsA
import ConLecheX86.F2.Prove.F1.TwinMakersD
import ConLecheX86.F2.Prove.F1.TwinMakersC
import ConLecheX86.F2.Prove.F1.TwinMakersB
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR8C16B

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

variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

omit [XHost] in
/-- The grant below the entry's `rsp` `r`, as the cuts hold it. -/
theorem grant_entry (r : BitVec 64) (dc : Nat) (hd : dc + 16 < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 (dc + 16)) (dc + 16) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ memRegion (r - 16#64 - BitVec.ofNat 64 dc) dc) := by
  have h := grant_frame (r - 8#64) dc hd
  rwa [show r - 8#64 + 8#64 = r by bv_omega, show r - 8#64 - 8#64 = r - 16#64 by bv_omega] at h

theorem pre_en (room : Room) (x : ApArgs V cap pre) (t : MachineData) :
    (pgApplyCT V cap pre room).pre x t.noMem =
      ((x.base ↦ᵣ x.L) ∗ PCells V (W cap pre) t.regs.r15.toBitVec t.regs.r14.toBitVec (xq x)) := rfl

/-- The cuts' memory at the frame of the entry's `rsp` `r`. -/
theorem fmem_entry (dc : Nat) (x : ApArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData)
    (q : PImg V (W cap pre)) (r : BitVec 64) :
    FMem V cap pre dc x R ra t q (r - 8#64) =
      ((r ↦₆₄ ra.toBitVec) ∗ memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 ∗
        memRegion (r - 16#64 - BitVec.ofNat 64 dc) dc ∗
        (((x.base ↦ᵣ x.L) ∗ PCells V (W cap pre) t.regs.r15.toBitVec t.regs.r14.toBitVec q) ∗ R)) := by
  rw [FMem, show r - 8#64 + 8#64 = r by bv_omega, show r - 8#64 - 8#64 = r - 16#64 by bv_omega]

set_option maxHeartbeats 4000000 in
/-- Region `entry`. -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (hdecl : PaDecl.declC.Meets dc (Kraken.Labels.label! "pa_decl"))
    (hroom : ∀ ds dh, room ds dh = true)
    (x : ApArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V cap pre room dc x R ra t).Region ((pgApplyCT V cap pre room).Outcome (dc + 16) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hdi, hrecAt0, h23, hpok0⟩, ⟨hrL, hpacc0⟩, hstk, hdc⟩ := hpre
  have hrecAt : RecAt x.base x.L (xwi x) x.pl x.idx := hrecAt0
  have hpok : POK V (W cap pre) x.p (xq x) := hpok0
  rw [hsp] at hstk
  have h14 : s.regs.r14 = t.regs.r14 := hsaved.2.2.2.2.1
  have h15 : s.regs.r15 = t.regs.r15 := hsaved.2.2.2.2.2
  have hpacc : PAcc V (W cap pre) t.regs.r15.toBitVec t.regs.r14.toBitVec (xq x) := by
    rw [← h14, ← h15]; exact hpacc0
  have hstk' := hstk
  obtain ⟨hsr, hsw⟩ := hstk'
  rw [← hsp] at hsr hsw
  have hsp' : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 + 8#64 := by rw [hsp]; bv_omega
  have hal' : (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0 := by bv_omega
  have hpl := hrecAt.words
  have hl12 : (xwi x).lr.length = 12 := hrecAt.len
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hpacc.2.2.2.2.1
  have hLR : RdOK s.regs.rdi.toBitVec 96 := by
    rw [hdi]; exact RdOK.of_wr (hS.sub 1280 96 (by omega))
  have hLR0 : RdOK s.regs.rdi.toBitVec 8 := by
    have h := hLR.sub 0 8 (by omega)
    rwa [BitVec.add_zero] at h
  rw [pre_en, grant_entry _ dc hdc] at hmem ⊢
  simp only [PCells, xq, wcells_r9, LCellsC_def, LCells_def] at hmem ⊢
  rw [← h14, ← h15] at hmem ⊢
  refine wpS_rdw_r9 (a := s.regs.r14.toBitVec + 1280#64) (ws := (xwi x).lr) (addr := s.regs.rdi.toBitVec) 0
    (by xent) (by omega) (by rw [hdi]; simp) (fun r0 => ?_)
  xrun hk
  · xcut .expr
    · exact ⟨⟨⟨hsp', hal', h14, h15, hdf, hkept, hsaved, hrL, hstk, hdc⟩, hrecAt, hpok, hpacc⟩,
        Or.inl (lt_of_ult_r8 (by assumption) (by omega)), hdi, rfl⟩
    · show _ ⊨ FMem V cap pre dc x R ra t (xq x) (s.regs.rsp.toBitVec - 8#64)
      rw [fmem_entry]
      simp only [PCells, xq, wcells_r9, LCellsC_def, LCells_def]
      rw [← h14, ← h15]
      xsep hm
  · xcut .expr
    · exact ⟨⟨⟨hsp', hal', h14, h15, hdf, hkept, hsaved, hrL, hstk, hdc⟩, hrecAt, hpok, hpacc⟩,
        Or.inr (toNat_of_eq_r8 (by assumption) (by omega)), hdi, rfl⟩
    · show _ ⊨ FMem V cap pre dc x R ra t (xq x) (s.regs.rsp.toBitVec - 8#64)
      rw [fmem_entry]
      simp only [PCells, xq, wcells_r9, LCellsC_def, LCells_def]
      rw [← h14, ← h15]
      xsep hm
  · xcut .aind
    · exact ⟨⟨⟨hsp', hal', h14, h15, hdf, hkept, hsaved, hrL, hstk, hdc⟩, hrecAt, hpok, hpacc⟩,
        toNat_of_eq_r8 (by assumption) (by omega), hdi⟩
    · show _ ⊨ FMem V cap pre dc x R ra t (xq x) (s.regs.rsp.toBitVec - 8#64)
      rw [fmem_entry]
      simp only [PCells, xq, wcells_r9, LCellsC_def, LCells_def]
      rw [← h14, ← h15]
      xsep hm
  · have hu17 : ((xwi x).lr.getD 0 0#64).ult 17#64 = false := by assumption
    have hc22 : ((xwi x).lr.getD 0 0#64 == 22#64) = false := by assumption
    have hc24 : ((xwi x).lr.getD 0 0#64 == 24#64) = false := by assumption
    have hw := plAt_code_pj hpl
    have h24' : plCode x.pl ≠ 24 := by rw [← hw]; exact ne_of_beq_r8 hc24 (by omega)
    have h23' : plCode x.pl ≠ 23 := h23
    have h22' : plCode x.pl ≠ 22 := by rw [← hw]; exact ne_of_beq_r8 hc22 (by omega)
    have h17' : 17 ≤ plCode x.pl := by rw [← hw]; exact ge_of_ult_r8 hu17 (by omega)
    obtain ⟨d, hd⟩ := decl_of_code_r8 h17' h22' h23' h24'
    have hpl' : PlAt x.base x.L (xwi x) (xwi x).lr (.decl d) := hd ▸ hpl
    have h22d : plCode (.decl d) ≠ 22 := hd ▸ h22'
    have hcv := decl_cv_r8 hpl' h22d
    obtain ⟨hcnt, hlt, o, hptr, hle, hW⟩ := hcv.2.1
    have hleW : o + (PaDecl.recCV d).levelParams.length ≤ (xwi x).c.LA.W.length := by
      have h1 : (xwi x).c.LA.n ≤ (xwi x).c.LA.W.length := hpok.2.2.2.areas.1.1
      have h2 : o + (PaDecl.recCV d).levelParams.length ≤ (xwi x).c.LA.n := hle
      omega
    obtain ⟨sb, Lent, X, hK, hrdS, hLend, hSX, hdupX⟩ :=
      decl_ghost_r8 hpl' h22d hpok.2.2.2.sbuf hpok.2.2.2.cap28 hrL hpacc.2.2.2.2.2.2.1
    have hptr' : (xwi x).lr.getD 3 0#64 = (xwi x).c.LA.b + BitVec.ofNat 64 (8 * o) := hptr
    have hDA : Decl.DeclAcc s.regs.r14.toBitVec (xwi x).d := by rw [h14]; exact hpacc.2.2.2.1
    have hLAw : WrOK (xwi x).c.LA.b (8 * (xwi x).c.LA.W.length) := hpacc.2.2.2.2.2.1.2.2.1.1
    rw [Obj.ObjCells_def, Obj.AreaCells_def, Obj.AreaCells_def, Obj.AreaCells_def,
      words_window_r8 (xwi x).c.LA.b (xwi x).c.LA.W o _ hleW, ← hptr', hW]
    refine wpS_ins_r8
      (P := (x.base ↦ᵣ x.L))
      (X := X) (by xent) (by xent) hdupX ?_
    xcallHe (declL_meets_r8 hdecl ((xwi x).sbase ↦ₛ (xwi x).sbuf) Lent X
        ⟨x.p, x.q.ids, (xwi x).d, pre ++ x.p.decls, (xwi x).lr, d, (PaDecl.recCV d).levelParams.map (BitVec.ofNat 64),
          sb⟩ hLend hSX) with () (frame := F2)
    case hd => omega
    case hmem =>
      simp only [declL_r8, lendC, declQ_r8, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, PaDecl.wd]
      rw [hdi, show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by bv_omega]
      xent
    case hal => exact hal'
    case hdf => first | exact hdf | rfl
    case hargs =>
      simp only [declL_r8, lendC, fixC_r8, PaDecl.declC]
      refine ⟨⟨hl12, hcv.1, ?_, map_toNat_r8 hlt, hcv.2.2, hK⟩, hpok.1.nm, hpok.1.ex, hpok.1.cap,
        hpok.2.2.1⟩
      rw [List.length_map]; exact hcnt
    case hacc =>
      simp only [declL_r8, lendC, fixC_r8, PaDecl.declC, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      refine ⟨hDA, RdOK.of_wr hpacc.2.2.1.1, RdOK.of_wr hpacc.2.2.1.2.2, hLR, ?_, hrdS⟩
      rw [List.length_map]
      show RdOK ((xwi x).lr.getD 3 0#64) _
      rw [hptr']; exact RdOK.of_wr (hLAw.sub (8 * o) _ (by omega))
    case hstk => exact stk_call hsp' hstk
    case hend =>
      intro ra' a' s3 hends hm3
      exact X86WP.Runs.done (Or.inl (ap_end (by exact h14) (by exact h15) (by exact hkept) hends
        (by first | xdrop_r8 hm3 | exact any_drop_r8 (by xent) hm3)))
    case hret =>
      intro s3 _
      simp only [declL_r8, lendC, declQ'_r8]
      refine wpS_openO_r8 (fun d' hstep => ?_)
      obtain ⟨dh, hdh, hDOK', hdb, hcap', hbb, hbcap⟩ := hstep
      dsimp only at hdh hDOK' hdb hcap' hbb hbcap
      simp only [X86WP.afterCall, Reg64s.get64, callEntry, Reg64s.set64, PaDecl.wd]
      xrun hk
      xcut (.ret ⟨x.q.img, x.q.vi, x.q.ids, { (xwi x) with d := d' }⟩ { x.p with decls := x.p.decls.push dh })
      case mem =>
        show _ ⊨ FMem V cap pre dc x R ra t ⟨x.q.img, x.q.vi, x.q.ids, { (xwi x) with d := d' }⟩ (s.regs.rsp.toBitVec - 8#64)
        rw [fmem_entry]
        simp only [PCells, wcells_r9, LCellsC_def, LCells_def]
        rw [show LImg.xcap { (xwi x) with d := d' } = (xwi x).xcap from rfl, ← h14, ← h15]
        rw [Obj.ObjCells_def, Obj.AreaCells_def, Obj.AreaCells_def, Obj.AreaCells_def]
        rw [words_window_r8 (xwi x).c.LA.b (xwi x).c.LA.W o _ hleW]
        rw [← hptr', hW]
        rw [hdi] at hm
        xsep hm
      have hI := hpok.1
      have hok := hpok.2.2
      have hda : Decl.DeclAcc t.regs.r14.toBitVec (xwi x).d := hpacc.2.2.2.1
      have hdok : Decl.DeclsOK (pre ++ x.p.decls) (xwi x).d := hpok.2.2.1
      have KP := LKeepCB.refl (xwi x)
      refine ⟨⟨hsp', hal', h14, h15, (by first | exact hdf | rfl), hkept, hsaved, hrL, hstk, hdc⟩, step_decl hd hdh hroom,
        ⟨⟨hI.st, hI.nm, hI.lv, hI.ex, hI.cap, hI.nmDec, hI.lvDec, hI.exDec⟩, hpok.2.1, ?_, ?_⟩,
        ⟨hpacc.1, hpacc.2.1, hpacc.2.2.1, ?_, hpacc.2.2.2.2⟩, Grow2.refl _,
        ⟨⟨KP.1.1, hcap'.trans KP.1.2.1, hbcap.trans KP.1.2.2.1, KP.1.2.2.2⟩, hdb.trans KP.2.1, hbb.trans KP.2.2.1, KP.2.2.2⟩,
        IdKeep.refl' _⟩
      · show Decl.DeclsOK (pre ++ x.p.decls.push dh) d'
        rw [Array.append_push]; exact hDOK'
      · exact ⟨hok.2.lit, hok.2.lr, hok.2.areas, hok.2.sbuf, hok.2.cap28, hok.2.xle, hok.2.ord, hok.2.lw32, hok.2.nn0, hok.2.ib0,
          by show d'.bb.toNat + 8 * d'.bcap < 2 ^ 64; rw [hbb, hbcap]; exact hok.2.bb64,
          by show d'.db.toNat + 32 * d'.cap < 2 ^ 64; rw [hdb, hcap']; exact hok.2.db64,
          by show d'.cap < 2 ^ 32; rw [hcap']; exact hok.2.dcap32⟩
      · show Decl.DeclAcc t.regs.r14.toBitVec d'
        obtain ⟨h1, h2, h3⟩ := hda
        refine ⟨h1, ?_, ?_⟩
        · rw [hdb, hDOK'.dlen, hcap', ← hdok.dlen]; exact h2
        · rw [hbb, hDOK'.blen, hbcap, ← hdok.blen]; exact h3

end ConLecheX86.F2.Prove.F1.Rn.PgApply
