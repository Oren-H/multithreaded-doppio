import ConLecheX86.Hand.Memo.RangeCalls

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Kept.RangeMF3
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.Range
open ConLecheX86.Prove.Walk (memo_bump memo_wrap clearStamps length_clearStamps StampsLe aWords)
open ConLecheX86.F2.Prove.Kept.MemoTable ConLecheX86.F2.Prove.Walk.InstMemo

variable [XHost]

/-- The state with `r9` written as the value it is known to hold. -/
theorem MB.wpS_r9 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} {a : BitVec 64} (h9 : s.regs.r9.toBitVec = a)
    (hw : wpS p Q E { s with regs := { s.regs with r9 := ⟨a⟩ } } M) : wpS p Q E s M := by
  subst h9
  exact hw

set_option maxHeartbeats 4000000 in
theorem MB.r_imrun {V : Tables2} {G : TblImg} {dm dd : Nat} {lows : List (BitVec 32)} (cal : CalleesM V dm) {k : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.Kept.RangeCodeF3.code_inst_rev_range_m k) (x : Args (imT V G))
    (R : SepProp) (ra : Int64) (t : MachineData) (τ : Pend) :
    (cutsF V G dm dd lows x R ra t).Region ((rangeT (imT V G) dm dd lows).Outcome dd x R ra t) (.imrun τ) := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hcx'⟩, hk12, hr9, hpend⟩ := hpre
  obtain ⟨hdft, ⟨hok, hvok, hargs, hrdx, htop, hrdi, hdec, hlen, hwb, hsl, hlim48, hdd32, hrsp32, hlimr⟩,
    ⟨hacc, hvacc, hwacc, hracc⟩, hstk, hrS, hal, hdd⟩ := id hF
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have hacc' := hacc
  rw [← h14, ← h15] at hacc'
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := (hacc' : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img)
  have hws : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf.cap_le
  have hdec' := hdec
  rw [← hdi] at hdec'
  obtain ⟨-, hdiw, -⟩ := MkApp.kid_facts2 hok (by rw [hdec']; rfl)
  have hrdi' : s.regs.rdi.toBitVec.toNat < x.img.us.length := by omega
  have hdxv : s.regs.rdx.toBitVec = BitVec.ofNat 64 x.vs.length := by rw [hdx]; exact rdx_eq hrdx
  have hpw : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by
    rw [hsp]; exact hstk.wr hdd (j := 8) (by omega) (by omega)
  have hpw2 : WrOK (s.regs.rsp.toBitVec - 16#64) 8 := by
    rw [hsp]; exact hstk.wr hdd (j := 16) (by omega) (by omega)
  have hpw2' : WrOK (s.regs.rsp.toBitVec - 8#64 - 8#64) 8 := by rw [sub8_8]; exact hpw2
  have hkF : kF x.vs.length = x.vs.length := kF_of_lt (by omega)
  refine MB.wpS_r9 hr9 ?_
  simp only [MemF]
  rw [grant3 _ (by omega) hdd]
  simp only [Cells, StoreCells2, HotCellsApp2, HotCells, tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
  xrun hk
  ·
    xcut (.mmplain τ)
    · exact ⟨⟨by show s.regs.rsp.toBitVec - 8#64 = _; rw [hsp], hdi, hcx, hbx, h12, h13, h14, h15, hdf, hkept⟩,
        hF, hL, hcx', hk12, by have h := markOf_lt (us := x.img.us) (h := s.regs.rdi.toBitVec.toNat) (by assumption); rwa [hdi] at h, hpend⟩
    · simp only [CallMemT, Cells, StoreCells2, HotCellsApp2, HotCells, tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Pend.run]
      rw [hsi, hdxv, hbp] at hm
      rw [BitVec.sub_add_cancel, sub8_8]
      xsep hm
  ·
    have hnc : x.gen.toNat + 1 < 2 ^ 32 := by
      have h4 : decide (4294967296 ≤ 1 + x.gen.toNat) = false := by assumption
      simp only [decide_eq_false_iff_not] at h4; omega
    xcut (.mmrun τ (x.gen + 1#32) x.ws)
    · exact ⟨⟨(by first
          | (show s.regs.rsp.toBitVec - 24#64 = _; rw [hsp])
          | (show s.regs.rsp.toBitVec - 8#64 - 8#64 - 8#64 = _; rw [hsp]; bv_omega)
          | (show s.regs.rsp.toBitVec - 16#64 - 8#64 = _; rw [hsp]; bv_omega)),
        hdi, hcx, hbx, h12, h13, h14, h15, hdf, hkept⟩, hF, hL, hcx', hk12, hlen, hsl.bump hnc, ⟨(nextGen_of_lt hnc).symm, by have h := markOf_ge (us := x.img.us) (h := s.regs.rdi.toBitVec.toNat) (by assumption); rwa [hdi] at h⟩,
        hpend⟩
    · simp only [CallMemR, Cells, StoreCells2, HotCellsApp2, HotCells, kd48, k48, hkF, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Pend.run]
      rw [hsi, hdxv, hbp, h13] at hm
      try rw [hcx] at hm
      try simp only [sub8_8, sub16_8, sub24_8] at hm
      rw [grant3 (s.regs.rsp.toBitVec - 16#64) (dd := dd - 16) (by omega) (by omega),
        show dd - 16 - 16 = dd - 32 by omega] at hm
      simp only [sub16_8, sub24_8] at hm
      simp only [sub8_8, sub16_8, sub24_8, sub24_add24, sub24_add16, sub24_add8]
      xsep hm
  ·
    have hc : ¬ x.gen.toNat + 1 < 2 ^ 32 := by
      have h4 : decide (4294967296 ≤ 1 + x.gen.toNat) = true := by assumption
      simp only [decide_eq_true_eq] at h4; omega
    have hmk : 240 ≤ (markOf x.img.us t.regs.rdi.toBitVec.toNat).toNat := by have h := markOf_ge (us := x.img.us) (h := s.regs.rdi.toBitVec.toNat) (by assumption); rwa [hdi] at h
    xcallHe cal.wrap with (⟨x.ws, x.wbase, x.gen + 1#32⟩ : ConLecheX86.Prove.Walk.Wrap.WrapArgs) (frame := Fw)
    case Fw =>
      exact ((s.regs.r14.toBitVec + 3840#64) ↦₆₄ (s.regs.rdx.toBitVec <<< 48 ||| s.regs.rcx.toBitVec <<< 32)) ∗
        ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.r13.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗
        ((s.regs.r14.toBitVec + 456#64) ↦₆₄ s.regs.rdx.toBitVec) ∗
        ((s.regs.r14.toBitVec + 448#64) ↦₆₄ s.regs.rsi.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - 32#64 - BitVec.ofNat 64 (dd - 32)) (dd - 32) ∗
        StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi.1 ∗
        tblCells s.regs.r14.toBitVec (τ.run x.vi.2) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
        ConLecheX86.Prove.Store.pointsToWords32 (t.regs.rsi.toBitVec - BitVec.ofNat 64 (4 * x.vs.length)) x.vs ∗ R
    case hd => omega
    case hmem =>
      simp only [ConLecheX86.Prove.Walk.Wrap.wrapC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero,
        emp_sepConj, StoreCells2, HotCellsApp2, HotCells, tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Pend.run]
      try simp only [sub8_8, sub8_8', sub16_8, sub16_8', sub24_8, sub24_8']
      rw [grant3 (s.regs.rsp.toBitVec - 16#64) (dd := dd - 16) (by omega) (by omega),
        show dd - 16 - 16 = dd - 32 by omega]
      simp only [sub16_8, sub24_8]
      xent
    case hal =>
      first
        | (show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; rw [hsp]; bv_omega)
        | (show (s.regs.rsp.toBitVec - 8#64 - 8#64 - 8#64).toNat % 16 = 0; rw [hsp]; bv_omega)
        | (show (s.regs.rsp.toBitVec - 16#64 - 8#64).toNat % 16 = 0; rw [hsp]; bv_omega)
    case hdf => exact hdf
    case hargs => exact ⟨hlen, hwb⟩
    case hacc => exact ⟨hwacc, hwS.sub 532 4 (by omega), RdOK.of_wr (hwS.sub 928 8 (by omega))⟩
    case hstk =>
      first
        | (show StackAt 0 (s.regs.rsp.toBitVec - 24#64 - 8); rw [hsp]; exact stk_call32 hstk (by omega) hdd (Nat.zero_le _))
        | (show StackAt 0 (s.regs.rsp.toBitVec - 8#64 - 8#64 - 8#64 - 8); rw [hsp]; exact stk_call32' hstk (by omega) hdd (Nat.zero_le _))
    case hend => intro _ _ _ h; exact h.elim
    case hret =>
      intro s' hres
      obtain ⟨-, hdi', -, -, -, -, -⟩ := hres
      simp only [ConLecheX86.Prove.Walk.Wrap.wrapC, memRegion_zero, emp_sepConj]
      xrun hk
      xcut (.mmrun τ 1#32 (clearStamps x.ws))
      · exact ⟨⟨(by first
          | (show s.regs.rsp.toBitVec - 24#64 = _; rw [hsp])
          | (show s.regs.rsp.toBitVec - 8#64 - 8#64 - 8#64 = _; rw [hsp]; bv_omega)
          | (show s.regs.rsp.toBitVec - 16#64 - 8#64 = _; rw [hsp]; bv_omega)),
          hdi'.trans hdi, hcx, hbx, h12, h13, h14, h15, rfl, hkept⟩, hF, hL, hcx', hk12,
          (length_clearStamps _).trans hlen, tabFor_wrap lows x hlen, ⟨(nextGen_of_ge hc).symm, hmk⟩, hpend⟩
      · simp only [CallMemR, Cells, StoreCells2, HotCellsApp2, HotCells, kd48, k48, hkF, BitVec.ofNat_toNat,
          BitVec.setWidth_eq, tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Pend.run]
        simp only [StoreCells2, HotCellsApp2, HotCells, tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Pend.run] at hm
        rw [hsi, hdxv, hbp, h13] at hm
        try rw [hcx] at hm
        try simp only [sub8_8, sub8_8', sub16_8, sub16_8', sub24_8, sub24_8'] at hm
        simp only [sub8_8, sub16_8, sub24_8, sub24_add24, sub24_add16, sub24_add8]
        xsep hm

/-- `imrun` in the cut file's form. -/
theorem r_imrun : r_imrun_stmt := fun cal hk x R ra t τ => MB.r_imrun cal hk x R ra t τ

end ConLecheX86.F2.Prove.Kept.RangeMF3
