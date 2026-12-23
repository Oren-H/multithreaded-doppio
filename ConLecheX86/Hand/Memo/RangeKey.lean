import ConLecheX86.Hand.Memo.RangeCuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Kept.RangeMF3
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.Range
open ConLecheX86.Prove.Walk (memo_bump memo_wrap clearStamps length_clearStamps StampsLe aWords)
open ConLecheX86.F2.Prove.Kept.MemoTable ConLecheX86.F2.Prove.Walk.InstMemo

variable [XHost]

/-- The cells of the call's image at the view `imT V G`. -/
theorem cells_key {V : Tables2} {G : TblImg} (S : BitVec 64) (x : Args (imT V G)) :
    (imT V G).cells S x.vi = (V.cells S x.vi.1 ∗ tblCells S x.vi.2) := rfl

omit [XHost] in
theorem sub8_16 (r : BitVec 64) : r - 8#64 - 16#64 = r - 24#64 := by bv_omega
omit [XHost] in
theorem sub16_24 (r : BitVec 64) : r - 16#64 + 24#64 = r + 8#64 := by bv_omega
omit [XHost] in
theorem sub16_16 (r : BitVec 64) : r - 16#64 + 16#64 = r := by bv_omega
omit [XHost] in
theorem sub16_add8 (r : BitVec 64) : r - 16#64 + 8#64 = r - 8#64 := by bv_omega

omit [XHost] in
/-- The grant below the pushed `rbp`: the word of the pushed `r13`'s pad, the callee's return slot, its grant. -/
theorem key_grant (r : BitVec 64) {dd : Nat} (h32 : 32 ≤ dd) (hdd : dd < 2 ^ 64) :
    memRegion (r - 8#64 - BitVec.ofNat 64 (dd - 16)) (dd - 16) =
      (memRegion (r - 16#64) 8 ∗ memRegion (r - 24#64) 8 ∗ memRegion (r - 24#64 - BitVec.ofNat 64 (dd - 32)) (dd - 32)) := by
  rw [grant3 (r - 8#64) (dd := dd - 16) (by omega) (by omega), show dd - 16 - 16 = dd - 32 by omega]
  simp only [sub8_8, sub16_8, sub8_16]

omit [XHost] in
/-- The stack pointer at the calls is aligned. -/
theorem key_al {r : BitVec 64} (h : r.toNat % 16 = 8) : (r - 24#64).toNat % 16 = 0 := by bv_omega

set_option maxHeartbeats 4000000 in
/-- The region `key`. -/
theorem MB.r_key {V : Tables2} {G : TblImg} {dm dd : Nat} {lows : List (BitVec 32)} (cal : CalleesM V dm) {k : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.Kept.RangeCodeF3.code_inst_rev_range_m k) (x : Args (imT V G))
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsF V G dm dd lows x R ra t).Region ((rangeT (imT V G) dm dd lows).Outcome dd x R ra t) .key := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hbp, hbx, h12, h13, h14, h15, hdf, hkept⟩, hF, hL, hcx', hr8, hmk⟩ := hpre
  obtain ⟨hdft, ⟨hok, hvok, hargs, hrdx, htop, hrdi, hdec, hlen, hwb, hsl, hlim48, hdd32, hrsp32, hlimr⟩,
    ⟨hacc, hvacc, hwacc, hracc⟩, hstk, hrS, hal, hdd⟩ := id hF
  have hacc' := hacc
  rw [← h14, ← h15] at hacc'
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := (hacc' : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img)
  have hpw2 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by
    rw [hsp, sub8_8]
    exact hstk.wr hdd (j := 16) (by omega) (by omega)
  simp only [CallMem, cells_key]
  rw [key_grant _ (by omega) hdd]
  simp only [Cells, StoreCells2, HotCellsApp2, HotCells]
  have hat : s.regs.rsp.toBitVec - 16#64 = t.regs.rsp.toBitVec - 24#64 := by rw [hsp]; exact sub8_16 _
  xrun hk
  ·
    have hnc : x.gen.toNat + 1 < 2 ^ 32 := by
      have h4 : decide (4294967296 ≤ 1 + x.gen.toNat) = false := by assumption
      simp only [decide_eq_false_iff_not] at h4; omega
    xcut (.run (x.gen + 1#32) x.ws)
    · exact ⟨⟨(by first
          | exact hat
          | (show s.regs.rsp.toBitVec - 8#64 - 8#64 = _; rw [sub8_8]; exact hat)),
        hdi, hbp, hbx, h12, h13, h14, h15, hdf, hkept⟩, hF, hL, hcx', hlen, hsl.bump hnc, (nextGen_of_lt hnc).symm, hmk⟩
    · simp only [CallMemR, Cells, StoreCells2, HotCellsApp2, HotCells, kd48, k48, BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
      rw [hr8, hbp, h13] at hm
      try simp only [sub8_8, sub8_8', sub16_8, sub16_8'] at hm
      simp only [sub8_8, sub16_8, sub16_24, sub16_16, sub16_add8]
      xsep hm
  ·
    have hc : ¬ x.gen.toNat + 1 < 2 ^ 32 := by
      have h4 : decide (4294967296 ≤ 1 + x.gen.toNat) = true := by assumption
      simp only [decide_eq_true_eq] at h4; omega
    xcallHe cal.wrap with (⟨x.ws, x.wbase, x.gen + 1#32⟩ : ConLecheX86.Prove.Walk.Wrap.WrapArgs) (frame := Fw)
    case Fw =>
      exact ((s.regs.r14.toBitVec + 3840#64) ↦₆₄ (s.regs.r8.toBitVec <<< 48 ||| s.regs.rbp.toBitVec <<< 32)) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.r13.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗
        ((s.regs.r14.toBitVec + 456#64) ↦₆₄ BitVec.ofNat 64 x.vs.length) ∗
        ((s.regs.r14.toBitVec + 448#64) ↦₆₄ t.regs.rsi.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - 24#64 - BitVec.ofNat 64 (dd - 32)) (dd - 32) ∗
        StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi.1 ∗
        tblCells s.regs.r14.toBitVec x.vi.2 ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
        ConLecheX86.Prove.Store.pointsToWords32 (t.regs.rsi.toBitVec - BitVec.ofNat 64 (4 * x.vs.length)) x.vs ∗ R
    case hd => omega
    case hmem =>
      simp only [ConLecheX86.Prove.Walk.Wrap.wrapC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero,
        emp_sepConj, StoreCells2, HotCellsApp2, HotCells]
      try simp only [sub8_8, sub8_8', sub16_8, sub16_8']
      xent
    case hal =>
      first
        | (show (s.regs.rsp.toBitVec - 16#64).toNat % 16 = 0; rw [hat]; exact key_al hal)
        | (show (s.regs.rsp.toBitVec - 8#64 - 8#64).toNat % 16 = 0; rw [sub8_8, hat]; exact key_al hal)
    case hdf => exact hdf
    case hargs => exact ⟨hlen, hwb⟩
    case hacc => exact ⟨hwacc, hwS.sub 532 4 (by omega), RdOK.of_wr (hwS.sub 928 8 (by omega))⟩
    case hstk =>
      first
        | (show StackAt 0 (s.regs.rsp.toBitVec - 16#64 - 8); rw [hat]; exact stk_call32 hstk (by omega) hdd (Nat.zero_le _))
        | (show StackAt 0 (s.regs.rsp.toBitVec - 8#64 - 8#64 - 8); rw [sub8_8, hat]; exact stk_call32 hstk (by omega) hdd (Nat.zero_le _))
    case hend => intro _ _ _ h; exact h.elim
    case hret =>
      intro s' hres
      obtain ⟨-, hdi', -, -, -, -, -⟩ := hres
      simp only [ConLecheX86.Prove.Walk.Wrap.wrapC, memRegion_zero, emp_sepConj]
      xrun hk
      xcut (.run 1#32 (clearStamps x.ws))
      · exact ⟨⟨(by first
          | exact hat
          | (show s.regs.rsp.toBitVec - 8#64 - 8#64 = _; rw [sub8_8]; exact hat)),
          hdi'.trans hdi, hbp, hbx, h12, h13, h14, h15, rfl, hkept⟩, hF, hL, hcx',
          (length_clearStamps _).trans hlen, tabFor_wrap lows x hlen, (nextGen_of_ge hc).symm, hmk⟩
      · simp only [CallMemR, Cells, StoreCells2, HotCellsApp2, HotCells, kd48, k48, BitVec.ofNat_toNat,
          BitVec.setWidth_eq]
        simp only [StoreCells2, HotCellsApp2, HotCells] at hm
        rw [hr8, hbp, h13] at hm
        try simp only [sub8_8, sub8_8', sub16_8, sub16_8'] at hm
        simp only [sub8_8, sub16_8, sub16_24, sub16_16, sub16_add8]
        xsep hm

/-- `key` in the cut file's form. -/
theorem r_key : r_key_stmt := fun cal hk x R ra t => MB.r_key cal hk x R ra t

end ConLecheX86.F2.Prove.Kept.RangeMF3
