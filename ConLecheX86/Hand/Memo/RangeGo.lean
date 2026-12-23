import ConLecheX86.Hand.Memo.RangeLem1

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Kept.RangeMF3
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.Range
open ConLecheX86.Prove.Walk (memo_bump memo_wrap clearStamps length_clearStamps StampsLe aWords)
open ConLecheX86.F2.Prove.Kept.MemoTable ConLecheX86.F2.Prove.Walk.InstMemo

variable [XHost]

attribute [local xside] MemRd.of_words32_w64

set_option maxHeartbeats 4000000 in
theorem r_go {V : Tables2} {G : TblImg} {dm dd : Nat} {lows : List (BitVec 32)} {k : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.Kept.RangeCodeF3.code_inst_rev_range_m k) (x : Args (imT V G)) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    (cutsF V G dm dd lows x R ra t).Region ((rangeT (imT V G) dm dd lows).Outcome dd x R ra t) .go := by
  xenter hk
  obtain ⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hcut, hcx'⟩ := hpre
  obtain ⟨hdft, ⟨hok, hvok, hargs, hrdx, htop, hrdi, hdec, hlen, hwb, hsl, hlim48, hdd16, hrsp16, hlimr⟩,
    ⟨hacc, hvacc, hwacc, hracc⟩, hstk, hrS, hal, hdd⟩ := id hF
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have hsiv : s.regs.rsi.toBitVec = t.regs.rsi.toBitVec := by rw [hsi]
  have htopS : 4 * x.vs.length ≤ s.regs.rsi.toBitVec.toNat := by rw [hsiv]; exact htop
  have hsiL := s.regs.rsi.toBitVec.isLt
  have hdxS : s.regs.rdx.toBitVec.toNat = x.vs.length := by rw [hdx]; exact hrdx
  have hracc' : RdOK (s.regs.rsi.toBitVec - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length) := by
    rw [hsiv]; exact hracc
  simp only [MemF, Cells, StoreCells2, HotCellsApp2, HotCells]
  rw [← hsiv]
  have hdi32 : s.regs.rdi.toBitVec.toNat < 2 ^ 32 := by rw [hdi]; exact hrdi
  have hrR : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hrS
  have hcxs : s.regs.rcx.toBitVec.toNat < 65535 := by unfold satLbr at hcx'; rw [hcx]; exact hcx'
  xrun hk
  ·
    have hk04 := km1_gt (c := 3) (d := s.regs.rdx.toBitVec) (by decide) (by assumption)
    xcut .kb
    · exact ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hcut, hcx'⟩, by omega, rfl⟩
    · simp only [MemF, Cells, StoreCells2, HotCellsApp2, HotCells]
      rw [hsiv] at hm
      xsep hm
  · have hk14 := km1_le (c := 3) (d := s.regs.rdx.toBitVec) (by decide) (by assumption)
    have hk1 : 1 ≤ x.vs.length := by omega
    xrun hk
    ·
      xult
      have hl : x.vs.length = 1 := by omega
      xcut .ima
      · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, ⟨by omega, hcut⟩, hcx'⟩, by omega, ?_⟩
        apply key_ok1 x t hl
        · rw [key0_toNat' (by omega) (by unfold satLbr at hcx'; rw [hcx]; omega) hdi32, hdxS, hcx, hdi, hl]
        · rw [zext32_toNat, idx_sub (by decide) (by omega) (by omega), hl]
      · simp only [MemF, Cells, StoreCells2, HotCellsApp2, HotCells]
        rw [hsiv] at hm
        xsep hm
    · xult
      xrun hk
      ·
        xult
        have hl : x.vs.length = 2 := by omega
        xcut .ima
        · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, ⟨by omega, hcut⟩, hcx'⟩, by omega, ?_⟩
          apply key_ok2 x t hl
          · rw [key0_toNat' (by omega) hcxs hdi32, hdxS, hcx, hdi, hl]
          · rw [append32_toNat, idx_sub (by decide) (by omega) (by omega), hl]
        · simp only [MemF, Cells, StoreCells2, HotCellsApp2, HotCells]
          rw [hsiv] at hm
          xsep hm
      · xult
        xrun hk
        ·
          xult
          have hl : x.vs.length = 3 := by omega
          xcut .ima
          · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, ⟨by omega, hcut⟩, hcx'⟩, by omega, ?_⟩
            apply key_ok3 x t hl
            · rw [key0_toNat' (by omega) hcxs hdi32, hdxS, hcx, hdi, hl]
            · rw [append32_toNat, idx_sub (by decide) (by omega) (by omega), hl]
            · rw [zext32_toNat, idx_sub (by decide) (by omega) (by omega), hl]
          · simp only [MemF, Cells, StoreCells2, HotCellsApp2, HotCells]
            rw [hsiv] at hm
            xsep hm
        ·
          xult
          xrun hk
          have hl : x.vs.length = 4 := by omega
          xcut .ima
          · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, ⟨by omega, hcut⟩, hcx'⟩, by omega, ?_⟩
            apply key_ok4 x t hl
            · rw [key0_toNat' (by omega) hcxs hdi32, hdxS, hcx, hdi, hl]
            · rw [append32_toNat, idx_sub (by decide) (by omega) (by omega), hl]
            · rw [append32_toNat, idx_sub (by decide) (by omega) (by omega), hl]
          · simp only [MemF, Cells, StoreCells2, HotCellsApp2, HotCells]
            rw [hsiv] at hm
            xsep hm

end ConLecheX86.F2.Prove.Kept.RangeMF3
