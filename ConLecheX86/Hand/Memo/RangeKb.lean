import ConLecheX86.Hand.Memo.RangeT2Helpers

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Kept.RangeMF3.T2
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.Range
open ConLecheX86.Prove.Walk (memo_bump memo_wrap clearStamps length_clearStamps StampsLe aWords)
open ConLecheX86.F2.Prove.Kept.MemoTable ConLecheX86.F2.Prove.Walk.InstMemo

variable [XHost]

set_option maxHeartbeats 4000000 in
/-- The region `kb`. -/
theorem r_kb : r_kb_stmt := by
  intro V G dm dd k lows hk x R ra t
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hcut, hcxs⟩, hk4, hr8⟩ := hpre
  obtain ⟨hdft, ⟨hok, hvok, hargs, hrdx, htop, hrdi, hdec, hlen, hwb, hsl, hlim48, hdd16, hrsp16, hlimr⟩,
    ⟨hacc, hvacc, hwacc, hracc⟩, hstk, hrS, hal, hdd⟩ := id hF
  have hsiv : s.regs.rsi.toBitVec = t.regs.rsi.toBitVec := by rw [hsi]
  have hdxS : s.regs.rdx.toBitVec.toNat = x.vs.length := by rw [hdx]; exact hrdx
  have hracc' : RdOK (s.regs.rsi.toBitVec - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length) := by
    rw [hsiv]; exact hracc
  have htopS : 4 * x.vs.length ≤ s.regs.rsi.toBitVec.toNat := by rw [hsiv]; exact htop
  have hcxS : s.regs.rcx.toBitVec.toNat < 65535 := by rw [hcx]; exact hcxs
  have hrdiS : s.regs.rdi.toBitVec.toNat < 2 ^ 32 := by rw [hdi]; exact hrdi
  have hw0 : x.vs.length ≤ 12 → (s.regs.rdx.toBitVec + s.regs.rcx.toBitVec * 8#64) <<< 32 |||
      s.regs.rdi.toBitVec = kv (kw2 x t) 0 := by
    intro h12
    rw [kv_w0, w0_eq (by omega) hrdiS, hdxS, hcx, hdi]
  simp only [MemF, Cells, ← words32_eq]
  rw [← hsiv]
  xrun hk
  ·
    have hk13 := km1_gt (c := 11) (d := s.regs.rdx.toBitVec) (by decide) (by rw [← hr8]; assumption)
    xcut .kl
    · exact ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hcut, hcxs⟩, by omega, hr8⟩
    · simp only [MemF, Cells, ← words32_eq]
      rw [← hsiv]
      xsep hm
  ·
    have hk12 := km1_le (c := 11) (d := s.regs.rdx.toBitVec) (by decide) (by rw [← hr8]; assumption)
    have h12 : x.vs.length ≤ 12 := by omega
    have h4 : 4 < x.vs.length := by omega
    have hL : Live x t := ⟨by omega, hcut⟩
    xrun hk
    ·
      have h5 : x.vs.length = 5 := by
        have := toNat_of_eq (by assumption : s.regs.rdx.toBitVec = 5#64) (by omega)
        omega
      xcut .kba
      · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hcxs⟩, ⟨by omega, by omega⟩, hw0 h12, ?_, ?_, ?_⟩
        · exact u64_kv x t (n := 1) rfl (by omega) (by omega) (by omega) (by omega)
        · exact u64_kv x t (n := 2) rfl (by omega) (by omega) (by omega) (by omega)
        · exact one_kv x t (n := 3) (by omega) (by omega) (by omega) (by omega) (by omega)
      · simp only [MemF, Cells, ← words32_eq]
        rw [← hsiv]
        xsep hm
    ·
      have h6 : x.vs.length ≠ 5 := by
        have := ne_of_beq (by assumption : (s.regs.rdx.toBitVec == 5#64) = false) (by omega)
        omega
      xrun hk
      xcut .kba
      · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hcxs⟩, ⟨by omega, by omega⟩, hw0 h12, ?_, ?_, ?_⟩
        · exact u64_kv x t (n := 1) rfl (by omega) (by omega) (by omega) (by omega)
        · exact u64_kv x t (n := 2) rfl (by omega) (by omega) (by omega) (by omega)
        · exact u64_kv x t (n := 3) rfl (by omega) (by omega) (by omega) (by omega)
      · simp only [MemF, Cells, ← words32_eq]
        rw [← hsiv]
        xsep hm

example : r_kb_stmt := r_kb

end ConLecheX86.F2.Prove.Kept.RangeMF3.T2
