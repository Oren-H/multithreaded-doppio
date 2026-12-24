import ConLecheX86.Hand.Memo.RangeT2Helpers

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Kept.RangeMF3
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.Range
open ConLecheX86.Prove.Walk (memo_bump memo_wrap clearStamps length_clearStamps StampsLe aWords)
open ConLecheX86.F2.Prove.Kept.MemoTable ConLecheX86.F2.Prove.Walk.InstMemo

variable [XHost]

namespace MBH

omit [XHost] in
/-- **The table's words unchanged are a miss side's words**: a slot whose words at the key positions before `p` are
the key's (`p ≤ 6`) holds them for the miss side too. -/
theorem miss_of_hit {m : TblImg} {Y : BitVec 64} {K : List Nat} {p : Nat} (h : Hit2 m Y K p) (hp : p ≤ 6) :
    Miss2 m Y K p m.ws2 := by
  obtain ⟨h0, h1, h2, h3, h5, h6⟩ := h
  exact ⟨rfl, fun _ _ => rfl, fun _ => ⟨h0, h1, h2, h3⟩, h5, h6, fun h7 => absurd h7 (by lia)⟩

omit [XHost] in
/-- The hit side with one more key word equal. -/
theorem hit_next {m : TblImg} {Y : BitVec 64} {K : List Nat} {p : Nat} (h : Hit2 m Y K p) (hp : p = 4 ∨ p = 5)
    (hw : m.ws2.getD (Y.toNat / 8 + (p + 1)) 0 = kv K p) : Hit2 m Y K (p + 1) := by
  obtain ⟨h0, h1, h2, h3, h5, h6⟩ := h
  refine ⟨h0, h1, h2, h3, fun h5' => ?_, fun h6' => ?_⟩
  · rcases hp with rfl | rfl
    · exact hw
    · exact h5 (by lia)
  · rcases hp with rfl | rfl
    · lia
    · exact hw

end MBH

set_option maxHeartbeats 4000000 in
/-- **`kz6`**: the slot's word 7 compared with 0; not 0 → `kzm6`; 0 → the hit. -/
theorem r_kz6 : r_kz6_stmt := by
  intro V G en dm dd k lows hk x R ra t Y
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, hk10, hY, hr9, hh⟩ := hpre
  obtain ⟨hdft, ⟨hok, ⟨hvok, htok, hsame⟩, hargs, hrdx, htop, hrdi, hdec, hlen, hwb, hsl, hlim48, hdd16, hrsp16,
    hlimr⟩, ⟨hacc, ⟨hvacc, htacc⟩, hwacc, hracc⟩, hstk, hrS, hal, hdd⟩ := id hF
  have hge := T2.geom_end2 htok.geom
  have hY' := hY
  obtain ⟨hY64, hYlen⟩ := hY'
  have hw2 : WrOK x.vi.2.base2 (8 * x.vi.2.ws2.length) := htacc.2.1
  have hY32 : (Y + 32#64).toNat = Y.toNat + 32 := T2.toNat_add_c (by lia)
  have hY56 : (Y + 56#64).toNat = Y.toNat + 56 := T2.toNat_add_c (by lia)
  have hr32 : RdOK (x.vi.2.base2 + Y + 32#64) 8 := RdOK.of_wr (T2.slot_wr hw2 32 (by lia))
  have hr56 : RdOK (x.vi.2.base2 + Y + 56#64) 8 := RdOK.of_wr (T2.slot_wr hw2 56 (by lia))
  have hrR : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hrS
  have i32 : (Y.toNat + 32) / 8 = Y.toNat / 8 + 4 := by lia
  have i56 : (Y.toNat + 56) / 8 = Y.toNat / 8 + 7 := by lia
  refine T2.wpS_r9 hr9 ?_
  simp only [MemF, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
  xrun hk
  ·
    xcut (.kzm6 Y x.vi.2.ws2)
    · exact ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, hk10, hY, rfl,
        MBH.miss_of_hit hh (by lia)⟩
    · simp only [MemF, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
      xsep hm
  ·
    rename_i h7
    xend
    have e32 : (Y.toNat + 32) % 8 = 0 := by lia
    have e56 : (Y.toNat + 56) % 8 = 0 := by lia
    rw [e56, i56, Nat.mul_zero, BitVec.ushiftRight_zero, T2.getD0,
      ← T2.kv_zero x t (n := 6) (by lia) (by lia) (by lia) (by lia)] at h7
    have hres := T2.hit_res x t htok hok.wf hrdi hsat hT hY hh h7
    obtain ⟨hbx, hbp, h12', h13, h14, h15⟩ := id hsaved
    refine rng_retN x.st x.img x.vi x.top0 x.k0 x.gen x.ws x.c0 hdd ?_ hdf hsaved hkept
      ⟨?_, hok, ⟨hvok, htok, hsame⟩, ⟨hvacc, htacc⟩, Grow2.refl _, hlen, TabOutN.same _ _ _ _⟩ ?_
    · show s.regs.rsp.toBitVec + 8#64 = _
      rw [hsp]
    · rw [hres, e32, i32, Nat.mul_zero, BitVec.ushiftRight_zero]
      rfl
    · rw [← hsp, ← h14, ← h15, T2.cells_vi]
      simp only [tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
      xsep hm

set_option maxHeartbeats 4000000 in
/-- **`kz5`**: the slot's word 6 compared with 0; not 0 → `kzm5`; 0 → `kz6`. -/
theorem r_kz5 : r_kz5_stmt := by
  intro V G en dm dd k lows hk x R ra t Y
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, hk8, hY, hr9, hh⟩ := hpre
  obtain ⟨hdft, ⟨hok, ⟨hvok, htok, hsame⟩, hargs, hrdx, htop, hrdi, hdec, hlen, hwb, hsl, hlim48, hdd16, hrsp16,
    hlimr⟩, ⟨hacc, ⟨hvacc, htacc⟩, hwacc, hracc⟩, hstk, hrS, hal, hdd⟩ := id hF
  have hge := T2.geom_end2 htok.geom
  have hY' := hY
  obtain ⟨hY64, hYlen⟩ := hY'
  have hw2 : WrOK x.vi.2.base2 (8 * x.vi.2.ws2.length) := htacc.2.1
  have hY48 : (Y + 48#64).toNat = Y.toNat + 48 := T2.toNat_add_c (by lia)
  have hr48 : RdOK (x.vi.2.base2 + Y + 48#64) 8 := RdOK.of_wr (T2.slot_wr hw2 48 (by lia))
  have i48 : (Y.toNat + 48) / 8 = Y.toNat / 8 + 6 := by lia
  refine T2.wpS_r9 hr9 ?_
  simp only [MemF, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
  xrun hk
  ·
    xcut (.kzm5 Y x.vi.2.ws2)
    · exact ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, hk8, hY, rfl,
        MBH.miss_of_hit hh (by lia)⟩
    · simp only [MemF, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
      xsep hm
  ·
    rename_i h6
    have e48 : (Y.toNat + 48) % 8 = 0 := by lia
    rw [e48, i48, Nat.mul_zero, BitVec.ushiftRight_zero, T2.getD0,
      ← T2.kv_zero x t (n := 5) (by lia) (by lia) (by lia) (by lia)] at h6
    xcut (.kz6 Y)
    · exact ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, by lia, hY, rfl,
        MBH.hit_next hh (Or.inr rfl) h6⟩
    · simp only [MemF, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
      xsep hm

set_option maxHeartbeats 4000000 in
/-- **`kc`**: the key's word 4 into `r8` (`k = 7`: the first entry alone; else two entries) → `kc4`. -/
theorem r_kc : r_kc_stmt := by
  intro V G en dm dd k lows hk x R ra t Y
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, hk7, hY, hr9, hh⟩ := hpre
  obtain ⟨hdft, ⟨hok, hvok, hargs, hrdx, htop, hrdi, hdec, hlen, hwb, hsl, hlim48, hdd16, hrsp16, hlimr⟩,
    ⟨hacc, hvacc, hwacc, hracc⟩, hstk, hrS, hal, hdd⟩ := id hF
  have hsiv : s.regs.rsi.toBitVec = t.regs.rsi.toBitVec := by rw [hsi]
  have hdxS : s.regs.rdx.toBitVec.toNat = x.vs.length := by rw [hdx]; exact hrdx
  have hracc' : RdOK (s.regs.rsi.toBitVec - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length) := by
    rw [hsiv]; exact hracc
  have htopS : 4 * x.vs.length ≤ s.regs.rsi.toBitVec.toNat := by rw [hsiv]; exact htop
  simp only [MemF, Cells, ← words32_eq]
  rw [← hsiv]
  xrun hk
  ·
    have h7 : x.vs.length = 7 := by
      have := T2.toNat_of_eq (by assumption : s.regs.rdx.toBitVec = 7#64) (by lia)
      lia
    xcut (.kc4 Y)
    · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, hk7, hY, hr9, hh, ?_⟩
      exact T2.one_kv x t (n := 4) (by lia) (by lia) (by lia) hT.2 (by lia)
    · simp only [MemF, Cells, ← words32_eq]
      rw [← hsiv]
      xsep hm
  ·
    have h8 : x.vs.length ≠ 7 := by
      have := T2.ne_of_beq (by assumption : (s.regs.rdx.toBitVec == 7#64) = false) (by lia)
      lia
    xrun hk
    xcut (.kc4 Y)
    · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, hk7, hY, hr9, hh, ?_⟩
      exact T2.u64_kv x t (n := 4) rfl (by lia) (by lia) hT.2 (by lia)
    · simp only [MemF, Cells, ← words32_eq]
      rw [← hsiv]
      xsep hm

end ConLecheX86.F2.Prove.Kept.RangeMF3
