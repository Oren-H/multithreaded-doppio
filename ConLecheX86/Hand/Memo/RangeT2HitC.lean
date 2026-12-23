import ConLecheX86.Hand.Memo.RangeT2MissLem

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Kept.RangeMF3
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.Range
open ConLecheX86.F2.Prove.Kept.MemoTable ConLecheX86.F2.Prove.Walk.InstMemo
open ConLecheX86.F2.Prove.Kept.RangeMF3.T2M

namespace MCH

/-- **The table's words unchanged are a miss side's words**: a slot whose words at the key positions before `p` are
the key's (`p ≤ 6`) holds them for the miss side too. -/
theorem miss_of_hit {m : TblImg} {Y : BitVec 64} {K : List Nat} {p : Nat} (h : Hit2 m Y K p) (hp : p ≤ 6) :
    Miss2 m Y K p m.ws2 := by
  obtain ⟨h0, h1, h2, h3, h5, h6⟩ := h
  exact ⟨rfl, fun _ _ => rfl, fun _ => ⟨h0, h1, h2, h3⟩, h5, h6, fun h7 => absurd h7 (by omega)⟩

/-- The hit side with the slot's word 5 equal to the key's word 4. -/
theorem hit5 {m : TblImg} {Y : BitVec 64} {K : List Nat} (h : Hit2 m Y K 4)
    (hw : m.ws2.getD (Y.toNat / 8 + 5) 0 = kv K 4) : Hit2 m Y K 5 := by
  obtain ⟨h0, h1, h2, h3, -, -⟩ := h
  exact ⟨h0, h1, h2, h3, fun _ => hw, fun h6 => absurd h6 (by omega)⟩

/-- The hit side with the slot's word 6 equal to the key's word 5. -/
theorem hit6 {m : TblImg} {Y : BitVec 64} {K : List Nat} (h : Hit2 m Y K 5)
    (hw : m.ws2.getD (Y.toNat / 8 + 6) 0 = kv K 5) : Hit2 m Y K 6 := by
  obtain ⟨h0, h1, h2, h3, h5, -⟩ := h
  exact ⟨h0, h1, h2, h3, fun _ => h5 (Nat.le_refl 5), fun _ => hw⟩

end MCH

variable [XHost]

set_option maxHeartbeats 4000000 in
/-- **`kc4`**: the slot's word 5 compared with the key's word 4 (in `r8`); differs → `kcm4`; equal → `kz5` for at
most eight entries, else the key's word 5 loaded into `r8`, to `kc5`. -/
theorem r_kc4 : r_kc4_stmt := by
  intro V G dm dd k lows hk x R ra t Y
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, hk7, hY, hr9, hh, hr8⟩ := hpre
  obtain ⟨hdft, ⟨hok, ⟨hvok, htok, hsame⟩, hargs, hrdx, htop, hrdi, hdec, hlen, hwb, hsl, hlim48, hdd16, hrsp16,
    hlimr⟩, ⟨hacc, ⟨hvacc, htacc⟩, hwacc, hracc⟩, hstk, hrS, hal, hdd⟩ := id hF
  have hsiv : s.regs.rsi.toBitVec = t.regs.rsi.toBitVec := by rw [hsi]
  have hdxS : s.regs.rdx.toBitVec.toNat = x.vs.length := by rw [hdx]; exact hrdx
  have hracc' : RdOK (s.regs.rsi.toBitVec - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length) := by
    rw [hsiv]; exact hracc
  have htopS : 4 * x.vs.length ≤ s.regs.rsi.toBitVec.toNat := by rw [hsiv]; exact htop
  have hsiL := s.regs.rsi.toBitVec.isLt
  have h12 : x.vs.length ≤ 12 := hT.2
  have hge := T2.geom_end2 htok.geom
  have hY' := hY
  obtain ⟨hY64, hYlen⟩ := hY'
  have hw2 : WrOK x.vi.2.base2 (8 * x.vi.2.ws2.length) := htacc.2.1
  have hYc : (Y + 40#64).toNat = Y.toNat + 40 := T2.toNat_add_c (by omega)
  have hrc : RdOK (x.vi.2.base2 + Y + 40#64) 8 := RdOK.of_wr (T2.slot_wr hw2 40 (by omega))
  have hrd : x.vi.2.ws2.getD ((Y.toNat + 40) / 8) 0#64 >>> (8 * ((Y.toNat + 40) % 8)) =
      x.vi.2.ws2.getD (Y.toNat / 8 + 5) 0 := T2.rd_word _ (by omega) rfl
  refine wpS_r9 hr9 ?_
  simp only [MemF, Cells, ← words32_eq, tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
  rw [← hsiv]
  by_cases hlo : x.vs.length ≤ 8
  · xrun hk
    ·
      xcut (.kcm4 Y x.vi.2.ws2)
      · exact ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, hk7, hY, rfl,
          MCH.miss_of_hit hh (by omega), hr8⟩
      · simp only [MemF, Cells, ← words32_eq, tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
        rw [← hsiv]
        xsep hm
    ·
      rename_i heq _
      xcut (.kz5 Y)
      · exact ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, hlo, hY, rfl,
          MCH.hit5 hh (by rw [← hrd, heq, hr8])⟩
      · simp only [MemF, Cells, ← words32_eq, tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
        rw [← hsiv]
        xsep hm
    · exact absurd (ult_true_lt (by assumption) hdxS (by omega)) (by omega)
  · by_cases h9 : x.vs.length = 9
    · xrun hk
      · xcut (.kcm4 Y x.vi.2.ws2)
        · exact ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, hk7, hY, rfl,
            MCH.miss_of_hit hh (by omega), hr8⟩
        · simp only [MemF, Cells, ← words32_eq, tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
          rw [← hsiv]
          xsep hm
      · exact absurd (ult_false_le (by assumption) hdxS (by omega)) (by omega)
      ·
        rename_i heq _ _
        xcut (.kc5 Y)
        · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, by omega, hY, rfl,
            MCH.hit5 hh (by rw [← hrd, heq, hr8]), ?_⟩
          rw [ofs_eq (by omega) (by omega), T2.kv_one x t (n := 5) (by omega) (by omega) h12 (by omega)]
          congr 2
          omega
        · simp only [MemF, Cells, ← words32_eq, tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
          rw [← hsiv]
          xsep hm
      · exact (rdx_ne (by assumption) (by rw [hdxS, h9])).elim
    · xrun hk
      · xcut (.kcm4 Y x.vi.2.ws2)
        · exact ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, hk7, hY, rfl,
            MCH.miss_of_hit hh (by omega), hr8⟩
        · simp only [MemF, Cells, ← words32_eq, tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
          rw [← hsiv]
          xsep hm
      · exact absurd (ult_false_le (by assumption) hdxS (by omega)) (by omega)
      · exact absurd (rdx_of_eq (by assumption) (by omega)) (by omega)
      ·
        rename_i heq _ _
        xcut (.kc5 Y)
        · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, by omega, hY, rfl,
            MCH.hit5 hh (by rw [← hrd, heq, hr8]), ?_⟩
          rw [T2.kv_pair x t (n := 5) (by omega) (by omega) h12 (by omega)]
          try unfold ConLecheX86.Prove.Store.u64At
          rw [ofs_eq (by omega) (by omega)]
          have hj1 : (4 * x.vs.length - 40) / 4 + 1 = x.vs.length + 1 - 2 * 5 := by omega
          have hj : (4 * x.vs.length - 40) / 4 = x.vs.length - 2 * 5 := by omega
          rw [hj1, hj]
          rfl
        · simp only [MemF, Cells, ← words32_eq, tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
          rw [← hsiv]
          xsep hm

set_option maxHeartbeats 4000000 in
/-- **`kc5`**: the slot's word 6 compared with the key's word 5 (in `r8`); differs → `kcm5`; equal → `kz6` for at
most ten entries, else the key's word 6 loaded into `r8`, to `kc6`. -/
theorem r_kc5 : r_kc5_stmt := by
  intro V G dm dd k lows hk x R ra t Y
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, hk9, hY, hr9, hh, hr8⟩ := hpre
  obtain ⟨hdft, ⟨hok, ⟨hvok, htok, hsame⟩, hargs, hrdx, htop, hrdi, hdec, hlen, hwb, hsl, hlim48, hdd16, hrsp16,
    hlimr⟩, ⟨hacc, ⟨hvacc, htacc⟩, hwacc, hracc⟩, hstk, hrS, hal, hdd⟩ := id hF
  have hsiv : s.regs.rsi.toBitVec = t.regs.rsi.toBitVec := by rw [hsi]
  have hdxS : s.regs.rdx.toBitVec.toNat = x.vs.length := by rw [hdx]; exact hrdx
  have hracc' : RdOK (s.regs.rsi.toBitVec - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length) := by
    rw [hsiv]; exact hracc
  have htopS : 4 * x.vs.length ≤ s.regs.rsi.toBitVec.toNat := by rw [hsiv]; exact htop
  have hsiL := s.regs.rsi.toBitVec.isLt
  have h12 : x.vs.length ≤ 12 := hT.2
  have hge := T2.geom_end2 htok.geom
  have hY' := hY
  obtain ⟨hY64, hYlen⟩ := hY'
  have hw2 : WrOK x.vi.2.base2 (8 * x.vi.2.ws2.length) := htacc.2.1
  have hYc : (Y + 48#64).toNat = Y.toNat + 48 := T2.toNat_add_c (by omega)
  have hrc : RdOK (x.vi.2.base2 + Y + 48#64) 8 := RdOK.of_wr (T2.slot_wr hw2 48 (by omega))
  have hrd : x.vi.2.ws2.getD ((Y.toNat + 48) / 8) 0#64 >>> (8 * ((Y.toNat + 48) % 8)) =
      x.vi.2.ws2.getD (Y.toNat / 8 + 6) 0 := T2.rd_word _ (by omega) rfl
  refine wpS_r9 hr9 ?_
  simp only [MemF, Cells, ← words32_eq, tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
  rw [← hsiv]
  by_cases hlo : x.vs.length ≤ 10
  · xrun hk
    ·
      xcut (.kcm5 Y x.vi.2.ws2)
      · exact ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, hk9, hY, rfl,
          MCH.miss_of_hit hh (by omega), hr8⟩
      · simp only [MemF, Cells, ← words32_eq, tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
        rw [← hsiv]
        xsep hm
    ·
      rename_i heq _
      xcut (.kz6 Y)
      · exact ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, hlo, hY, rfl,
          MCH.hit6 hh (by rw [← hrd, heq, hr8])⟩
      · simp only [MemF, Cells, ← words32_eq, tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
        rw [← hsiv]
        xsep hm
    · exact absurd (ult_true_lt (by assumption) hdxS (by omega)) (by omega)
  · by_cases h11 : x.vs.length = 11
    · xrun hk
      · xcut (.kcm5 Y x.vi.2.ws2)
        · exact ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, hk9, hY, rfl,
            MCH.miss_of_hit hh (by omega), hr8⟩
        · simp only [MemF, Cells, ← words32_eq, tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
          rw [← hsiv]
          xsep hm
      · exact absurd (ult_false_le (by assumption) hdxS (by omega)) (by omega)
      ·
        rename_i heq _ _
        xcut (.kc6 Y)
        · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, by omega, hY, rfl,
            MCH.hit6 hh (by rw [← hrd, heq, hr8]), ?_⟩
          rw [ofs_eq (by omega) (by omega), T2.kv_one x t (n := 6) (by omega) (by omega) h12 (by omega)]
          congr 2
          omega
        · simp only [MemF, Cells, ← words32_eq, tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
          rw [← hsiv]
          xsep hm
      · exact (rdx_ne (by assumption) (by rw [hdxS, h11])).elim
    · xrun hk
      · xcut (.kcm5 Y x.vi.2.ws2)
        · exact ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, hk9, hY, rfl,
            MCH.miss_of_hit hh (by omega), hr8⟩
        · simp only [MemF, Cells, ← words32_eq, tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
          rw [← hsiv]
          xsep hm
      · exact absurd (ult_false_le (by assumption) hdxS (by omega)) (by omega)
      · exact absurd (rdx_of_eq (by assumption) (by omega)) (by omega)
      ·
        rename_i heq _ _
        xcut (.kc6 Y)
        · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, by omega, hY, rfl,
            MCH.hit6 hh (by rw [← hrd, heq, hr8]), ?_⟩
          rw [T2.kv_pair x t (n := 6) (by omega) (by omega) h12 (by omega)]
          try unfold ConLecheX86.Prove.Store.u64At
          rw [ofs_eq (by omega) (by omega)]
          have hj1 : (4 * x.vs.length - 48) / 4 + 1 = x.vs.length + 1 - 2 * 6 := by omega
          have hj : (4 * x.vs.length - 48) / 4 = x.vs.length - 2 * 6 := by omega
          rw [hj1, hj]
          rfl
        · simp only [MemF, Cells, ← words32_eq, tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
          rw [← hsiv]
          xsep hm

set_option maxHeartbeats 4000000 in
/-- **`kc6`**: the slot's word 7 compared with the key's word 6 (in `r8`); differs → `kcm6`; equal → the hit: the
slot's word 4 is returned, the store, the images and the cells unchanged. -/
theorem r_kc6 : r_kc6_stmt := by
  intro V G dm dd k lows hk x R ra t Y
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, hk11, hY, hr9, hh, hr8⟩ := hpre
  obtain ⟨hdft, ⟨hok, ⟨hvok, htok, hsame⟩, hargs, hrdx, htop, hrdi, hdec, hlen, hwb, hsl, hlim48, hdd16, hrsp16,
    hlimr⟩, ⟨hacc, ⟨hvacc, htacc⟩, hwacc, hracc⟩, hstk, hrS, hal, hdd⟩ := id hF
  have hge := T2.geom_end2 htok.geom
  have hY' := hY
  obtain ⟨hY64, hYlen⟩ := hY'
  have hw2 : WrOK x.vi.2.base2 (8 * x.vi.2.ws2.length) := htacc.2.1
  have hY32 : (Y + 32#64).toNat = Y.toNat + 32 := T2.toNat_add_c (by omega)
  have hY56 : (Y + 56#64).toNat = Y.toNat + 56 := T2.toNat_add_c (by omega)
  have hr32 : RdOK (x.vi.2.base2 + Y + 32#64) 8 := RdOK.of_wr (T2.slot_wr hw2 32 (by omega))
  have hr56 : RdOK (x.vi.2.base2 + Y + 56#64) 8 := RdOK.of_wr (T2.slot_wr hw2 56 (by omega))
  have hrR : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hrS
  have i32 : (Y.toNat + 32) / 8 = Y.toNat / 8 + 4 := by omega
  have i56 : (Y.toNat + 56) / 8 = Y.toNat / 8 + 7 := by omega
  refine wpS_r9 hr9 ?_
  simp only [MemF, tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
  xrun hk
  ·
    xcut (.kcm6 Y x.vi.2.ws2)
    · exact ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, hk11, hY, rfl,
        MCH.miss_of_hit hh (by omega), hr8⟩
    · simp only [MemF, tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
      xsep hm
  ·
    rename_i h7
    xend
    have e32 : (Y.toNat + 32) % 8 = 0 := by omega
    have e56 : (Y.toNat + 56) % 8 = 0 := by omega
    rw [e56, i56, Nat.mul_zero, BitVec.ushiftRight_zero, T2.getD0, hr8] at h7
    have hres := T2.hit_res x t htok hok.wf hrdi hsat hT hY hh h7
    obtain ⟨hbx, hbp, h12', h13, h14, h15⟩ := id hsaved
    refine rng_retT x.st x.img x.vi x.top0 x.k0 x.gen x.ws x.c0 hdd ?_ hdf hsaved hkept
      ⟨?_, hok, ⟨hvok, htok, hsame⟩, ⟨hvacc, htacc⟩, Grow2.refl _, hlen, TabOut.same _ _ _ _⟩ ?_
    · show s.regs.rsp.toBitVec + 8#64 = _
      rw [hsp]
    · rw [hres, e32, i32, Nat.mul_zero, BitVec.ushiftRight_zero]
      rfl
    · rw [← hsp, ← h14, ← h15, T2.cells_vi]
      simp only [tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
      xsep hm

/-! The types are the cut file's statements. -/
example : r_kc4_stmt := r_kc4
example : r_kc5_stmt := r_kc5
example : r_kc6_stmt := r_kc6

end ConLecheX86.F2.Prove.Kept.RangeMF3
