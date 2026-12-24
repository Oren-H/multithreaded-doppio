import ConLecheX86.Hand.Memo.RangeT2MissLem
import ConLecheX86.F2.Store.GivenReads

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Kept.RangeMF3
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.Range
open ConLecheX86.F2.Prove.Kept.MemoTable ConLecheX86.F2.Prove.Walk.InstMemo
open ConLecheX86.F2.Prove.Kept.RangeMF3.T2M
open ConLecheX86.F2.Store.Given (wpS_frame)

variable [XHost]

set_option maxHeartbeats 4000000 in
/-- **`kzm4`**: the slot's word 5 zeroed (the key's word 4 is 0 for at most six entries), to `kzm5`. -/
theorem r_kzm4 : r_kzm4_stmt := by
  intro V G en dm dd k lows hk x R ra t Y ws
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, hk6, hY, hr9, hmiss⟩ := hpre
  obtain ⟨hdft, ⟨hok, ⟨hvok, htok, hsame⟩, hargs, hrdx, htop, hrdi, hdec, hlen, hwb, hsl, hlim48, hdd16, hrsp16,
    hlimr⟩, ⟨hacc, ⟨hvacc, htacc⟩, hwacc, hracc⟩, hstk, hrS, hal, hdd⟩ := id hF
  have hge := T2.geom_end2 htok.geom
  have hY' := hY
  obtain ⟨hY64, hYlen⟩ := hY'
  have hw2 : WrOK x.vi.2.base2 (8 * x.vi.2.ws2.length) := htacc.2.1
  have hY40 : (Y + 40#64).toNat = Y.toNat + 40 := T2.toNat_add_c (by lia)
  have hw40 : WrOK (x.vi.2.base2 + Y + 40#64) 8 := T2.slot_wr hw2 40 (by lia)
  have hlw : ws.length = x.vi.2.ws2.length := hmiss.1
  refine wpS_r9 hr9 ?_
  simp only [MemF, Cells, StoreCells2, HotCellsApp2, HotCells, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
  have hvl : (vsN x).length = x.vs.length := List.length_map _
  have e40 : (Y.toNat + 40) % 8 = 0 := by lia
  have i40 : (Y.toNat + 40) / 8 = Y.toNat / 8 + 5 := by lia
  refine wpS_frame (A := (x.vi.2.base2 ↦₆₄* ws)) (by xent) (fun F hF => ?_)
  xrun hk
  all_goals subst hF
  xcut (.kzm5 Y (ws.set (Y.toNat / 8 + 5) 0#64))
  · exact ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, by lia, hY, rfl,
      miss2_5 hY hmiss (kv_zero' (vs := vsN x) rfl (by lia) (by lia) (by lia)).symm⟩
  · simp only [e40, i40, putW_W64] at hm
    simp only [MemF, Cells, StoreCells2, HotCellsApp2, HotCells, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
    xsep hm

set_option maxHeartbeats 4000000 in
/-- **`kzm5`**: the slot's word 6 zeroed (the key's word 5 is 0 for at most eight entries), to `kzm6`. -/
theorem r_kzm5 : r_kzm5_stmt := by
  intro V G en dm dd k lows hk x R ra t Y ws
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, hk6, hY, hr9, hmiss⟩ := hpre
  obtain ⟨hdft, ⟨hok, ⟨hvok, htok, hsame⟩, hargs, hrdx, htop, hrdi, hdec, hlen, hwb, hsl, hlim48, hdd16, hrsp16,
    hlimr⟩, ⟨hacc, ⟨hvacc, htacc⟩, hwacc, hracc⟩, hstk, hrS, hal, hdd⟩ := id hF
  have hge := T2.geom_end2 htok.geom
  have hY' := hY
  obtain ⟨hY64, hYlen⟩ := hY'
  have hw2 : WrOK x.vi.2.base2 (8 * x.vi.2.ws2.length) := htacc.2.1
  have hY48 : (Y + 48#64).toNat = Y.toNat + 48 := T2.toNat_add_c (by lia)
  have hw48 : WrOK (x.vi.2.base2 + Y + 48#64) 8 := T2.slot_wr hw2 48 (by lia)
  have hlw : ws.length = x.vi.2.ws2.length := hmiss.1
  refine wpS_r9 hr9 ?_
  simp only [MemF, Cells, StoreCells2, HotCellsApp2, HotCells, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
  have hvl : (vsN x).length = x.vs.length := List.length_map _
  have e48 : (Y.toNat + 48) % 8 = 0 := by lia
  have i48 : (Y.toNat + 48) / 8 = Y.toNat / 8 + 6 := by lia
  refine wpS_frame (A := (x.vi.2.base2 ↦₆₄* ws)) (by xent) (fun F hF => ?_)
  xrun hk
  all_goals subst hF
  xcut (.kzm6 Y (ws.set (Y.toNat / 8 + 6) 0#64))
  · exact ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, by lia, hY, rfl,
      miss2_6 hY hmiss (kv_zero' (vs := vsN x) rfl (by lia) (by lia) (by lia)).symm⟩
  · simp only [e48, i48, putW_W64] at hm
    simp only [MemF, Cells, StoreCells2, HotCellsApp2, HotCells, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
    xsep hm

set_option maxHeartbeats 4000000 in
theorem r_kzm6 : r_kzm6_stmt := by
  intro V G en dm dd k lows hk x R ra t Y ws
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, hk6, hY, hr9, hmiss⟩ := hpre
  obtain ⟨hdft, ⟨hok, ⟨hvok, htok, hsame⟩, hargs, hrdx, htop, hrdi, hdec, hlen, hwb, hsl, hlim48, hdd16, hrsp16,
    hlimr⟩, ⟨hacc, ⟨hvacc, htacc⟩, hwacc, hracc⟩, hstk, hrS, hal, hdd⟩ := id hF
  have hge := T2.geom_end2 htok.geom
  have hY' := hY
  obtain ⟨hY64, hYlen⟩ := hY'
  have hw2 : WrOK x.vi.2.base2 (8 * x.vi.2.ws2.length) := htacc.2.1
  have hY56 : (Y + 56#64).toNat = Y.toNat + 56 := T2.toNat_add_c (by lia)
  have hw56 : WrOK (x.vi.2.base2 + Y + 56#64) 8 := T2.slot_wr hw2 56 (by lia)
  have hlw : ws.length = x.vi.2.ws2.length := hmiss.1
  have hvl : (vsN x).length = x.vs.length := List.length_map _
  refine wpS_r9 hr9 ?_
  simp only [MemF, Cells, StoreCells2, HotCellsApp2, HotCells, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
  have e56 : (Y.toNat + 56) % 8 = 0 := by lia
  have i56 : (Y.toNat + 56) / 8 = Y.toNat / 8 + 7 := by lia
  refine wpS_frame (A := (x.vi.2.base2 ↦₆₄* ws)) (by xent) (fun F hF => ?_)
  xrun hk
  all_goals subst hF
  xcut (.imrun (.t2 Y (ws.set (Y.toNat / 8 + 7) 0#64)))
  · exact ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, by unfold TwoK at hT; lia, rfl, hY,
      miss2_7 hY hmiss (kv_zero' (vs := vsN x) rfl (by lia) (by lia) (by lia)).symm, hT⟩
  · simp only [e56, i56, putW_W64] at hm
    simp only [MemF, Pend.img, Cells, StoreCells2, HotCellsApp2, HotCells, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
    xsep hm

set_option maxHeartbeats 4000000 in
theorem r_kcm6 : r_kcm6_stmt := by
  intro V G en dm dd k lows hk x R ra t Y ws
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, hk6, hY, hr9, hmiss, hr8⟩ := hpre
  obtain ⟨hdft, ⟨hok, ⟨hvok, htok, hsame⟩, hargs, hrdx, htop, hrdi, hdec, hlen, hwb, hsl, hlim48, hdd16, hrsp16,
    hlimr⟩, ⟨hacc, ⟨hvacc, htacc⟩, hwacc, hracc⟩, hstk, hrS, hal, hdd⟩ := id hF
  have hge := T2.geom_end2 htok.geom
  have hY' := hY
  obtain ⟨hY64, hYlen⟩ := hY'
  have hw2 : WrOK x.vi.2.base2 (8 * x.vi.2.ws2.length) := htacc.2.1
  have hY56 : (Y + 56#64).toNat = Y.toNat + 56 := T2.toNat_add_c (by lia)
  have hw56 : WrOK (x.vi.2.base2 + Y + 56#64) 8 := T2.slot_wr hw2 56 (by lia)
  have hlw : ws.length = x.vi.2.ws2.length := hmiss.1
  have hvl : (vsN x).length = x.vs.length := List.length_map _
  refine wpS_r9 hr9 ?_
  simp only [MemF, Cells, StoreCells2, HotCellsApp2, HotCells, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
  have e56 : (Y.toNat + 56) % 8 = 0 := by lia
  have i56 : (Y.toNat + 56) / 8 = Y.toNat / 8 + 7 := by lia
  refine wpS_frame (A := (x.vi.2.base2 ↦₆₄* ws)) (by xent) (fun F hF => ?_)
  xrun hk
  all_goals subst hF
  xcut (.imrun (.t2 Y (ws.set (Y.toNat / 8 + 7) s.regs.r8.toBitVec)))
  · exact ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, by unfold TwoK at hT; lia, rfl, hY,
      miss2_7 hY hmiss hr8, hT⟩
  · simp only [e56, i56, putW_W64] at hm
    simp only [MemF, Pend.img, Cells, StoreCells2, HotCellsApp2, HotCells, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
    xsep hm

set_option maxHeartbeats 4000000 in
/-- **`kbobs`**: the key's words 0-3 (in `r10`, `r11`, `rax`, `r8`) written into the slot's words 0-3; to `kcobs`
for more than six entries, else to `kzm4`. -/
theorem r_kbobs : r_kbobs_stmt := by
  intro V G en dm dd k lows hk x R ra t Y
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, hY, hr9, hr10, hr11, hrax, hr8⟩ := hpre
  obtain ⟨hdft, ⟨hok, ⟨hvok, htok, hsame⟩, hargs, hrdx, htop, hrdi, hdec, hlen, hwb, hsl, hlim48, hdd16, hrsp16,
    hlimr⟩, ⟨hacc, ⟨hvacc, htacc⟩, hwacc, hracc⟩, hstk, hrS, hal, hdd⟩ := id hF
  have hge := T2.geom_end2 htok.geom
  have hY' := hY
  obtain ⟨hY64, hYlen⟩ := hY'
  have hw2 : WrOK x.vi.2.base2 (8 * x.vi.2.ws2.length) := htacc.2.1
  have hY8 : (Y + 8#64).toNat = Y.toNat + 8 := T2.toNat_add_c (by lia)
  have hY16 : (Y + 16#64).toNat = Y.toNat + 16 := T2.toNat_add_c (by lia)
  have hY24 : (Y + 24#64).toNat = Y.toNat + 24 := T2.toNat_add_c (by lia)
  have hw0 : WrOK (x.vi.2.base2 + Y) 8 := by
    have := T2.slot_wr hw2 0 (Y := Y) (by lia); simpa using this
  have hw8 : WrOK (x.vi.2.base2 + Y + 8#64) 8 := T2.slot_wr hw2 8 (by lia)
  have hw16 : WrOK (x.vi.2.base2 + Y + 16#64) 8 := T2.slot_wr hw2 16 (by lia)
  have hw24 : WrOK (x.vi.2.base2 + Y + 24#64) 8 := T2.slot_wr hw2 24 (by lia)
  refine wpS_r9 hr9 ?_
  simp only [MemF, Cells, StoreCells2, HotCellsApp2, HotCells, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
  have e8 : (Y.toNat + 8) % 8 = 0 := by lia
  have i8 : (Y.toNat + 8) / 8 = Y.toNat / 8 + 1 := by lia
  have e16 : (Y.toNat + 16) % 8 = 0 := by lia
  have i16 : (Y.toNat + 16) / 8 = Y.toNat / 8 + 2 := by lia
  have e24 : (Y.toNat + 24) % 8 = 0 := by lia
  have i24 : (Y.toNat + 24) / 8 = Y.toNat / 8 + 3 := by lia
  refine wpS_frame (A := (x.vi.2.base2 ↦₆₄* x.vi.2.ws2)) (by xent) (fun F hF => ?_)
  xrun hk
  all_goals subst hF
  ·
    have h1 := ult_eq (by assumption : (6#64).ult s.regs.rdx.toBitVec = true)
    rw [hdx] at h1
    simp only [decide_eq_true_eq, BitVec.toNat_ofNat] at h1
    xcut (.kcobs Y (keyed4 x.vi.2.ws2 Y s.regs.r10.toBitVec s.regs.r11.toBitVec s.regs.rax.toBitVec
      s.regs.r8.toBitVec))
    · exact ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, by lia, hY, rfl,
        miss2_4 hY hr10 hr11 hrax hr8⟩
    · simp only [e8, i8, e16, i16, e24, i24, putW_W64] at hm
      simp only [MemF, keyed4, Cells, StoreCells2, HotCellsApp2, HotCells, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
      xsep hm
  ·
    have h1 := ult_eq (by assumption : (6#64).ult s.regs.rdx.toBitVec = false)
    rw [hdx] at h1
    simp only [decide_eq_false_iff_not, BitVec.toNat_ofNat] at h1
    xcut (.kzm4 Y (keyed4 x.vi.2.ws2 Y s.regs.r10.toBitVec s.regs.r11.toBitVec s.regs.rax.toBitVec
      s.regs.r8.toBitVec))
    · exact ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, by lia, hY, rfl,
        miss2_4 hY hr10 hr11 hrax hr8⟩
    · simp only [e8, i8, e16, i16, e24, i24, putW_W64] at hm
      simp only [MemF, keyed4, Cells, StoreCells2, HotCellsApp2, HotCells, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
      xsep hm

set_option maxHeartbeats 4000000 in
/-- **`kcobs`**: the key's word 4 loaded into `r8` (the entry `k - 7` alone for seven entries, else the entries
`k - 7` and `k - 8`), to `kcm4`. -/
theorem r_kcobs : r_kcobs_stmt := by
  intro V G en dm dd k lows hk x R ra t Y ws
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, hk7, hY, hr9, hmiss⟩ := hpre
  obtain ⟨hdft, ⟨hok, ⟨hvok, htok, hsame⟩, hargs, hrdx, htop, hrdi, hdec, hlen, hwb, hsl, hlim48, hdd16, hrsp16,
    hlimr⟩, ⟨hacc, ⟨hvacc, htacc⟩, hwacc, hracc⟩, hstk, hrS, hal, hdd⟩ := id hF
  have hsiv : s.regs.rsi.toBitVec = t.regs.rsi.toBitVec := by rw [hsi]
  have hdxS : s.regs.rdx.toBitVec.toNat = x.vs.length := by rw [hdx]; exact hrdx
  have hracc' : RdOK (s.regs.rsi.toBitVec - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length) := by
    rw [hsiv]; exact hracc
  have htopS : 4 * x.vs.length ≤ s.regs.rsi.toBitVec.toNat := by rw [hsiv]; exact htop
  have hsiL := s.regs.rsi.toBitVec.isLt
  have h12 : x.vs.length ≤ 12 := hT.2
  simp only [MemF, Cells, ← words32_eq]
  rw [← hsiv]
  refine wpS_frame (A := (X86WP.Heap.pointsToWords32 (s.regs.rsi.toBitVec - BitVec.ofNat 64 (4 * x.vs.length)) x.vs)) (by xent) (fun F hF => ?_)
  by_cases h7 : x.vs.length = 7
  · xstep 4
    all_goals subst hF
    ·
      xcut (.kcm4 Y ws)
      · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, hk7, hY, hr9, hmiss, ?_⟩
        rw [ofs_eq (by lia) (by lia), T2.kv_one x t (n := 4) (by lia) (by lia) h12 (by lia)]
        congr 2
        lia
      · simp only [MemF, Cells, ← words32_eq]
        rw [← hsiv]
        xsep hm
    · exact (rdx_ne (by assumption) (by rw [hdxS, h7])).elim
  · have hk8 : 8 ≤ x.vs.length := by lia
    xrun hk
    all_goals subst hF
    · exact absurd (rdx_of_eq (by assumption) (by lia)) (by lia)
    ·
      xcut (.kcm4 Y ws)
      · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, hk7, hY, hr9, hmiss, ?_⟩
        rw [T2.kv_pair x t (n := 4) (by lia) (by lia) h12 (by lia)]
        try unfold ConLecheX86.Prove.Store.u64At
        rw [ofs_eq (by lia) (by lia)]
        have hj1 : (4 * x.vs.length - 32) / 4 + 1 = x.vs.length + 1 - 2 * 4 := by lia
        have hj : (4 * x.vs.length - 32) / 4 = x.vs.length - 2 * 4 := by lia
        rw [hj1, hj]
        rfl
      · simp only [MemF, Cells, ← words32_eq]
        rw [← hsiv]
        xsep hm

set_option maxHeartbeats 4000000 in
/-- **`kcm4`**: the slot's word 5 written with the key's word 4; to `kzm5` for at most eight entries, else the
key's word 5 loaded into `r8`, to `kcm5`. -/
theorem r_kcm4 : r_kcm4_stmt := by
  intro V G en dm dd k lows hk x R ra t Y ws
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, hk7, hY, hr9, hmiss, hr8⟩ := hpre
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
  have hYc : (Y + 40#64).toNat = Y.toNat + 40 := T2.toNat_add_c (by lia)
  have hwc : WrOK (x.vi.2.base2 + Y + 40#64) 8 := T2.slot_wr hw2 40 (by lia)
  have hlw : ws.length = x.vi.2.ws2.length := hmiss.1
  have ec : (Y.toNat + 40) % 8 = 0 := by lia
  have ic : (Y.toNat + 40) / 8 = Y.toNat / 8 + 5 := by lia
  refine wpS_r9 hr9 ?_
  simp only [MemF, Cells, ← words32_eq, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
  rw [← hsiv]
  refine wpS_frame (A := (x.vi.2.base2 ↦₆₄* ws) ∗ (X86WP.Heap.pointsToWords32 (s.regs.rsi.toBitVec - BitVec.ofNat 64 (4 * x.vs.length)) x.vs)) (by xent) (fun F hF => ?_)
  by_cases hlo : x.vs.length ≤ 8
  · xstep 4
    all_goals subst hF
    ·
      xcut (.kzm5 Y (ws.set (Y.toNat / 8 + 5) s.regs.r8.toBitVec))
      · exact ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, hlo, hY, rfl,
          miss2_5 hY hmiss hr8⟩
      · simp only [ec, ic, putW_W64] at hm
        simp only [MemF, Cells, ← words32_eq, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
        rw [← hsiv]
        xsep hm
    · exact absurd (ult_true_lt (by assumption) hdxS (by lia)) (by lia)
  · by_cases heq : x.vs.length = 9
    · xstep 7
      all_goals subst hF
      · exact absurd (ult_false_le (by assumption) hdxS (by lia)) (by lia)
      ·
        xcut (.kcm5 Y (ws.set (Y.toNat / 8 + 5) s.regs.r8.toBitVec))
        · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, by lia, hY, rfl,
            miss2_5 hY hmiss hr8, ?_⟩
          rw [ofs_eq (by lia) (by lia), T2.kv_one x t (n := 5) (by lia) (by lia) h12 (by lia)]
          congr 2
          lia
        · simp only [ec, ic, putW_W64] at hm
          simp only [MemF, Cells, ← words32_eq, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
          rw [← hsiv]
          xsep hm
      · exact (rdx_ne (by assumption) (by rw [hdxS, heq])).elim
    · xrun hk
      all_goals subst hF
      · exact absurd (ult_false_le (by assumption) hdxS (by lia)) (by lia)
      · exact absurd (rdx_of_eq (by assumption) (by lia)) (by lia)
      ·
        xcut (.kcm5 Y (ws.set (Y.toNat / 8 + 5) s.regs.r8.toBitVec))
        · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, by lia, hY, rfl,
            miss2_5 hY hmiss hr8, ?_⟩
          rw [T2.kv_pair x t (n := 5) (by lia) (by lia) h12 (by lia)]
          try unfold ConLecheX86.Prove.Store.u64At
          rw [ofs_eq (by lia) (by lia)]
          have hj1 : (4 * x.vs.length - 40) / 4 + 1 = x.vs.length + 1 - 2 * 5 := by lia
          have hj : (4 * x.vs.length - 40) / 4 = x.vs.length - 2 * 5 := by lia
          rw [hj1, hj]
          rfl
        · simp only [ec, ic, putW_W64] at hm
          simp only [MemF, Cells, ← words32_eq, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
          rw [← hsiv]
          xsep hm

set_option maxHeartbeats 4000000 in
/-- **`kcm5`**: the slot's word 6 written with the key's word 5; to `kzm6` for at most ten entries, else the
key's word 6 loaded into `r8`, to `kcm6`. -/
theorem r_kcm5 : r_kcm5_stmt := by
  intro V G en dm dd k lows hk x R ra t Y ws
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, hk7, hY, hr9, hmiss, hr8⟩ := hpre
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
  have hYc : (Y + 48#64).toNat = Y.toNat + 48 := T2.toNat_add_c (by lia)
  have hwc : WrOK (x.vi.2.base2 + Y + 48#64) 8 := T2.slot_wr hw2 48 (by lia)
  have hlw : ws.length = x.vi.2.ws2.length := hmiss.1
  have ec : (Y.toNat + 48) % 8 = 0 := by lia
  have ic : (Y.toNat + 48) / 8 = Y.toNat / 8 + 6 := by lia
  refine wpS_r9 hr9 ?_
  simp only [MemF, Cells, ← words32_eq, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
  rw [← hsiv]
  refine wpS_frame (A := (x.vi.2.base2 ↦₆₄* ws) ∗ (X86WP.Heap.pointsToWords32 (s.regs.rsi.toBitVec - BitVec.ofNat 64 (4 * x.vs.length)) x.vs)) (by xent) (fun F hF => ?_)
  by_cases hlo : x.vs.length ≤ 10
  · xstep 4
    all_goals subst hF
    ·
      xcut (.kzm6 Y (ws.set (Y.toNat / 8 + 6) s.regs.r8.toBitVec))
      · exact ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, hlo, hY, rfl,
          miss2_6 hY hmiss hr8⟩
      · simp only [ec, ic, putW_W64] at hm
        simp only [MemF, Cells, ← words32_eq, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
        rw [← hsiv]
        xsep hm
    · exact absurd (ult_true_lt (by assumption) hdxS (by lia)) (by lia)
  · by_cases heq : x.vs.length = 11
    · xstep 7
      all_goals subst hF
      · exact absurd (ult_false_le (by assumption) hdxS (by lia)) (by lia)
      ·
        xcut (.kcm6 Y (ws.set (Y.toNat / 8 + 6) s.regs.r8.toBitVec))
        · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, by lia, hY, rfl,
            miss2_6 hY hmiss hr8, ?_⟩
          rw [ofs_eq (by lia) (by lia), T2.kv_one x t (n := 6) (by lia) (by lia) h12 (by lia)]
          congr 2
          lia
        · simp only [ec, ic, putW_W64] at hm
          simp only [MemF, Cells, ← words32_eq, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
          rw [← hsiv]
          xsep hm
      · exact (rdx_ne (by assumption) (by rw [hdxS, heq])).elim
    · xrun hk
      all_goals subst hF
      · exact absurd (ult_false_le (by assumption) hdxS (by lia)) (by lia)
      · exact absurd (rdx_of_eq (by assumption) (by lia)) (by lia)
      ·
        xcut (.kcm6 Y (ws.set (Y.toNat / 8 + 6) s.regs.r8.toBitVec))
        · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hsat⟩, hT, by lia, hY, rfl,
            miss2_6 hY hmiss hr8, ?_⟩
          rw [T2.kv_pair x t (n := 6) (by lia) (by lia) h12 (by lia)]
          try unfold ConLecheX86.Prove.Store.u64At
          rw [ofs_eq (by lia) (by lia)]
          have hj1 : (4 * x.vs.length - 48) / 4 + 1 = x.vs.length + 1 - 2 * 6 := by lia
          have hj : (4 * x.vs.length - 48) / 4 = x.vs.length - 2 * 6 := by lia
          rw [hj1, hj]
          rfl
        · simp only [ec, ic, putW_W64] at hm
          simp only [MemF, Cells, ← words32_eq, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
          rw [← hsiv]
          xsep hm

/-! The types are the cut file's statements. -/
example : r_kbobs_stmt := r_kbobs
example : r_kzm4_stmt := r_kzm4
example : r_kzm5_stmt := r_kzm5
example : r_kzm6_stmt := r_kzm6
example : r_kcobs_stmt := r_kcobs
example : r_kcm4_stmt := r_kcm4
example : r_kcm5_stmt := r_kcm5
example : r_kcm6_stmt := r_kcm6

end ConLecheX86.F2.Prove.Kept.RangeMF3
