import ConLecheX86.F2.Prove.Store.GenVarCuts2
import ConLecheX86.F2.Store.GenNext2
import ConLecheX86.F2.Prove.Store.KeyLoop
import ConLecheX86.F2.Prove.Store.FixMissRun2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Hand.Prove.Store.HotSeq (placeOf left left_zero left_succ left_low4 left_above)

namespace ConLecheX86.F2.Prove.Store.GenVar
open_if_ns ConLecheX86.Prove.Store.GenVar ConLecheX86.Prove.Store ConLecheX86.Prove

set_option linter.unusedSectionVars false

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : GenFix.Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (genVarRC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand, hrdi, hrsi, hnl⟩,
    ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs⟩ := hpre
  have hG : WrOK x.g.base (8 * x.g.n) := hga
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [genVarRC_pre]
  simp only [StoreCells2, HotCellsApp2, HotCells, GenCells]
  rw [← h14, ← h15]
  have hlenl : x.img.us.length = x.img.limit := hok.arena.len.trans hok.limit.symm
  have hlen32 : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hspan := var_span hvar
  have hkpos := var_klen_pos hvar
  have hw33 := var_words_lt hvar hfit
  have hu := var_units hvar
  have hof := var_off hvar
  have hdi : (s.regs.rsi.toBitVec + s.regs.rdi.toBitVec).toNat = x.v.words := by
    rw [BitVec.toNat_add, hrsi, hrdi]
    omega
  have hcx : (s.regs.rsi.toBitVec + 2#64).toNat = genOff x.v + 1 + 1 := by
    rw [BitVec.toNat_add, hrsi]
    simp only [BitVec.toNat_ofNat]
    omega
  xrun hk
  all_goals
    rw [idx_c hrsi (by omega), hpart_zero2 (cand_tag hcand hvar),
      idx_r9_8 (r9 := s.regs.r15.toBitVec + BitVec.ofNat 64 x.img.top * 4#64) rfl hrsi (by omega)
        (m := x.img.top + 2 * (genOff x.v + 1 + 0)) (by omega),
      hcand.key 0 hkpos, hpart_succ x.v hkpos]
  ·
    have hlt : BitVec.ult (s.regs.rsi.toBitVec + 2#64) (s.regs.rsi.toBitVec + s.regs.rdi.toBitVec) = false := by
      with_reducible assumption
    have hjL : 0 + 1 = (genKeyWords x.v).length := by
      rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, hcx, hdi] at hlt
      omega
    have hsh : keyLong x.v = false := by
      rw [← Bool.not_eq_true, keyLong_iff hnl]; omega
    rw [hjL, hpart_full hvar hsh]
    xcut .hashed
    · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
        ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hdi, hrsi, rfl⟩, rfl⟩
    · rw [hsp, h14, h15] at hm
      simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
  ·
    have hlt : BitVec.ult (s.regs.rsi.toBitVec + 2#64) (s.regs.rsi.toBitVec + s.regs.rdi.toBitVec) = true := by
      with_reducible assumption
    have h1L : 1 < (genKeyWords x.v).length := by
      rw [BitVec.ult_eq_decide, decide_eq_true_eq, hcx, hdi] at hlt
      omega
    have hsh : keyLong x.v = false := by
      have hlt16 : BitVec.ult (s.regs.rsi.toBitVec + s.regs.rdi.toBitVec) 16#64 = true := by with_reducible assumption
      rw [BitVec.ult_eq_decide, decide_eq_true_eq, hdi, show (16#64).toNat = 16 from rfl] at hlt16
      rw [← Bool.not_eq_true, keyLong_iff hnl]; omega
    xcut (.hash 1)
    · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
        ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hdi, hrsi, rfl⟩,
        hcx, h1L, KeyRest.of_hpart hvar hsh 1, rfl⟩
    · rw [hsp, h14, h15] at hm
      simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    · show 2 ^ 100 + (x.v.words - 1) < 2 ^ 128
      omega
  ·
    have hge : BitVec.ult (s.regs.rsi.toBitVec + s.regs.rdi.toBitVec) 16#64 = false := by with_reducible assumption
    have h16 : 16 ≤ x.v.words := by
      rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, hdi, show (16#64).toNat = 16 from rfl] at hge
      omega
    have hdi4 : (s.regs.rsi.toBitVec + s.regs.rdi.toBitVec - 4#64).toNat + 4 = x.v.words := by
      rw [BitVec.toNat_sub, hdi]
      simp only [BitVec.toNat_ofNat]
      omega
    xcut (.hash4 1)
    · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
        ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hdi4, hrsi, rfl⟩,
        hcx, by omega, KeyRest4.start hvar ((keyLong_iff hnl).2 h16), rfl⟩
    · rw [hsp, h14, h15] at hm
      simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    · show 2 ^ 101 + (x.v.words - 1) < 2 ^ 128
      omega

set_option maxHeartbeats 4000000 in
theorem r_hash {k : Nat} (hk : XInfixAt code k) (x : GenFix.Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (j : Nat) :
    (cuts x R ra t).Region (genVarRC.Outcome 0 x R ra t) (.hash j) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩,
    ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩, hrcx, hj, hrax, hr10⟩ := hpre
  have hG : WrOK x.g.base (8 * x.g.n) := hga
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
  rw [← h14, ← h15]
  have hlenl : x.img.us.length = x.img.limit := hok.arena.len.trans hok.limit.symm
  have hlen32 : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hspan := var_span hvar
  have hw33 := var_words_lt hvar hfit
  have hu := var_units hvar
  have h9n := r9_toNat hr9 (by omega)
  have hcx : (s.regs.rcx.toBitVec + 1#64).toNat = genOff x.v + 1 + (j + 1) := by
    rw [BitVec.toNat_add, hrcx]
    simp only [BitVec.toNat_ofNat]
    omega
  xrun hk
  ·
    have hlt : (s.regs.rcx.toBitVec + 1#64).ult s.regs.rdi.toBitVec = true := by with_reducible assumption
    have hst := KeyLoop.one hrax hj hr10
    rw [idx_r9 hr9 hrcx (by omega), hcand.key j hj]
    generalize (s.regs.rax.toBitVec ^^^ (genKeyWords x.v).getD j 0#64) * s.regs.r10.toBitVec = A at hst ⊢
    have hj1 : j + 1 < (genKeyWords x.v).length := by
      rw [BitVec.ult_eq_decide, decide_eq_true_eq, hcx, hrdi] at hlt
      omega
    xcut (.hash (j + 1))
    · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
        ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩,
        hcx, hj1, hst, hr10⟩
    · rw [h14, h15] at hm
      simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    · show 2 ^ 100 + (x.v.words - (j + 1)) < 2 ^ 100 + (x.v.words - j)
      omega
  ·
    have hlt : (s.regs.rcx.toBitVec + 1#64).ult s.regs.rdi.toBitVec = false := by with_reducible assumption
    have hjL : j + 1 = (genKeyWords x.v).length := by
      rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, hcx, hrdi] at hlt
      omega
    rw [idx_r9 hr9 hrcx (by omega), hcand.key j hj, (KeyLoop.one hrax hj hr10).done (by omega)]
    xcut .hashed
    · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
        ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩, rfl⟩
    · rw [h14, h15] at hm
      simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    · show 2 ^ 99 < 2 ^ 100 + (x.v.words - j)
      omega

set_option maxHeartbeats 4000000 in
theorem r_hash4 {k : Nat} (hk : XInfixAt code k) (x : GenFix.Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (j : Nat) :
    (cuts x R ra t).Region (genVarRC.Outcome 0 x R ra t) (.hash4 j) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩,
    ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩, hrcx, hj4, hkey, hr10⟩ := hpre
  have hG : WrOK x.g.base (8 * x.g.n) := hga
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
  rw [← h14, ← h15]
  have hlenl : x.img.us.length = x.img.limit := hok.arena.len.trans hok.limit.symm
  have hlen32 : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hspan := var_span hvar
  have hw33 := var_words_lt hvar hfit
  have hu := var_units hvar
  have h9n := r9_toNat hr9 (by omega)
  have hcx : (s.regs.rcx.toBitVec + 4#64).toNat = genOff x.v + 1 + (j + 4) := by
    rw [BitVec.toNat_add, hrcx]
    simp only [BitVec.toNat_ofNat]
    omega
  have hdi : (s.regs.rdi.toBitVec + 4#64).toNat = x.v.words := by
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    omega
  have o0 := off_disp (m := 0) hr9 hrcx (by omega)
  have o1 := off_disp (m := 1) hr9 hrcx (by omega)
  have o2 := off_disp (m := 2) hr9 hrcx (by omega)
  have o3 := off_disp (m := 3) hr9 hrcx (by omega)
  simp only [Nat.mul_zero, Nat.mul_one, Nat.reduceMul, BitVec.add_zero, Nat.add_zero, BitVec.ofNat_eq_ofNat] at o0 o1 o2 o3
  have hkey4 := KeyLoop.four hkey hj4 hr10
  have r0 : RdOK (s.regs.r9.toBitVec + s.regs.rcx.toBitVec * 8#64) 8 := RdOK.within hB (by rw [o0]; omega)
  have r1 : RdOK (s.regs.r9.toBitVec + s.regs.rcx.toBitVec * 8#64 + 8#64) 8 := RdOK.within hB (by rw [o1]; omega)
  have r2 : RdOK (s.regs.r9.toBitVec + s.regs.rcx.toBitVec * 8#64 + 16#64) 8 := RdOK.within hB (by rw [o2]; omega)
  have r3 : RdOK (s.regs.r9.toBitVec + s.regs.rcx.toBitVec * 8#64 + 24#64) 8 := RdOK.within hB (by rw [o3]; omega)
  refine FixRun.wpS_rdU (FixRun.rd_offU (i := x.img.top + 2 * (genOff x.v + 1 + j)) (by xent) (o0.trans (by omega)) (by omega)) (fun rd0 => ?_)
  refine FixRun.wpS_rdU (FixRun.rd_offU (i := x.img.top + 2 * (genOff x.v + 1 + (j + 1))) (by xent) (o1.trans (by omega)) (by omega)) (fun rd1 => ?_)
  refine FixRun.wpS_rdU (FixRun.rd_offU (i := x.img.top + 2 * (genOff x.v + 1 + (j + 2))) (by xent) (o2.trans (by omega)) (by omega)) (fun rd2 => ?_)
  refine FixRun.wpS_rdU (FixRun.rd_offU (i := x.img.top + 2 * (genOff x.v + 1 + (j + 3))) (by xent) (o3.trans (by omega)) (by omega)) (fun rd3 => ?_)
  rw [hcand.key j (by omega)] at rd0
  rw [hcand.key (j + 1) (by omega)] at rd1
  rw [hcand.key (j + 2) (by omega)] at rd2
  rw [hcand.key (j + 3) (by omega)] at rd3
  generalize (genKeyWords x.v).getD j 0#64 = k0 at hkey4 rd0
  generalize (genKeyWords x.v).getD (j + 1) 0#64 = k1 at hkey4 rd1
  generalize (genKeyWords x.v).getD (j + 2) 0#64 = k2 at hkey4 rd2
  generalize (genKeyWords x.v).getD (j + 3) 0#64 = k3 at hkey4 rd3
  clear o0 o1 o2 o3
  xrun hk
  all_goals
    generalize (s.regs.rax.toBitVec ^^^ k0) * s.regs.r10.toBitVec = A at hkey4 ⊢
    generalize (s.regs.rdx.toBitVec ^^^ k1) * s.regs.r10.toBitVec = B at hkey4 ⊢
    generalize (s.regs.r8.toBitVec ^^^ k2) * s.regs.r10.toBitVec = D at hkey4 ⊢
    generalize (s.regs.r11.toBitVec ^^^ k3) * s.regs.r10.toBitVec = E at hkey4 ⊢
  ·
    have hge : s.regs.rdi.toBitVec.ult (s.regs.rcx.toBitVec + 4#64) = false := by with_reducible assumption
    have h8 : j + 4 + 4 ≤ (genKeyWords x.v).length := by
      rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, hcx] at hge
      omega
    xcut (.hash4 (j + 4))
    · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
        ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩,
        hcx, h8, hkey4, hr10⟩
    · rw [h14, h15] at hm
      simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    · show 2 ^ 101 + (x.v.words - (j + 4)) < 2 ^ 101 + (x.v.words - j)
      omega
  all_goals
    have hls : s.regs.rdi.toBitVec.ult (s.regs.rcx.toBitVec + 4#64) = true := by with_reducible assumption
    have h8 : (genKeyWords x.v).length < j + 4 + 4 := by
      rw [BitVec.ult_eq_decide, decide_eq_true_eq, hcx] at hls
      omega
    have hkey1 := KeyLoop.fold hkey4 h8 hr10
    generalize (((A ^^^ B) * s.regs.r10.toBitVec ^^^ D) * s.regs.r10.toBitVec ^^^ E) * s.regs.r10.toBitVec = F at hkey1 ⊢
  ·
    have hlt : (s.regs.rcx.toBitVec + 4#64).ult (s.regs.rdi.toBitVec + 4#64) = true := by with_reducible assumption
    have h5 : j + 4 < (genKeyWords x.v).length := by
      rw [BitVec.ult_eq_decide, decide_eq_true_eq, hcx, hdi] at hlt
      omega
    xcut (.hash (j + 4))
    · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
        ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hdi, hrsi, hr9⟩,
        hcx, h5, hkey1, hr10⟩
    · rw [h14, h15] at hm
      simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    · show 2 ^ 100 + (x.v.words - (j + 4)) < 2 ^ 101 + (x.v.words - j)
      omega
  ·
    have hlt : (s.regs.rcx.toBitVec + 4#64).ult (s.regs.rdi.toBitVec + 4#64) = false := by with_reducible assumption
    have hjL : (genKeyWords x.v).length ≤ j + 4 := by
      rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, hcx, hdi] at hlt
      omega
    rw [hkey1.done hjL]
    xcut .hashed
    · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
        ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hdi, hrsi, hr9⟩, rfl⟩
    · rw [h14, h15] at hm
      simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    · show 2 ^ 99 < 2 ^ 101 + (x.v.words - j)
      omega

set_option maxHeartbeats 4000000 in
theorem r_hashed {k : Nat} (hk : XInfixAt code k) (x : GenFix.Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (genVarRC.Outcome 0 x R ra t) .hashed := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩,
    ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩, hrax⟩ := hpre
  have hG : WrOK x.g.base (8 * x.g.n) := hga
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
  rw [← h14, ← h15]
  have hlenl : x.img.us.length = x.img.limit := hok.arena.len.trans hok.limit.symm
  have hlen32 : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hspan := var_span hvar
  have hw33 := var_words_lt hvar hfit
  have hu := var_units hvar
  have h9n := r9_toNat hr9 (by omega)
  have hT4 : WrOK (s.regs.r9.toBitVec + 4#64) 4 := by
    have ht := hok.top
    have e : s.regs.r9.toBitVec + 4#64 = s.regs.r15.toBitVec + BitVec.ofNat 64 (4 * x.img.top + 4) := by
      rw [hr9, ← ConLecheX86.Prove.Store.unit_adr (i := BitVec.ofNat 64 x.img.top) (g := x.img.top) (by rw [BitVec.toNat_ofNat]; omega) 4]
    rw [e]
    exact hP.2.at (j := x.img.top) (o := 4) (n := 4) (by have := hok.floor; omega) (by omega) hlen32
  xrun hk
  have h9 := idx_r9_4 hr9 (by omega)
  rw [h9, hrax, hash32_reg_var hvar]
  xcut (.probe 0)
  · exact ⟨⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
      ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩,
      rfl, rfl, by unfold GenImg.seqLen; omega, fun e he => absurd he (Nat.not_lt_zero _)⟩, hg.first_rax x.v⟩
  · rw [h14, h15] at hm
    simp only [CutMem, cimg, left_zero, StoreCells2, HotCellsApp2, HotCells, GenCells]
    xsep hm
  · show 2 ^ 40 * (x.g.seqLen - 0) + (2 ^ 39 + 2 ^ 38) < 2 ^ 99
    have hn := hg.n_le
    unfold GenImg.seqLen
    omega

end ConLecheX86.F2.Prove.Store.GenVar
