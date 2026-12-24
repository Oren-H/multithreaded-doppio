import ConLecheX86.F2.Prove.Store.GenVarCuts2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Hand.Prove.Store.HotSeq (placeOf left left_zero left_succ left_low4 left_above)

namespace ConLecheX86.F2.Prove.Store.GenVar
open_if_ns ConLecheX86.Prove.Store.GenVar ConLecheX86.Prove.Store ConLecheX86.Prove

set_option linter.unusedSectionVars false

variable [XHost]

/-- `cmpl $512, 4(%r9); ja`: the homes are used up. -/
theorem var_above_iff {n : Nat} (h16 : n % 8 = 0) (h0 : 0 < n) (h32 : n < 2 ^ 32) :
    (512#32).ult (left n) = decide (528 ≤ n) := by
  unfold BitVec.ult
  exact decide_eq_decide.2 (left_above h16 h0 h32)

/-- The next home's slot by bytes, from the fold's end: `imulq HC; shrq S_TGEN_SHIFT; andq $-8`. -/
theorem var_far_ok {x : GenFix.Args} (hg : GenOKx x.st x.g) (hv : genVar x.v = true) {d : Nat} (h16 : d % 8 = 0) (h0 : 0 < d)
    (h56 : d < 528) :
    (((genKeyWords x.v).foldl foldW (BitVec.ofNat 64 (placeOf d)) * 11400714819323198485#64) >>>
      ((BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8
        (BitVec.ofNat 64 (61 - x.g.lg)))))).toNat &&& 63) &&& 18446744073709551608#64).toNat = 8 * slotAt x d := by
  have hd : d - 1 + 1 = d := by omega
  have hw : (genKeyWords x.v).foldl foldW (BitVec.ofNat 64 (placeOf d)) =
      (wayWords x.v).foldl foldW (BitVec.ofNat 64 (placeOf (d - 1 + 1))) := by
    rw [hd]; unfold wayWords; rw [ite_eq_left hv]
  have h := hg.far_step hw (by rw [hd]; exact h16) (by rw [hd]; exact h56)
  rw [hd] at h
  rw [shamt8 hg.lg_pos hg.lg_le, BitVec.mul_comm]
  exact h

set_option maxHeartbeats 4000000 in
theorem r_probe {k : Nat} (hk : XInfixAt code k) (x : GenFix.Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) :
    (cuts x R ra t).Region (genVarRC.Outcome 0 x R ra t) (.probe d) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hsaved, hdf, hkept, ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩,
    ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩, hr8, hr10, hd, hprev⟩, hrax⟩ := hpre
  have hG : WrOK x.g.base (8 * x.g.n) := hga
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
  rw [← h14, ← h15, ← hr8, ← hsp]
  have hG' : WrOK s.regs.r8.toBitVec (8 * x.g.n) := by rw [hr8]; exact hG
  have hwl : slotAt x d < x.g.n := x.g.way_lt _ _
  have hslen : x.g.slots.length = x.g.n := hg.len
  have hn := hg.n_le
  have hi : s.regs.rax.toBitVec.toNat / 8 = slotAt x d := by omega
  xrun hk
  ·
    have hlo : BitVec.setWidth 32 (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64) =
        BitVec.setWidth 32 s.regs.r10.toBitVec := by with_reducible assumption
    rw [hr10] at hlo
    have hl := low_eqV hlo
    rw [hi] at hl
    xcut (.tag d)
    · refine ⟨⟨⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
        ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩,
        hr8, hr10, hd, hprev⟩, hrax⟩, ?_, hl⟩
      show x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 = x.g.slot (slotAt x d)
      rw [hi]; rfl
    · rw [hsp, h14, h15, hr8] at hm
      simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    · show 2 ^ 40 * (x.g.seqLen - d) + 2 ^ 39 < 2 ^ 40 * (x.g.seqLen - d) + (2 ^ 39 + 2 ^ 38)
      omega
  ·
    have hlne : (BitVec.setWidth 32 (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64) ==
        BitVec.setWidth 32 s.regs.r10.toBitVec) = false := by with_reducible assumption
    rw [hr10] at hlne
    have hl := low_neV hlne
    rw [hi] at hl
    xcut (.chk d)
    · refine ⟨⟨⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
        ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩,
        hr8, hr10, hd, hprev⟩, hrax⟩, ?_, hl⟩
      show x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 = x.g.slot (slotAt x d)
      rw [hi]; rfl
    · rw [hsp, h14, h15, hr8] at hm
      simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    · show 2 ^ 40 * (x.g.seqLen - d) + 2 ^ 36 < 2 ^ 40 * (x.g.seqLen - d) + (2 ^ 39 + 2 ^ 38)
      omega

set_option maxHeartbeats 4000000 in
theorem r_look {k : Nat} (hk : XInfixAt code k) (x : GenFix.Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) :
    (cuts x R ra t).Region (genVarRC.Outcome 0 x R ra t) (.look d) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hsaved, hdf, hkept, ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩,
    ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩, hr8, hr10, hd, hprev⟩, hrax⟩ := hpre
  have hG : WrOK x.g.base (8 * x.g.n) := hga
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
  rw [← h14, ← h15, ← hr8, ← hsp]
  have hG' : WrOK s.regs.r8.toBitVec (8 * x.g.n) := by rw [hr8]; exact hG
  have hwl : slotAt x d < x.g.n := x.g.way_lt _ _
  have hslen : x.g.slots.length = x.g.n := hg.len
  have hn := hg.n_le
  have hi : s.regs.rax.toBitVec.toNat / 8 = slotAt x d := by omega
  xrun hk
  ·
    have hlne : (BitVec.setWidth 32 (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64) ==
        BitVec.setWidth 32 s.regs.r10.toBitVec) = false := by with_reducible assumption
    rw [hr10] at hlne
    have hl := low_neV hlne
    rw [hi] at hl
    xcut (.chk d)
    · refine ⟨⟨⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
        ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩,
        hr8, hr10, hd, hprev⟩, hrax⟩, ?_, hl⟩
      show x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 = x.g.slot (slotAt x d)
      rw [hi]; rfl
    · rw [hsp, h14, h15, hr8] at hm
      simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    · show 2 ^ 40 * (x.g.seqLen - d) + 2 ^ 36 < 2 ^ 40 * (x.g.seqLen - d) + (2 ^ 39 + 2 ^ 38)
      omega
  ·
    have hlo : BitVec.setWidth 32 (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64) =
        BitVec.setWidth 32 s.regs.r10.toBitVec := by with_reducible assumption
    rw [hr10] at hlo
    have hl := low_eqV hlo
    rw [hi] at hl
    xcut (.tag d)
    · refine ⟨⟨⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
        ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩,
        hr8, hr10, hd, hprev⟩, hrax⟩, ?_, hl⟩
      show x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 = x.g.slot (slotAt x d)
      rw [hi]; rfl
    · rw [hsp, h14, h15, hr8] at hm
      simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    · show 2 ^ 40 * (x.g.seqLen - d) + 2 ^ 39 < 2 ^ 40 * (x.g.seqLen - d) + (2 ^ 39 + 2 ^ 38)
      omega

set_option maxHeartbeats 4000000 in
theorem r_chk {k : Nat} (hk : XInfixAt code k) (x : GenFix.Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) :
    (cuts x R ra t).Region (genVarRC.Outcome 0 x R ra t) (.chk d) := by
  xenter hk
  obtain ⟨⟨⟨⟨hsp, hsaved, hdf, hkept, ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩,
    ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩, hr8, hr10, hd, hprev⟩, hrax⟩, hr11, hl⟩ := hpre
  have hG : WrOK x.g.base (8 * x.g.n) := hga
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
  rw [← h14, ← h15, ← hr8, ← hsp]
  have hG' : WrOK s.regs.r8.toBitVec (8 * x.g.n) := by rw [hr8]; exact hG
  have hwl : slotAt x d < x.g.n := x.g.way_lt _ _
  have hslen : x.g.slots.length = x.g.n := hg.len
  have hn := hg.n_le
  xrun hk
  ·
    have hz : s.regs.r11.toBitVec = 0#64 := by with_reducible assumption
    xcut (.miss d)
    · refine ⟨⟨⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
        ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩,
        hr8, hr10, hd, hprev⟩, hrax⟩, ?_⟩
      rw [← hr11]; exact hz
    · rw [hsp, h14, h15, hr8] at hm
      simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    · show 2 ^ 40 * (x.g.seqLen - d) < 2 ^ 40 * (x.g.seqLen - d) + 2 ^ 36
      omega
  ·
    have hnz : (s.regs.r11.toBitVec == 0#64) = false := by with_reducible assumption
    have hs : x.g.slot (slotAt x d) ≠ 0#64 := by
      intro h0; rw [hr11, h0] at hnz; exact absurd hnz (by decide)
    have hnot : x.st.node? (x.g.hdl (slotAt x d)) ≠ some x.v :=
      GenOKx.next_var hg hok.wf2 hok.arena hp hcand hvar hwl hs (Or.inl hl)
    xcut (.next d)
    · exact ⟨⟨⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
        ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩,
        hr8, hr10, hd, hprev⟩, hrax⟩, hs, hnot⟩
    · rw [hsp, h14, h15, hr8] at hm
      simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    · show 2 ^ 40 * (x.g.seqLen - d) + 2 ^ 35 < 2 ^ 40 * (x.g.seqLen - d) + 2 ^ 36
      omega

set_option maxHeartbeats 4000000 in
theorem r_next {k : Nat} (hk : XInfixAt code k) (x : GenFix.Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) :
    (cuts x R ra t).Region (genVarRC.Outcome 0 x R ra t) (.next d) := by
  xenter hk
  obtain ⟨⟨⟨⟨hsp, hsaved, hdf, hkept, ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩,
    ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩, hr8, hr10, hd, hprev⟩, hrax⟩, hs, hnot⟩ := hpre
  have hG : WrOK x.g.base (8 * x.g.n) := hga
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [CutMem, cimg, StoreCells2, HotCellsApp2, HotCells, GenCells]
  rw [← h14, ← h15, ← hr8, ← hsp]
  have hG' : WrOK s.regs.r8.toBitVec (8 * x.g.n) := by rw [hr8]; exact hG
  have hwl : slotAt x d < x.g.n := x.g.way_lt _ _
  have hslen : x.g.slots.length = x.g.n := hg.len
  have hn := hg.n_le
  have hlenl : x.img.us.length = x.img.limit := hok.arena.len.trans hok.limit.symm
  have hlen32 : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hspan := var_span hvar
  have hkpos := var_klen_pos hvar
  have hw33 := var_words_lt hvar hfit
  have hu := var_units hvar
  have hci : x.img.top + 1 < x.img.us.length := by omega
  have h9n := r9_toNat hr9 (by omega)
  have hd1 : d + 1 < x.g.seqLen := walk_next_lt hg hprev hs
  have hd32 : d + 1 < 2 ^ 32 := Nat.lt_trans hd1 hg.seqLen_lt
  have hprev1 := walk_prev hprev hs hnot
  have h9 := idx_r9_4 hr9 (by omega)
  have o9 := off_r9_4 hr9 (by omega)
  have hcx : (s.regs.rsi.toBitVec + 1#64).toNat = genOff x.v + 1 + 0 := by
    have hof := var_off hvar
    rw [BitVec.toNat_add, hrsi]
    simp only [BitVec.toNat_ofNat]
    omega
  obtain ⟨us', hus⟩ : ∃ us', x.img.us.set (x.img.top + 1) (left d) = us' := ⟨_, rfl⟩
  have hU : Cnt x.img.us x.img.top (left d) us' := hus ▸ Cnt.of hci _
  have hul : us'.length = x.img.us.length := hU.len
  have hU1 : Cnt x.img.us x.img.top (left (d + 1)) (x.img.us.set (x.img.top + 1) (left (d + 1))) := Cnt.of hci _
  have hT4 : WrOK (s.regs.r9.toBitVec + 4#64) 4 := by
    have ht := hok.top
    have e : s.regs.r9.toBitVec + 4#64 = s.regs.r15.toBitVec + BitVec.ofNat 64 (4 * x.img.top + 4) := by
      rw [hr9, ← ConLecheX86.Prove.Store.unit_adr (i := BitVec.ofNat 64 x.img.top) (g := x.img.top) (by rw [BitVec.toNat_ofNat]; omega) 4]
    rw [e]
    exact hP.2.at (j := x.img.top) (o := 4) (n := 4) (by have := hok.floor; omega) (by omega) hlen32
  rw [hus]
  xrun hk
  ·
    have hab : (512#32).ult ((us'.set ((s.regs.r9.toBitVec + 4#64 - s.regs.r15.toBitVec).toNat / 4) (us'.getD ((s.regs.r9.toBitVec + 4#64 - s.regs.r15.toBitVec).toNat / 4) 0#32 - 1#32)).getD ((s.regs.r9.toBitVec + 4#64 - s.regs.r15.toBitVec).toNat / 4) 0#32) = false := by with_reducible assumption
    have hlo : BitVec.setWidth 8 ((us'.set ((s.regs.r9.toBitVec + 4#64 - s.regs.r15.toBitVec).toNat / 4) (us'.getD ((s.regs.r9.toBitVec + 4#64 - s.regs.r15.toBitVec).toNat / 4) 0#32 - 1#32)).getD ((s.regs.r9.toBitVec + 4#64 - s.regs.r15.toBitVec).toNat / 4) 0#32) &&& 7#8 = 0#8 := by with_reducible assumption
    simp only [h9, hU.cnt, left_succ, hU.put, hU1.cnt] at hab hlo ⊢
    have h16 : (d + 1) % 8 = 0 := (left_low4 _).1 hlo
    rw [var_above_iff h16 (by omega) hd32] at hab
    have h56 : d + 1 < 528 := by have := of_decide_eq_false hab; omega
    rw [left_seed (n := d + 1) (by omega) h16]
    xcut (.two (d + 1) 0)
    · exact ⟨⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
        ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩,
        hr8, hr10, hd1, hprev1⟩,
        h16, by omega, h56, hcx, hkpos, rfl⟩
    · rw [hsp, h14, h15, hr8] at hm
      simp only [CutMem, cimg, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    · show 2 ^ 40 * (x.g.seqLen - (d + 1)) + (2 ^ 39 + 2 ^ 38 + 2 ^ 37) + (x.v.words - 0) <
        2 ^ 40 * (x.g.seqLen - d) + 2 ^ 35
      omega
  ·
    have hab : (512#32).ult ((us'.set ((s.regs.r9.toBitVec + 4#64 - s.regs.r15.toBitVec).toNat / 4) (us'.getD ((s.regs.r9.toBitVec + 4#64 - s.regs.r15.toBitVec).toNat / 4) 0#32 - 1#32)).getD ((s.regs.r9.toBitVec + 4#64 - s.regs.r15.toBitVec).toNat / 4) 0#32) = true := by with_reducible assumption
    have hlo : BitVec.setWidth 8 ((us'.set ((s.regs.r9.toBitVec + 4#64 - s.regs.r15.toBitVec).toNat / 4) (us'.getD ((s.regs.r9.toBitVec + 4#64 - s.regs.r15.toBitVec).toNat / 4) 0#32 - 1#32)).getD ((s.regs.r9.toBitVec + 4#64 - s.regs.r15.toBitVec).toNat / 4) 0#32) &&& 7#8 = 0#8 := by with_reducible assumption
    simp only [h9, hU.cnt, left_succ, hU.put, hU1.cnt] at hab hlo ⊢
    have h16 : (d + 1) % 8 = 0 := (left_low4 _).1 hlo
    rw [var_above_iff h16 (by omega) hd32] at hab
    have h56 : 528 ≤ d + 1 := of_decide_eq_true hab
    have hw1 := hg.on_step hrax (Or.inr h56)
    xcut (.look (d + 1))
    · exact ⟨⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
        ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩,
        hr8, hr10, hd1, hprev1⟩, hw1⟩
    · rw [hsp, h14, h15, hr8] at hm
      simp only [CutMem, cimg, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    · show 2 ^ 40 * (x.g.seqLen - (d + 1)) + (2 ^ 39 + 2 ^ 38) < 2 ^ 40 * (x.g.seqLen - d) + 2 ^ 35
      omega
  ·
    have hlo : (BitVec.setWidth 8 ((us'.set ((s.regs.r9.toBitVec + 4#64 - s.regs.r15.toBitVec).toNat / 4) (us'.getD ((s.regs.r9.toBitVec + 4#64 - s.regs.r15.toBitVec).toNat / 4) 0#32 - 1#32)).getD ((s.regs.r9.toBitVec + 4#64 - s.regs.r15.toBitVec).toNat / 4) 0#32) &&& 7#8 == 0#8) = false := by with_reducible assumption
    simp only [h9, hU.cnt, left_succ, hU.put, hU1.cnt] at hlo ⊢
    have h16 : (d + 1) % 8 ≠ 0 := fun h => by
      rw [(left_low4 _).2 h] at hlo
      exact absurd hlo (by decide)
    have hw1 := hg.on_step hrax (Or.inl h16)
    xcut (.look (d + 1))
    · exact ⟨⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
        ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩,
        hr8, hr10, hd1, hprev1⟩, hw1⟩
    · rw [hsp, h14, h15, hr8] at hm
      simp only [CutMem, cimg, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    · show 2 ^ 40 * (x.g.seqLen - (d + 1)) + (2 ^ 39 + 2 ^ 38) < 2 ^ 40 * (x.g.seqLen - d) + 2 ^ 35
      omega

set_option maxHeartbeats 4000000 in
theorem r_two {k : Nat} (hk : XInfixAt code k) (x : GenFix.Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d j : Nat) :
    (cuts x R ra t).Region (genVarRC.Outcome 0 x R ra t) (.two d j) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hsaved, hdf, hkept, ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩,
    ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩, hr8, hr10, hd, hprev⟩, h16, h0, h56, hrcx, hj, hrax⟩ := hpre
  have hG : WrOK x.g.base (8 * x.g.n) := hga
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [CutMem, cimg, StoreCells2, HotCellsApp2, HotCells, GenCells]
  rw [← h14, ← h15, ← hr8, ← hsp]
  have hG' : WrOK s.regs.r8.toBitVec (8 * x.g.n) := by rw [hr8]; exact hG
  have hwl : slotAt x d < x.g.n := x.g.way_lt _ _
  have hslen : x.g.slots.length = x.g.n := hg.len
  have hn := hg.n_le
  have hlenl : x.img.us.length = x.img.limit := hok.arena.len.trans hok.limit.symm
  have hlen32 : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hspan := var_span hvar
  have hkpos := var_klen_pos hvar
  have hw33 := var_words_lt hvar hfit
  have hu := var_units hvar
  have hci : x.img.top + 1 < x.img.us.length := by omega
  have h9n := r9_toNat hr9 (by omega)
  have oj := off_r9 hr9 hrcx (by omega)
  have ej := idx_r9 hr9 hrcx (by omega)
  have hcx : (s.regs.rcx.toBitVec + 1#64).toNat = genOff x.v + 1 + (j + 1) := by
    rw [BitVec.toNat_add, hrcx]
    simp only [BitVec.toNat_ofNat]
    omega
  obtain ⟨us', hus⟩ : ∃ us', x.img.us.set (x.img.top + 1) (left d) = us' := ⟨_, rfl⟩
  have hU : Cnt x.img.us x.img.top (left d) us' := hus ▸ Cnt.of hci _
  have hul : us'.length = x.img.us.length := hU.len
  have hword : u64At us' (x.img.top + 2 * (genOff x.v + 1 + j)) = (genKeyWords x.v).getD j 0#64 := by
    rw [hU.u64 (by omega) (by omega)]; exact hcand.key j hj
  obtain ⟨q, hq⟩ : ∃ q, (u64At us' ((s.regs.r9.toBitVec + s.regs.rcx.toBitVec * 8#64 - s.regs.r15.toBitVec).toNat / 4) +
      s.regs.rax.toBitVec) * 18446744072069020081#64 = q := ⟨_, rfl⟩
  have hf : q ^^^ q >>> 32 = ((genKeyWords x.v).take (j + 1)).foldl foldW (BitVec.ofNat 64 (placeOf d)) := by
    rw [← hq, ej, hword, var_fold_reg, hrax, ← fold_take_succ hj]
  rw [hus]
  xrun hk
  all_goals rw [hq, hf]
  ·
    have hlt : (s.regs.rcx.toBitVec + 1#64).ult s.regs.rdi.toBitVec = true := by with_reducible assumption
    have hj1 : j + 1 < (genKeyWords x.v).length := by
      rw [BitVec.ult_eq_decide, decide_eq_true_eq, hcx, hrdi] at hlt
      omega
    xcut (.two d (j + 1))
    · exact ⟨⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
        ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩,
        hr8, hr10, hd, hprev⟩,
        h16, h0, h56, hcx, hj1, rfl⟩
    · rw [← hus, hsp, h14, h15, hr8] at hm
      simp only [CutMem, cimg, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    · show 2 ^ 40 * (x.g.seqLen - d) + (2 ^ 39 + 2 ^ 38 + 2 ^ 37) + (x.v.words - (j + 1)) <
        2 ^ 40 * (x.g.seqLen - d) + (2 ^ 39 + 2 ^ 38 + 2 ^ 37) + (x.v.words - j)
      omega
  ·
    have hlt : (s.regs.rcx.toBitVec + 1#64).ult s.regs.rdi.toBitVec = false := by with_reducible assumption
    have hjL : j + 1 = (genKeyWords x.v).length := by
      rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, hcx, hrdi] at hlt
      omega
    obtain ⟨w, hwe, hw1⟩ : ∃ w : BitVec 64, ((genKeyWords x.v).foldl foldW (BitVec.ofNat 64 (placeOf d)) *
        11400714819323198485#64) >>> ((BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8
          (BitVec.ofNat 64 (61 - x.g.lg)))))).toNat &&& 63) &&& 18446744073709551608#64 = w ∧ w.toNat = 8 * slotAt x d :=
      ⟨_, rfl, var_far_ok hg hvar h16 h0 h56⟩
    rw [hjL, List.take_length, hwe]
    xcut (.look d)
    · exact ⟨⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
        ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩,
        hr8, hr10, hd, hprev⟩, hw1⟩
    · rw [← hus, hsp, h14, h15, hr8] at hm
      simp only [CutMem, cimg, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    · show 2 ^ 40 * (x.g.seqLen - d) + (2 ^ 39 + 2 ^ 38) <
        2 ^ 40 * (x.g.seqLen - d) + (2 ^ 39 + 2 ^ 38 + 2 ^ 37) + (x.v.words - j)
      omega

end ConLecheX86.F2.Prove.Store.GenVar
