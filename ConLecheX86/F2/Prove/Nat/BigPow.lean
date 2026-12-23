import ConLecheX86.F2.Prove.Nat.BigCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Nat.Big

open ConLecheX86 ConLecheX86.Prove.Nat ConLecheX86.F2.Prove.Nat.Node
open ConLecheX86.Prove.Nat.Node (maxNat opIdx opValue LimbCells BoolCells)
open ConLecheX86.Pilot (AddResult natAddC)
open ConLecheX86.Prove.Nat.Big (Fr FrameOK arena_split peel ite_cases refused_of_size ordCode_lt3
  ordCode_one ordCode_le1 grant_e frame_of_entry opIdx_lt opIdx_inj ult2_false ult2_true beq0_false eq0_toNat shr_big
  ult_false_le size_words shl_ok setw_ne6 ex3_intro lsp_split addr8 pow_ok shr_lt wpS_pure0 size_le noRO_out)
open ConLecheX86.Prove.Exit

set_option linter.unusedSectionVars false

variable [XHost]

section PowRead

attribute [local irreducible] ConLecheX86.Prove.Store.u64At

set_option maxHeartbeats 1600000 in
theorem r_pow {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 48 < 2 ^ 64)
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts dg x R ra t).Region (binopC.Outcome (dg + 48) x R ra t) (.op .pow) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hop, hbx, hargs, hacc, hW, hregs⟩ := hpre
  obtain ⟨⟨hok, hgen, hpay⟩, hlr, hbools, hn1, hn2, hl53⟩ := id hargs
  obtain ⟨hsa, hga, hwL⟩ := id hacc
  obtain ⟨hW, hG⟩ := id hW
  obtain ⟨⟨i1, hp1, hik1, hv1, hc1⟩, ⟨i2, hp2, hik2, hv2, hc2⟩, h12, h13, hbp, hr8, hr9⟩ := id hregs
  have hws := us_le hok
  have hB := hsa.2.1
  have hS : X86WP.WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.1
  have hoffs : (s.regs.rdx.toBitVec - s.regs.r15.toBitVec).toNat = 4 * i2 := by
    rw [hp2, h15, X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; omega
  have hoffs1 : (s.regs.rdi.toBitVec - s.regs.r15.toBitVec).toNat = 4 * i1 := by
    rw [hp1, h15, X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; omega
  have hk1 := slice_len hik1
  have hoffs1x := hoffs1
  rw [BitVec.toNat_sub] at hoffs1x
  have hsz1 := size_words (l := View.limbsAt x.img.us i1 s.regs.rsi.toBitVec.toNat)
  rw [hv1, hk1] at hsz1
  have hrd1 : X86WP.RdOK s.regs.rdi.toBitVec (8 * s.regs.rsi.toBitVec.toNat) := by
    have h := slice_rd hB hik1 hws
    rw [← hp1, hk1] at h
    exact h
  xrun hk
  ·
    have h1 : s.regs.rcx.toBitVec.toNat = 1 := by
      have := beq0_false (by assumption : (s.regs.rcx.toBitVec == 0#64) = false)
      have := ult2_true (by assumption : s.regs.rcx.toBitVec.ult 2#64 = true)
      omega
    have hi2 : i2 < x.img.us.length := by omega
    have hw8 : (s.regs.rdx.toBitVec - s.regs.r15.toBitVec).toNat / 4 = i2 := by omega
    have hn2' : x.n2 = (u64At x.img.us i2).toNat := by
      rw [← hv2, h1, View.limbsAt_one]; simp
    have hrd8 : X86WP.RdOK s.regs.rdx.toBitVec 8 := by
      have h := slice_rd hB hik2 hws
      rw [← hp2, slice_len hik2, h1] at h
      exact h
    simp only [CutMem, NodeCells, StoreCells2]
    xrun hk
    all_goals try simp only [hw8]
    ·
      have he1 : s.regs.rsi.toBitVec.toNat = 1 := by
        rw [(by assumption : s.regs.rsi.toBitVec = 1#64)]; rfl
      have hk1p : 1 ≤ s.regs.rsi.toBitVec.toNat := by omega
      have hw81 : (s.regs.rdi.toBitVec - s.regs.r15.toBitVec).toNat / 4 = i1 := by omega
      have hwm : (u64At x.img.us i2).toNat ≤ 4294967295 := by
        have := ult_false_le (by assumption : (4294967295#64).ult
          (u64At x.img.us ((s.regs.rdx.toBitVec - s.regs.r15.toBitVec).toNat / 4)) = false)
        rw [hw8] at this; simpa using this
      xrun hk
      all_goals try simp only [hw81]
      ·
        have ha1 : u64At x.img.us i1 = 1#64 := by
          have := (by assumption : u64At x.img.us ((s.regs.rdi.toBitVec - s.regs.r15.toBitVec).toNat / 4) = 1#64)
          rwa [hw81] at this
        have hn1' : x.n1 = 1 := by
          rw [← hv1, he1, View.limbsAt_one, ha1]; simp
        xcut (.lit true)
        · exact ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hargs, hacc, ⟨hW, hG⟩, ref_pow_a1 hop hn1' (by omega)⟩
        · simp only [CutMem, NodeCells, StoreCells2, LimbCells, BoolCells, frameTop] at hm ⊢
          xsep hm
      ·
        have hn2'' : x.n2 = 0 := by
          have := eq0_toNat (by assumption : u64At x.img.us i2 = 0#64); omega
        xcut (.lit true)
        · exact ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hargs, hacc, ⟨hW, hG⟩, ref_pow_y0 hop hn2''⟩
        · simp only [CutMem, NodeCells, StoreCells2, LimbCells, BoolCells, frameTop] at hm ⊢
          xsep hm
      ·
        have hw0 : (u64At x.img.us i2).toNat ≠ 0 :=
          beq0_false (by assumption : (u64At x.img.us i2 == 0#64) = false)
        have hq := ult_false_le (by assumption :
          (134217728#64 / u64At x.img.us i2).ult (s.regs.rsi.toBitVec * 8#64) = false)
        rw [BitVec.toNat_udiv, BitVec.toNat_mul, show (134217728#64).toNat = 134217728 from rfl,
          show (8#64).toNat = 8 from rfl] at hq
        have h8 : 8 * s.regs.rsi.toBitVec.toNat ≤ 134217728 / x.n2 := by rw [hn2']; omega
        have hkn : s.regs.rsi.toBitVec.toNat * x.n2 ≤ 2 ^ 24 := by
          have := (Nat.le_div_iff_mul_le (by omega)).1 h8
          rw [Nat.mul_assoc] at this; omega
        have href : ConLeche.Cached.natOpRefusal maxNat .pow x.n1 x.n2 = none :=
          pow_ok (by omega) (by have := hsz1 hk1p; omega)
        xcut (.bits 0)
        · refine ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hop, hargs, hacc, ⟨hW, hG⟩, ⟨i1, hp1, hik1, hv1, hc1⟩, hr8, hr9,
            ?_, by omega, hk1p, hkn, href, ?_, by omega, _, (BitVec.ushiftRight_zero _).symm, fun _ => ?_⟩
          · show (u64At x.img.us i2).toNat = x.n2
            exact hn2'.symm
          rotate_left
          · rw [he1, View.limbsAt_one] at hv1 hc1
            have hoffT : (s.regs.rdi.toBitVec + s.regs.rsi.toBitVec * 8#64 - 8#64 - s.regs.r15.toBitVec).toNat / 4 =
                i1 := by
              rw [(by assumption : s.regs.rsi.toBitVec = 1#64),
                show s.regs.rdi.toBitVec + 1#64 * 8#64 - 8#64 = s.regs.rdi.toBitVec by bv_omega]
              omega
            rw [← hoffT] at hv1 hc1
            exact ⟨by simpa using hv1, canonical_one hc1⟩
          · simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_sub, BitVec.toNat_ofNat]
            omega
        · simp only [CutMem, NodeCells, StoreCells2, LimbCells, BoolCells, frameTop] at hm ⊢
          xsep hm
        · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right (BitVec.isLt _) 2) (by decide)
      · rfl
      · have hw0 : (u64At x.img.us i2).toNat ≠ 0 :=
          beq0_false (by assumption : (u64At x.img.us i2 == 0#64) = false)
        intro h0; apply hw0; rw [show u64At x.img.us i2 = 0#64 from h0]; rfl
      ·
        xend
        exact b_exit ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 hdf hkept hm
          (by repeat (first | exact Make.any_base | refine Make.any_step ?_))
    ·
      xend
      exact b_exit ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 hdf hkept hm
        (by repeat (first | exact Make.any_base | refine Make.any_step ?_))
    ·
      have hn2'' : x.n2 = 0 := by
        have := eq0_toNat (by assumption :
          u64At x.img.us ((s.regs.rdx.toBitVec - s.regs.r15.toBitVec).toNat / 4) = 0#64)
        rw [hw8] at this; omega
      xcut (.lit true)
      · exact ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hargs, hacc, ⟨hW, hG⟩, ref_pow_y0 hop hn2''⟩
      · simp only [CutMem, NodeCells, StoreCells2, LimbCells, BoolCells, frameTop] at hm ⊢
        xsep hm
    ·
      have hn1' : x.n1 = 0 := by
        rw [← hv1, eq0_toNat (by assumption : s.regs.rsi.toBitVec = 0#64), View.limbsAt_zero]; simp
      have hw0 : (u64At x.img.us i2).toNat ≠ 0 := by
        have := beq0_false (by assumption :
          (u64At x.img.us ((s.regs.rdx.toBitVec - s.regs.r15.toBitVec).toNat / 4) == 0#64) = false)
        rwa [hw8] at this
      have hwm : (u64At x.img.us i2).toNat ≤ 4294967295 := by
        have := ult_false_le (by assumption : (4294967295#64).ult
          (u64At x.img.us ((s.regs.rdx.toBitVec - s.regs.r15.toBitVec).toNat / 4)) = false)
        rw [hw8] at this; simpa using this
      xcut (.lit false)
      · exact ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hargs, hacc, ⟨hW, hG⟩, ref_pow_a0 hop hn1' (by omega) (by omega)⟩
      · simp only [CutMem, NodeCells, StoreCells2, LimbCells, BoolCells, frameTop] at hm ⊢
        xsep hm
    ·
      have hn2'' : x.n2 = 0 := by
        have := eq0_toNat (by assumption :
          u64At x.img.us ((s.regs.rdx.toBitVec - s.regs.r15.toBitVec).toNat / 4) = 0#64)
        rw [hw8] at this; omega
      xcut (.lit true)
      · exact ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hargs, hacc, ⟨hW, hG⟩, ref_pow_y0 hop hn2''⟩
      · simp only [CutMem, NodeCells, StoreCells2, LimbCells, BoolCells, frameTop] at hm ⊢
        xsep hm
    ·
      have hk1p : 1 ≤ s.regs.rsi.toBitVec.toNat := by
        have := beq0_false (by assumption : (s.regs.rsi.toBitVec == 0#64) = false); omega
      have hw0 : (u64At x.img.us i2).toNat ≠ 0 := by
        have := beq0_false (by assumption :
          (u64At x.img.us ((s.regs.rdx.toBitVec - s.regs.r15.toBitVec).toNat / 4) == 0#64) = false)
        rwa [hw8] at this
      have hwm : (u64At x.img.us i2).toNat ≤ 4294967295 := by
        have := ult_false_le (by assumption : (4294967295#64).ult
          (u64At x.img.us ((s.regs.rdx.toBitVec - s.regs.r15.toBitVec).toNat / 4)) = false)
        rw [hw8] at this; simpa using this
      have hq := ult_false_le (by assumption :
        (134217728#64 / u64At x.img.us ((s.regs.rdx.toBitVec - s.regs.r15.toBitVec).toNat / 4)).ult
          (s.regs.rsi.toBitVec * 8#64) = false)
      rw [hw8] at hq
      rw [BitVec.toNat_udiv, BitVec.toNat_mul, show (134217728#64).toNat = 134217728 from rfl,
        show (8#64).toNat = 8 from rfl] at hq
      have h8 : 8 * s.regs.rsi.toBitVec.toNat ≤ 134217728 / x.n2 := by rw [hn2']; omega
      have hkn : s.regs.rsi.toBitVec.toNat * x.n2 ≤ 2 ^ 24 := by
        have := (Nat.le_div_iff_mul_le (by omega)).1 h8
        rw [Nat.mul_assoc] at this; omega
      have href : ConLeche.Cached.natOpRefusal maxNat .pow x.n1 x.n2 = none :=
        pow_ok (by omega) (by have := hsz1 hk1p; omega)
      have hne1 : s.regs.rsi.toBitVec.toNat ≠ 1 := by
        intro h1
        have h2 := (by assumption : (s.regs.rsi.toBitVec == 1#64) = false)
        rw [show s.regs.rsi.toBitVec = 1#64 from BitVec.eq_of_toNat_eq h1] at h2
        cases h2
      xrun hk
      xcut (.bits 0)
      · refine ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hop, hargs, hacc, ⟨hW, hG⟩, ⟨i1, hp1, hik1, hv1, hc1⟩, hr8, hr9,
          ?_, by omega, hk1p, hkn, href, ?_, by omega, _, (BitVec.ushiftRight_zero _).symm, fun h => ?_⟩
        · show (u64At x.img.us i2).toNat = x.n2
          exact hn2'.symm
        · simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_sub, BitVec.toNat_ofNat]
          omega
        · exact absurd h hne1
      · simp only [CutMem, NodeCells, StoreCells2, LimbCells, BoolCells, frameTop] at hm ⊢
        xsep hm
      · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right (BitVec.isLt _) 2) (by decide)
    · rfl
    · have hw0 : (u64At x.img.us i2).toNat ≠ 0 := by
        have := beq0_false (by assumption :
          (u64At x.img.us ((s.regs.rdx.toBitVec - s.regs.r15.toBitVec).toNat / 4) == 0#64) = false)
        rwa [hw8] at this
      intro h0; apply hw0; rw [show u64At x.img.us i2 = 0#64 from h0]; rfl
    ·
      xend
      exact b_exit ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 hdf hkept hm
        (by repeat (first | exact Make.any_base | refine Make.any_step ?_))
  ·
    xend
    exact b_exit ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 hdf hkept hm
      (by repeat (first | exact Make.any_base | refine Make.any_step ?_))
  ·
    have h0 := eq0_toNat (by assumption : s.regs.rcx.toBitVec = 0#64)
    have hn2' : x.n2 = 0 := by rw [← hv2, h0, View.limbsAt_zero]; simp
    have he1 : s.regs.rsi.toBitVec.toNat = 1 := by
      rw [(by assumption : s.regs.rsi.toBitVec = 1#64)]; rfl
    have hrd8 : X86WP.RdOK s.regs.rdi.toBitVec 8 := by
      have h := hrd1; rw [he1] at h; exact h
    simp only [CutMem, NodeCells, StoreCells2]
    xrun hk
    · xcut (.lit true)
      · exact ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hargs, hacc, ⟨hW, hG⟩, ref_pow_y0 hop hn2'⟩
      · simp only [CutMem, NodeCells, StoreCells2, LimbCells, BoolCells, frameTop] at hm ⊢
        xsep hm
    · xcut (.lit true)
      · exact ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hargs, hacc, ⟨hW, hG⟩, ref_pow_y0 hop hn2'⟩
      · simp only [CutMem, NodeCells, StoreCells2, LimbCells, BoolCells, frameTop] at hm ⊢
        xsep hm
  ·
    have h0 := eq0_toNat (by assumption : s.regs.rcx.toBitVec = 0#64)
    have hn2' : x.n2 = 0 := by rw [← hv2, h0, View.limbsAt_zero]; simp
    xcut (.lit true)
    · exact ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hargs, hacc, ⟨hW, hG⟩, ref_pow_y0 hop hn2'⟩
    · simp only [CutMem, NodeCells, StoreCells2, LimbCells, BoolCells, frameTop] at hm ⊢
      xsep hm
  ·
    have h0 := eq0_toNat (by assumption : s.regs.rcx.toBitVec = 0#64)
    have hn2' : x.n2 = 0 := by rw [← hv2, h0, View.limbsAt_zero]; simp
    xcut (.lit true)
    · exact ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hargs, hacc, ⟨hW, hG⟩, ref_pow_y0 hop hn2'⟩
    · simp only [CutMem, NodeCells, StoreCells2, LimbCells, BoolCells, frameTop] at hm ⊢
      xsep hm

end PowRead

end ConLecheX86.F2.Prove.Nat.Big
