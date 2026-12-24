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
open ConLecheX86.Prove.Nat.Big (Fr FrameOK arena_split peel ite_cases refused_of_size ordCode_lt3 ordCode_one ordCode_le1 frame_of_entry opIdx_lt opIdx_inj ult2_false ult2_true beq0_false eq0_toNat shr_big ult_false_le size_words shl_ok setw_ne6 ex3_intro lsp_split addr8 pow_ok shr_lt wpS_pure0 size_le noRO_out)
open ConLecheX86.Prove.Exit

set_option linter.unusedSectionVars false

variable [XHost]

theorem r_mul {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 48 < 2 ^ 64)
    (hmul : natMulC.Meets dg (Kraken.Labels.label! "nat_mul")) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (pl : Bool) :
    (cuts dg x R ra t).Region (binopC.Outcome (dg + 48) x R ra t) (.op .mul pl) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hop, hbx, hargs, hacc, hW, hregs⟩ := hpre
  obtain ⟨⟨hok, hgen, hpay⟩, hlr, hbools, hn1, hn2, hl53⟩ := id hargs
  obtain ⟨hsa, hga, hwL⟩ := id hacc
  obtain ⟨hW, hG⟩ := id hW
  obtain ⟨⟨hvw1, hvw2, hroom, hr8, hr9⟩, h12⟩ := hregs
  obtain ⟨i1, hp1, hik1, hv1, hc1⟩ := view_low hroom hvw1
  obtain ⟨i2, hp2, hik2, hv2, hc2⟩ := view_low hroom hvw2
  have hwO := out_wr hroom hsa.wr hok.floor hwL (us_le hok)
  have hws := Nat.le_trans (lowUs_le x pl) (us_le hok)
  have hB := low_wr pl hsa.2.1
  have hO := outWs_length x pl
  have hO53 : (outWs x pl).length < 2 ^ 53 := by rw [hO]; exact hl53
  rw [← hO] at hr9
  rw [node_out s.regs.r15.toBitVec s.regs.r14.toBitVec hroom, h15]
  have hS : X86WP.WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.1
  xrun hk
  · xcallH (mulA_meets hmul) with (⟨t.regs.r15.toBitVec, (lowUs x pl), i1, s.regs.rsi.toBitVec.toNat, i2,
      s.regs.rcx.toBitVec.toNat, (outPtr t.regs.r15.toBitVec x pl, outWs x pl), ⟨by omega, by omega⟩⟩ : A2 OutZ)
    case hd => omega
    case hmem =>
      simp only [mulAC, arenaC, lendC, outQ, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
        OpCells]
      xnormt
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      simp only [mulAC, arenaC, lendC, pullC, mulMk, natMulC, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      refine ⟨hp1, ofNat_slice_len hik1, hp2, ofNat_slice_len hik2, hr8, hr9, ?_, ?_, hO53⟩
      · rw [slice_len hik1]; omega
      · rw [slice_len hik2]; omega
    case hend => intro _ _ _ h; exact h.elim
    case hacc =>
      simp only [mulAC, arenaC, lendC, pullC, mulMk, natMulC, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      exact ⟨slice_rd hB hik1 hws, slice_rd hB hik2 hws, hwO⟩
    case hstk => exact ⟨X86WP.RdOK.of_wr hG, hG⟩
    case hret =>
      intro s1 _
      simp only [mulAC, arenaC, lendC, outQ, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine wpS_open fun o' ho => ?_
      xrun hk
      · have hne : (s1.regs.rax.toBitVec == 18446744073709551615#64) = false := by assumption
        have hle : (16777216#64).ult s1.regs.rax.toBitVec = false := by assumption
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_lt] at hle
        obtain ⟨hlo, hres⟩ := ho
        simp only [mulMk, afterCall, A2.a, A2.b] at hlo hres
        rcases ite_cases hres with ⟨-, hres⟩ | ⟨hcnd, hres⟩
        · exact absurd hne (by rw [hres.1]; decide)
        obtain ⟨hr, hv, -, hcan⟩ := hres
        rw [hv1, hv2] at hv
        have hcan' := hcan hc1 hc2
        have hsz := size_le hv (by simp only [List.length_take]; omega)
        xcut (.makeL pl (x.n1 * x.n2) o')
        · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept⟩, hargs, hacc, ⟨hW, hG⟩, ⟨?_, ?_, ?_⟩, ?_, hroom, h12, hlo.trans hO, ?_, ?_, ?_⟩
          · rw [hop]; rfl
          · rw [hop]; rfl
          · exact refused_of_size hsz
          · rw [hop]; rfl
          · omega
          · simpa using hv
          · simpa using hcan'
        · simp only [CutMem, OpCells, frameTop] at hm ⊢
          rw [← h15] at hm
          xsep hm
      · xend
        exact b_exit ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 rfl hkept hm
          (by repeat (first | exact Make.any_base | refine Make.any_step ?_))
      · xend
        exact b_exit ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 rfl hkept hm
          (by repeat (first | exact Make.any_base | refine Make.any_step ?_))
  · xend
    exact b_exit ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 hdf hkept hm
      (by repeat (first | exact Make.any_base | refine Make.any_step ?_))
  · xend
    exact b_exit ConLecheX86.Prove.Exit.GiveUp.decline h14 h15 hdf hkept hm
      (by repeat (first | exact Make.any_base | refine Make.any_step ?_))
  · xcallH (mulA_meets hmul) with (⟨t.regs.r15.toBitVec, (lowUs x pl), i1, s.regs.rsi.toBitVec.toNat, i2,
      s.regs.rcx.toBitVec.toNat, (outPtr t.regs.r15.toBitVec x pl, outWs x pl), ⟨by omega, by omega⟩⟩ : A2 OutZ)
    case hd => omega
    case hmem =>
      simp only [mulAC, arenaC, lendC, outQ, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
        OpCells]
      xnormt
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      simp only [mulAC, arenaC, lendC, pullC, mulMk, natMulC, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      refine ⟨hp1, ofNat_slice_len hik1, hp2, ofNat_slice_len hik2, hr8, hr9, ?_, ?_, hO53⟩
      · rw [slice_len hik1]; omega
      · rw [slice_len hik2]; omega
    case hend => intro _ _ _ h; exact h.elim
    case hacc =>
      simp only [mulAC, arenaC, lendC, pullC, mulMk, natMulC, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      exact ⟨slice_rd hB hik1 hws, slice_rd hB hik2 hws, hwO⟩
    case hstk => exact ⟨X86WP.RdOK.of_wr hG, hG⟩
    case hret =>
      intro s1 _
      simp only [mulAC, arenaC, lendC, outQ, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine wpS_open fun o' ho => ?_
      xrun hk
      · have hne : (s1.regs.rax.toBitVec == 18446744073709551615#64) = false := by assumption
        have hle : (16777216#64).ult s1.regs.rax.toBitVec = false := by assumption
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_lt] at hle
        obtain ⟨hlo, hres⟩ := ho
        simp only [mulMk, afterCall, A2.a, A2.b] at hlo hres
        rcases ite_cases hres with ⟨-, hres⟩ | ⟨hcnd, hres⟩
        · exact absurd hne (by rw [hres.1]; decide)
        obtain ⟨hr, hv, -, hcan⟩ := hres
        rw [hv1, hv2] at hv
        have hcan' := hcan hc1 hc2
        have hsz := size_le hv (by simp only [List.length_take]; omega)
        xcut (.makeL pl (x.n1 * x.n2) o')
        · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept⟩, hargs, hacc, ⟨hW, hG⟩, ⟨?_, ?_, ?_⟩, ?_, hroom, h12, hlo.trans hO, ?_, ?_, ?_⟩
          · rw [hop]; rfl
          · rw [hop]; rfl
          · exact refused_of_size hsz
          · rw [hop]; rfl
          · omega
          · simpa using hv
          · simpa using hcan'
        · simp only [CutMem, OpCells, frameTop] at hm ⊢
          rw [← h15] at hm
          xsep hm
      · xend
        exact b_exit ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 rfl hkept hm
          (by repeat (first | exact Make.any_base | refine Make.any_step ?_))
      · xend
        exact b_exit ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 rfl hkept hm
          (by repeat (first | exact Make.any_base | refine Make.any_step ?_))

theorem r_gcd {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 48 < 2 ^ 64)
    (hgcd : GcdLimbs.gcdC.Meets dg (Kraken.Labels.label! "nat_gcd_limbs")) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (pl : Bool) :
    (cuts dg x R ra t).Region (binopC.Outcome (dg + 48) x R ra t) (.op .gcd pl) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hop, hbx, hargs, hacc, hW, hregs⟩ := hpre
  obtain ⟨⟨hok, hgen, hpay⟩, hlr, hbools, hn1, hn2, hl53⟩ := id hargs
  obtain ⟨hsa, hga, hwL⟩ := id hacc
  obtain ⟨hW, hG⟩ := id hW
  obtain ⟨⟨⟨i1, hp1, ⟨hik1, -⟩, hv1, hc1⟩, ⟨i2, hp2, ⟨hik2, -⟩, hv2, hc2⟩, hroom, hr8, hr9⟩, h12⟩ := hregs
  have hws := us_le hok
  have hB := hsa.2.1
  have hS : X86WP.WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.1
  simp only [NodeCells, LimbCells]
  xrun hk
  · xcallH (gcdA_meets hgcd) with (⟨t.regs.r15.toBitVec, x.img.us, i1, s.regs.rsi.toBitVec.toNat, i2,
      s.regs.rcx.toBitVec.toNat, (x.L, x.lsp), ⟨by omega, by omega⟩⟩ : A2 OutZ)
    case hd => omega
    case hmem =>
      simp only [gcdAC, arenaC, lendC, outQ, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
        StoreCells2]
      rw [h15]
      xnormt
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      simp only [gcdAC, arenaC, lendC, pullC, gcdMk, GcdLimbs.gcdC, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      refine ⟨hp1, ofNat_slice_len hik1, hp2, ofNat_slice_len hik2, trivial, hr9, ?_, ?_, hl53, hc1, hc2⟩
      · rw [slice_len hik1]; omega
      · rw [slice_len hik2]; omega
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
        SepProp.Satisfies.mono (by repeat (first | exact Make.any_base | refine Make.any_step ?_)) hm'⟩))
    case hacc =>
      simp only [gcdAC, arenaC, lendC, pullC, gcdMk, GcdLimbs.gcdC, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      exact ⟨slice_rd hB hik1 hws, slice_rd hB hik2 hws, hwL⟩
    case hstk => exact ⟨X86WP.RdOK.of_wr hG, hG⟩
    case hret =>
      intro s1 _
      simp only [gcdAC, arenaC, lendC, outQ, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine wpS_open fun l' hl => ?_
      simp only [A2.a, A2.b] at hl
      rw [hv1, hv2] at hl
      xrun hk
      xcut (.make (Nat.gcd x.n1 x.n2) l')
      · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept⟩, hargs, hacc, ⟨hW, hG⟩, ⟨?_, ?_, ?_⟩, ?_, hl⟩
        · rw [hop]; rfl
        · rw [hop]; rfl
        · rw [hop]; rfl
        · rw [hop]; rfl
      · simp only [CutMem, TailCells, StoreCells2, LimbCells, BoolCells, frameTop] at hm ⊢
        rw [← h15] at hm
        rw [hl.1]
        xsep hm
  · xend
    exact b_exit ConLecheX86.Prove.Exit.GiveUp.decline h14 h15 hdf hkept hm
      (by repeat (first | exact Make.any_base | refine Make.any_step ?_))

theorem r_shr {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 48 < 2 ^ 64)
    (hshr : natShrC.Meets dg (Kraken.Labels.label! "nat_shr")) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (pl : Bool) :
    (cuts dg x R ra t).Region (binopC.Outcome (dg + 48) x R ra t) (.op .shiftRight pl) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hop, hbx, hargs, hacc, hW, hregs⟩ := hpre
  obtain ⟨⟨hok, hgen, hpay⟩, hlr, hbools, hn1, hn2, hl53⟩ := id hargs
  obtain ⟨hsa, hga, hwL⟩ := id hacc
  obtain ⟨hW, hG⟩ := id hW
  obtain ⟨⟨hvw1, hvw2, hroom, hr8, hr9⟩, h12⟩ := hregs
  obtain ⟨i1, hp1, hik1, hv1, hc1⟩ := view_low hroom hvw1
  obtain ⟨i2, hp2, hik2, hv2, hc2⟩ := view_low hroom hvw2
  have hwO := out_wr hroom hsa.wr hok.floor hwL (us_le hok)
  have hws := Nat.le_trans (lowUs_le x pl) (us_le hok)
  have hB := low_wr pl hsa.2.1
  have hO := outWs_length x pl
  have hO53 : (outWs x pl).length < 2 ^ 53 := by rw [hO]; exact hl53
  rw [← hO] at hr9
  rw [node_out s.regs.r15.toBitVec s.regs.r14.toBitVec hroom, h15]
  have hS : X86WP.WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.1
  xrun hk
  ·
    have h2 := ult2_false (by assumption : s.regs.rcx.toBitVec.ult 2#64 = false)
    xcut (.lit false)
    · refine ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hargs, hacc, ⟨hW, hG⟩, by rw [hop]; rfl, ?_, by rw [hop]; rfl⟩
      rw [hop, ← hv1, ← hv2]
      show Sum.inl (Nat.shiftRight _ _) = Sum.inl 0
      rw [shr_big hc2 (by rw [slice_len hik2]; omega) (by rw [slice_len hik1]; omega)]
    · simp only [CutMem, frameTop] at hm ⊢
      rw [node_out _ _ hroom]
      simp only [OpCells] at hm ⊢
      rw [← h15] at hm
      xsep hm
  ·
    have h1 : s.regs.rcx.toBitVec.toNat = 1 := by
      have := beq0_false (by assumption : (s.regs.rcx.toBitVec == 0#64) = false)
      have := ult2_true (by assumption : s.regs.rcx.toBitVec.ult 2#64 = true)
      omega
    have hi2 : i2 + 1 < (lowUs x pl).length := by omega
    have hA : t.regs.r15.toBitVec + BitVec.ofNat 64 (4 * i2) = s.regs.rdx.toBitVec := hp2.symm
    have hn2' : x.n2 = (u64At (lowUs x pl) i2).toNat := by
      rw [← hv2, h1, View.limbsAt_one]; simp
    have hrd8 : X86WP.RdOK s.regs.rdx.toBitVec 8 := by
      have h := slice_rd hB hik2 hws
      rw [← hp2, slice_len hik2, h1] at h
      exact h
    simp only [OpCells]
    rw [WordsU.words32_pair t.regs.r15.toBitVec (lowUs x pl) i2 hi2, hA]
    xrun hk
    xcallH (shrA_meets hshr) with (⟨t.regs.r15.toBitVec, (lowUs x pl), i1, s.regs.rsi.toBitVec.toNat, 0, 0,
      (outPtr t.regs.r15.toBitVec x pl, outWs x pl, u64At (lowUs x pl) i2), ⟨by omega, by omega⟩⟩ : A2 ShZ)
    case hd => omega
    case hmem =>
      simp only [shrAC, arenaC, lendC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
        OpCells]
      rw [WordsU.words32_pair t.regs.r15.toBitVec (lowUs x pl) i2 hi2, ← hp2]
      xnormt
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      simp only [shrAC, arenaC, lendC, pullC, shlMk, natShrC, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      refine ⟨hp1, ofNat_slice_len hik1, trivial, hr8, hr9, ?_, hO53⟩
      rw [slice_len hik1]; omega
    case hend => intro _ _ _ h; exact h.elim
    case hacc =>
      simp only [shrAC, arenaC, lendC, pullC, shlMk, natShrC, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      exact ⟨slice_rd hB hik1 hws, hwO⟩
    case hstk => exact ⟨X86WP.RdOK.of_wr hG, hG⟩
    case hret =>
      intro s1 _
      simp only [shrAC, arenaC, lendC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine wpS_open fun o' ho => ?_
      xrun hk
      · have hne : (s1.regs.rax.toBitVec == 18446744073709551615#64) = false := by assumption
        obtain ⟨hlo, hres⟩ := ho
        simp only [shlMk, afterCall, A2.a] at hlo hres
        rcases ite_cases hres with ⟨-, hres⟩ | ⟨hcnd, hres⟩
        · exact absurd hne (by rw [hres.1]; decide)
        obtain ⟨hr, hv, -, hcan⟩ := hres
        have hYn : (u64At (lowUs x pl) i2).toNat = x.n2 := hn2'.symm
        rw [hv1, hYn] at hv
        have hk1 := slice_len hik1
        xcut (.makeL pl (Nat.shiftRight x.n1 x.n2) o')
        · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept⟩, hargs, hacc, ⟨hW, hG⟩, ⟨?_, ?_, ?_⟩, ?_, hroom, h12, hlo.trans hO, ?_, ?_, ?_⟩
          · rw [hop]; rfl
          · rw [hop]; rfl
          · rw [hop]; rfl
          · rw [hop]; rfl
          · omega
          · simpa using hv
          · simpa using hcan
        · simp only [CutMem, OpCells, frameTop] at hm ⊢
          rw [← h15] at hm
          xsep hm
      · xend
        exact b_exit ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 rfl hkept hm
          (by repeat (first | exact Make.any_base | refine Make.any_step ?_))

  ·
    have h0 := eq0_toNat (by assumption : s.regs.rcx.toBitVec = 0#64)
    have hn2' : x.n2 = 0 := by rw [← hv2, h0, View.limbsAt_zero]; simp
    xcallH (shrA_meets hshr) with (⟨t.regs.r15.toBitVec, (lowUs x pl), i1, s.regs.rsi.toBitVec.toNat, 0, 0,
      (outPtr t.regs.r15.toBitVec x pl, outWs x pl, 0#64), ⟨by omega, by omega⟩⟩ : A2 ShZ)
    case hd => omega
    case hmem =>
      simp only [shrAC, arenaC, lendC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
        OpCells]
      xnormt
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      simp only [shrAC, arenaC, lendC, pullC, shlMk, natShrC, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      refine ⟨hp1, ofNat_slice_len hik1, trivial, hr8, hr9, ?_, hO53⟩
      rw [slice_len hik1]; omega
    case hend => intro _ _ _ h; exact h.elim
    case hacc =>
      simp only [shrAC, arenaC, lendC, pullC, shlMk, natShrC, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      exact ⟨slice_rd hB hik1 hws, hwO⟩
    case hstk => exact ⟨X86WP.RdOK.of_wr hG, hG⟩
    case hret =>
      intro s1 _
      simp only [shrAC, arenaC, lendC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine wpS_open fun o' ho => ?_
      xrun hk
      · have hne : (s1.regs.rax.toBitVec == 18446744073709551615#64) = false := by assumption
        obtain ⟨hlo, hres⟩ := ho
        simp only [shlMk, afterCall, A2.a] at hlo hres
        rcases ite_cases hres with ⟨-, hres⟩ | ⟨hcnd, hres⟩
        · exact absurd hne (by rw [hres.1]; decide)
        obtain ⟨hr, hv, -, hcan⟩ := hres
        have hYn : (0#64).toNat = x.n2 := by rw [hn2']; rfl
        rw [hv1, hYn] at hv
        have hk1 := slice_len hik1
        xcut (.makeL pl (Nat.shiftRight x.n1 x.n2) o')
        · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept⟩, hargs, hacc, ⟨hW, hG⟩, ⟨?_, ?_, ?_⟩, ?_, hroom, h12, hlo.trans hO, ?_, ?_, ?_⟩
          · rw [hop]; rfl
          · rw [hop]; rfl
          · rw [hop]; rfl
          · rw [hop]; rfl
          · omega
          · simpa using hv
          · simpa using hcan
        · simp only [CutMem, OpCells, frameTop] at hm ⊢
          rw [← h15] at hm
          xsep hm
      · xend
        exact b_exit ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 rfl hkept hm
          (by repeat (first | exact Make.any_base | refine Make.any_step ?_))

theorem r_shl {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 48 < 2 ^ 64)
    (hshl : natShlC.Meets dg (Kraken.Labels.label! "nat_shl")) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (pl : Bool) :
    (cuts dg x R ra t).Region (binopC.Outcome (dg + 48) x R ra t) (.op .shiftLeft pl) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hop, hbx, hargs, hacc, hW, hregs⟩ := hpre
  obtain ⟨⟨hok, hgen, hpay⟩, hlr, hbools, hn1, hn2, hl53⟩ := id hargs
  obtain ⟨hsa, hga, hwL⟩ := id hacc
  obtain ⟨hW, hG⟩ := id hW
  obtain ⟨⟨hvw1, hvw2, hroom, hr8, hr9⟩, h12⟩ := hregs
  obtain ⟨i1, hp1, hik1, hv1, hc1⟩ := view_low hroom hvw1
  obtain ⟨i2, hp2, hik2, hv2, hc2⟩ := view_low hroom hvw2
  have hwO := out_wr hroom hsa.wr hok.floor hwL (us_le hok)
  have hws := Nat.le_trans (lowUs_le x pl) (us_le hok)
  have hB := low_wr pl hsa.2.1
  have hO := outWs_length x pl
  have hO53 : (outWs x pl).length < 2 ^ 53 := by rw [hO]; exact hl53
  rw [← hO] at hr9
  rw [node_out s.regs.r15.toBitVec s.regs.r14.toBitVec hroom, h15]
  have hS : X86WP.WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.1
  have hk1 := slice_len hik1
  have hsz1 := size_words (l := View.limbsAt (lowUs x pl) i1 s.regs.rsi.toBitVec.toNat)
  rw [hv1, hk1] at hsz1
  xrun hk
  ·
    have h0 := eq0_toNat (by assumption : s.regs.rsi.toBitVec = 0#64)
    have hn1' : x.n1 = 0 := by rw [← hv1, h0, View.limbsAt_zero]; simp
    xcut (.lit false)
    · refine ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hargs, hacc, ⟨hW, hG⟩, ?_, ?_, by rw [hop]; rfl⟩
      · rw [hop, hn1']; simp [ConLeche.Cached.natOpRefusal]
      · rw [hop, hn1']
        show Sum.inl (Nat.shiftLeft 0 _) = Sum.inl 0
        rw [show Nat.shiftLeft 0 x.n2 = 0 from Nat.zero_shiftLeft _]
    · simp only [CutMem, frameTop] at hm ⊢
      rw [node_out _ _ hroom]
      simp only [OpCells] at hm ⊢
      rw [← h15] at hm
      xsep hm
  ·
    have hne1 := beq0_false (by assumption : (s.regs.rsi.toBitVec == 0#64) = false)
    have h1 : s.regs.rcx.toBitVec.toNat = 1 := by
      have := beq0_false (by assumption : (s.regs.rcx.toBitVec == 0#64) = false)
      have := ult2_true (by assumption : s.regs.rcx.toBitVec.ult 2#64 = true)
      omega
    have hi2 : i2 + 1 < (lowUs x pl).length := by omega
    have hA : t.regs.r15.toBitVec + BitVec.ofNat 64 (4 * i2) = s.regs.rdx.toBitVec := hp2.symm
    have hn2' : x.n2 = (u64At (lowUs x pl) i2).toNat := by
      rw [← hv2, h1, View.limbsAt_one]; simp
    have hrd8 : X86WP.RdOK s.regs.rdx.toBitVec 8 := by
      have h := slice_rd hB hik2 hws
      rw [← hp2, slice_len hik2, h1] at h
      exact h
    simp only [OpCells]
    rw [WordsU.words32_pair t.regs.r15.toBitVec (lowUs x pl) i2 hi2, hA]
    xrun hk
    · have hy := ult_false_le (by assumption : (4294967295#64).ult (u64At (lowUs x pl) i2) = false)
      have hle := ult_false_le (by assumption : (134217728#64).ult
        (u64At (lowUs x pl) i2 >>> 3 + s.regs.rsi.toBitVec * 8#64 + 1#64) = false)
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow] at hle hy
      have hb : x.n2 ≤ 4294967295 := by omega
      have hs : ConLeche.Cached.natSizeBytes x.n1 + x.n2 / 8 + 1 ≤ 134217728 := by
        have := hsz1 (by omega)
        rw [hn2']; omega
      xcallH (shlA_meets hshl) with (⟨t.regs.r15.toBitVec, (lowUs x pl), i1, s.regs.rsi.toBitVec.toNat, 0, 0,
        (outPtr t.regs.r15.toBitVec x pl, outWs x pl, u64At (lowUs x pl) i2), ⟨by omega, by omega⟩⟩ : A2 ShZ)
      case hd => omega
      case hmem =>
        simp only [shlAC, arenaC, lendC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
          OpCells]
        rw [WordsU.words32_pair t.regs.r15.toBitVec (lowUs x pl) i2 hi2, ← hp2]
        xnormt
        xent
      case hal => exact hal
      case hdf => exact hdf
      case hargs =>
        simp only [shlAC, arenaC, lendC, pullC, shlMk, natShlC, callEntry, MachineData.noMem, Reg64s.get64,
          Reg64s.set64]
        refine ⟨hp1, ofNat_slice_len hik1, by first | trivial | rfl, hr8, hr9, ?_, hO53, by omega⟩
        rw [slice_len hik1]; omega
      case hend => intro _ _ _ h; exact h.elim
      case hacc =>
        simp only [shlAC, arenaC, lendC, pullC, shlMk, natShlC, callEntry, MachineData.noMem, Reg64s.get64,
          Reg64s.set64]
        exact ⟨slice_rd hB hik1 hws, hwO⟩
      case hstk => exact ⟨X86WP.RdOK.of_wr hG, hG⟩
      case hret =>
        intro s1 _
        simp only [shlAC, arenaC, lendC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine wpS_open fun o' ho => ?_
        xrun hk
        · have hne : (s1.regs.rax.toBitVec == 18446744073709551615#64) = false := by assumption
          obtain ⟨hlo, hres⟩ := ho
          simp only [shlMk, afterCall, A2.a] at hlo hres
          rcases ite_cases hres with ⟨-, hres⟩ | ⟨hcnd, hres⟩
          · exact absurd hne (by rw [hres.1]; decide)
          obtain ⟨hr, -, hv, -, hcan⟩ := hres
          have hYn : (u64At (lowUs x pl) i2).toNat = x.n2 := hn2'.symm
          rw [hv1, hYn] at hv
          have hcan' := hcan hc1
          xcut (.makeL pl (Nat.shiftLeft x.n1 x.n2) o')
          · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept⟩, hargs, hacc, ⟨hW, hG⟩, ⟨?_, ?_, ?_⟩, ?_, hroom, h12, hlo.trans hO, ?_, ?_, ?_⟩
            · rw [hop]; exact shl_ok hb hs
            · rw [hop]; rfl
            · rw [hop]; rfl
            · rw [hop]; rfl
            · omega
            · simpa using hv
            · simpa using hcan'
          · simp only [CutMem, OpCells, frameTop] at hm ⊢
            rw [← h15] at hm
            xsep hm
        · xend
          exact b_exit ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 rfl hkept hm
            (by repeat (first | exact Make.any_base | refine Make.any_step ?_))

    · xend
      exact b_exit ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 hdf hkept hm
        (by repeat (first | exact Make.any_base | refine Make.any_step ?_))
    · xend
      exact b_exit ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 hdf hkept hm
        (by repeat (first | exact Make.any_base | refine Make.any_step ?_))

  ·
    xend
    exact b_exit ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 hdf hkept hm
      (by repeat (first | exact Make.any_base | refine Make.any_step ?_))
  ·
    have hne1 := beq0_false (by assumption : (s.regs.rsi.toBitVec == 0#64) = false)
    have h0 := eq0_toNat (by assumption : s.regs.rcx.toBitVec = 0#64)
    have hn2' : x.n2 = 0 := by rw [← hv2, h0, View.limbsAt_zero]; simp
    have hle := ult_false_le (by assumption :
      (134217728#64).ult (s.regs.rsi.toBitVec * 8#64 + 1#64) = false)
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat] at hle
    have hb : x.n2 ≤ 4294967295 := by omega
    have hs : ConLeche.Cached.natSizeBytes x.n1 + x.n2 / 8 + 1 ≤ 134217728 := by
      have := hsz1 (by omega)
      rw [hn2']; omega
    xcallH (shlA_meets hshl) with (⟨t.regs.r15.toBitVec, (lowUs x pl), i1, s.regs.rsi.toBitVec.toNat, 0, 0,
      (outPtr t.regs.r15.toBitVec x pl, outWs x pl, 0#64), ⟨by omega, by omega⟩⟩ : A2 ShZ)
    case hd => omega
    case hmem =>
      simp only [shlAC, arenaC, lendC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
        OpCells]
      xnormt
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      simp only [shlAC, arenaC, lendC, pullC, shlMk, natShlC, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      refine ⟨hp1, ofNat_slice_len hik1, trivial, hr8, hr9, ?_, hO53, by decide⟩
      rw [slice_len hik1]; omega
    case hend => intro _ _ _ h; exact h.elim
    case hacc =>
      simp only [shlAC, arenaC, lendC, pullC, shlMk, natShlC, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      exact ⟨slice_rd hB hik1 hws, hwO⟩
    case hstk => exact ⟨X86WP.RdOK.of_wr hG, hG⟩
    case hret =>
      intro s1 _
      simp only [shlAC, arenaC, lendC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine wpS_open fun o' ho => ?_
      xrun hk
      · have hne : (s1.regs.rax.toBitVec == 18446744073709551615#64) = false := by assumption
        obtain ⟨hlo, hres⟩ := ho
        simp only [shlMk, afterCall, A2.a] at hlo hres
        rcases ite_cases hres with ⟨-, hres⟩ | ⟨hcnd, hres⟩
        · exact absurd hne (by rw [hres.1]; decide)
        obtain ⟨hr, -, hv, -, hcan⟩ := hres
        have hYn : (0#64).toNat = x.n2 := by rw [hn2']; rfl
        rw [hv1, hYn] at hv
        have hcan' := hcan hc1
        xcut (.makeL pl (Nat.shiftLeft x.n1 x.n2) o')
        · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept⟩, hargs, hacc, ⟨hW, hG⟩, ⟨?_, ?_, ?_⟩, ?_, hroom, h12, hlo.trans hO, ?_, ?_, ?_⟩
          · rw [hop]; exact shl_ok hb hs
          · rw [hop]; rfl
          · rw [hop]; rfl
          · rw [hop]; rfl
          · omega
          · simpa using hv
          · simpa using hcan'
        · simp only [CutMem, OpCells, frameTop] at hm ⊢
          rw [← h15] at hm
          xsep hm
      · xend
        exact b_exit ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 rfl hkept hm
          (by repeat (first | exact Make.any_base | refine Make.any_step ?_))

  ·
    xend
    exact b_exit ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 hdf hkept hm
      (by repeat (first | exact Make.any_base | refine Make.any_step ?_))

end ConLecheX86.F2.Prove.Nat.Big
