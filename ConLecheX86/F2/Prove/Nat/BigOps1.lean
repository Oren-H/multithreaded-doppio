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

theorem r_make {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 48 < 2 ^ 64)
    (hmake : ConLecheX86.F2.Prove.Nat.Make.makeC.Meets dg (Kraken.Labels.label! "nat_make")) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (v : Nat) (lsp' : List (BitVec 64)) :
    (cuts dg x R ra t).Region (binopC.Outcome (dg + 48) x R ra t) (.make v lsp') := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hargs, hacc, hW, href, hmz, hres⟩ := hpre
  obtain ⟨⟨hok, hgen, hpay⟩, hlr, hbools, hn1, hn2, hl53⟩ := id hargs
  obtain ⟨hsa, hga, hwL⟩ := id hacc
  obtain ⟨hW, hG⟩ := hW
  obtain ⟨hlen', j, hdi, hjr, hval, hcan⟩ := hres
  xrun hk
  simp only [TailCells, LimbCells]
  rw [arena_split x.L lsp' j s.regs.rsi.toBitVec.toNat (by omega)]
  xcallH (makeOwn_meets hmake) with
    (⟨x.st, x.img, x.g, (lsp'.drop j).take s.regs.rsi.toBitVec.toNat, x.lr⟩ : ConLecheX86.F2.Prove.Nat.Make.Args)
  case hd => omega
  case hmem =>
    simp only [makeOwnC, lendC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hdi]
    xnormt
    xent
  case hal => bv_omega
  case hdf => exact hdf
  case hargs =>
    refine ⟨⟨hok, hgen, hpay⟩, hlr, ?_⟩
    show s.regs.rsi.toBitVec.toNat = ((lsp'.drop j).take s.regs.rsi.toBitVec.toNat).length
    rw [ConLecheX86.Prove.Nat.Big.slice_len (by omega)]
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
      SepProp.Satisfies.mono (by repeat (first | exact Make.any_base | refine Make.any_step ?_)) hm'⟩))
  case hacc =>
    simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨by rw [h14, h15]; exact hsa, hga, ?_⟩
    rw [hdi]
    refine X86WP.RdOK.within_wr hwL ?_
    rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, ConLecheX86.Prove.Nat.Big.slice_len (by omega)]
    omega
  case hstk => exact ⟨X86WP.RdOK.of_wr hG, hG⟩
  case hret =>
    intro s1 _
    simp only [makeOwnC, lendC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xrun hk
    xend
    refine Or.inl ⟨rfl, ⟨?_, rfl, ⟨rfl, rfl, rfl, rfl, h14, h15⟩, ?_⟩, hkept, trivial⟩
    · rw [hsp]; bv_omega
    · apply sysv_ret_mem (by omega)
      rw [show dg + 48 = dg + 40 + 8 by omega, peel _ (dg + 40) (by omega),
        show dg + 40 = dg + 32 + 8 by omega, peel _ (dg + 32) (by omega),
        show dg + 32 = dg + 24 + 8 by omega, peel _ (dg + 24) (by omega),
        show dg + 24 = dg + 16 + 8 by omega, peel _ (dg + 16) (by omega),
        show dg + 16 = dg + 8 + 8 by omega, peel _ (dg + 8) (by omega), peel _ dg (by omega), hsp]
      refine SepProp.Satisfies.mono (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_left (post_made (o := lsp') href (.inl hmz) (by omega) rfl)))) ?_
      simp only [LimbCells, binopC, MachineData.noMem]
      rw [arena_split x.L lsp' j s.regs.rsi.toBitVec.toNat (by omega)]
      simp only [GenMadePost2, MachineData.noMem, hval, frameTop, BoolCells, litPad] at hm ⊢
      rw [hdi, h14, h15] at hm
      xnormt
      xsep hm

theorem r_add {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 48 < 2 ^ 64)
    (hadd : natAddC.Meets dg (Kraken.Labels.label! "pilot_nat_add")) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts dg x R ra t).Region (binopC.Outcome (dg + 48) x R ra t) (.op .add) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hop, hbx, hargs, hacc, hW, hregs⟩ := hpre
  obtain ⟨⟨hok, hgen, hpay⟩, hlr, hbools, hn1, hn2, hl53⟩ := id hargs
  obtain ⟨hsa, hga, hwL⟩ := id hacc
  obtain ⟨hW, hG⟩ := id hW
  obtain ⟨⟨i1, hp1, hik1, hv1, hc1⟩, ⟨i2, hp2, hik2, hv2, hc2⟩, h12, h13, hbp, hr8, hr9⟩ := hregs
  have hws := us_le hok
  have hB := hsa.2.1
  have hS : X86WP.WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.1
  xrun hk
  xcallH (addA_meets hadd) with (⟨t.regs.r15.toBitVec, x.img.us, i1, s.regs.rsi.toBitVec.toNat, i2,
    s.regs.rcx.toBitVec.toNat, (x.L, x.lsp), ⟨by omega, by omega⟩⟩ : A2 OutZ)
  case hd => omega
  case hmem =>
    simp only [addAC, arenaC, lendC, outQ, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
      NodeCells, StoreCells2, LimbCells]
    rw [h15]
    xnormt
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    simp only [addAC, arenaC, lendC, pullC, addMk, natAddC, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    refine ⟨hp1, ofNat_slice_len hik1, hp2, ofNat_slice_len hik2, hr8, hr9, ?_, ?_, hl53⟩
    · rw [slice_len hik1]; omega
    · rw [slice_len hik2]; omega
  case hend => intro _ _ _ h; exact h.elim
  case hacc =>
    simp only [addAC, arenaC, lendC, pullC, addMk, natAddC, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    exact ⟨slice_rd hB hik1 hws, slice_rd hB hik2 hws, hwL⟩
  case hstk => exact ⟨X86WP.RdOK.of_wr hG, hG⟩
  case hret =>
    intro s1 _
    simp only [addAC, arenaC, lendC, outQ, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine wpS_open fun o' ho => ?_
    xrun hk
    ·
      xend
      exact b_exit ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 rfl hkept hm
        (by repeat (first | exact Make.any_base | refine Make.any_step ?_))
    ·
      xend
      exact b_exit ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 rfl hkept hm
        (by repeat (first | exact Make.any_base | refine Make.any_step ?_))
    · have hne : (s1.regs.rax.toBitVec == 18446744073709551615#64) = false := by assumption
      have hle : (16777216#64).ult s1.regs.rax.toBitVec = false := by assumption
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_lt] at hle
      obtain ⟨hlo, hres⟩ := ho
      simp only [addMk, afterCall, A2.a, A2.b] at hlo hres
      rcases ite_cases hres with ⟨-, hres⟩ | ⟨-, hres⟩
      · exact absurd hne (by rw [hres.1]; decide)
      obtain ⟨hr, hv, -, hcan⟩ := hres
      rw [hv1, hv2] at hv
      have hcan' := hcan hc1 hc2
      have hsz := size_le hv (by simp only [List.length_take]; omega)
      xrun hk
      xcut (.make (x.n1 + x.n2) o')
      · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept⟩, hargs, hacc, ⟨hW, hG⟩, ⟨?_, ?_, ?_⟩, ?_, hlo, 0, ?_, ?_, ?_, ?_⟩
        · rw [hop]; rfl
        · rw [hop]; rfl
        · exact refused_of_size hsz
        · rw [hop]; rfl
        · simp
        · omega
        · simpa using hv
        · simpa using hcan'
      · simp only [CutMem, TailCells, StoreCells2, LimbCells, BoolCells, frameTop] at hm ⊢
        rw [← h15] at hm
        rw [hlo]
        xsep hm

theorem r_sub {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 48 < 2 ^ 64)
    (hsub : Sub.natSubC.Meets dg (Kraken.Labels.label! "nat_sub")) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts dg x R ra t).Region (binopC.Outcome (dg + 48) x R ra t) (.op .sub) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hop, hbx, hargs, hacc, hW, hregs⟩ := hpre
  obtain ⟨⟨hok, hgen, hpay⟩, hlr, hbools, hn1, hn2, hl53⟩ := id hargs
  obtain ⟨hsa, hga, hwL⟩ := id hacc
  obtain ⟨hW, hG⟩ := id hW
  obtain ⟨⟨i1, hp1, hik1, hv1, hc1⟩, ⟨i2, hp2, hik2, hv2, hc2⟩, h12, h13, hbp, hr8, hr9⟩ := hregs
  have hws := us_le hok
  have hB := hsa.2.1
  have hS : X86WP.WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.1
  xrun hk
  xcallH (subA_meets hsub) with (⟨t.regs.r15.toBitVec, x.img.us, i1, s.regs.rsi.toBitVec.toNat, i2,
    s.regs.rcx.toBitVec.toNat, (x.L, x.lsp), ⟨by omega, by omega⟩⟩ : A2 OutZ)
  case hd => omega
  case hmem =>
    simp only [subAC, arenaC, lendC, outQ, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
      NodeCells, StoreCells2, LimbCells]
    rw [h15]
    xnormt
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    simp only [subAC, arenaC, lendC, pullC, subMk, Sub.natSubC, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    refine ⟨hp1, ofNat_slice_len hik1, hp2, ofNat_slice_len hik2, hr8, hr9, ?_, ?_, hl53, hc1, hc2⟩
    · rw [slice_len hik1]; omega
    · rw [slice_len hik2]; omega
  case hend => intro _ _ _ h; exact h.elim
  case hacc =>
    simp only [subAC, arenaC, lendC, pullC, subMk, Sub.natSubC, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    exact ⟨slice_rd hB hik1 hws, slice_rd hB hik2 hws, hwL⟩
  case hstk => exact ⟨X86WP.RdOK.of_wr hG, hG⟩
  case hret =>
    intro s1 _
    simp only [subAC, arenaC, lendC, outQ, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine wpS_open fun o' ho => ?_
    xrun hk
    ·
      xend
      exact b_exit ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 rfl hkept hm
        (by repeat (first | exact Make.any_base | refine Make.any_step ?_))
    ·
      xend
      exact b_exit ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 rfl hkept hm
        (by repeat (first | exact Make.any_base | refine Make.any_step ?_))
    · have hne : (s1.regs.rax.toBitVec == 18446744073709551615#64) = false := by assumption
      have hle : (16777216#64).ult s1.regs.rax.toBitVec = false := by assumption
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_lt] at hle
      obtain ⟨hlo, hres⟩ := ho
      simp only [subMk, afterCall, A2.a, A2.b] at hlo hres
      rcases ite_cases hres with ⟨-, hres⟩ | ⟨hcnd, hres⟩
      · exact absurd hne (by rw [hres.1]; decide)
      obtain ⟨hr, hv, hcan, -⟩ := hres
      rw [hv1, hv2] at hv
      have hsz := size_le hv (by simp only [List.length_take]; omega)
      xrun hk
      xcut (.make (x.n1 - x.n2) o')
      · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept⟩, hargs, hacc, ⟨hW, hG⟩, ⟨?_, ?_, ?_⟩, ?_, hlo, 0, ?_, ?_, ?_, ?_⟩
        · rw [hop]; rfl
        · rw [hop]; rfl
        · exact refused_of_size hsz
        · rw [hop]; rfl
        · simp
        · omega
        · simpa using hv
        · simpa using hcan
      · simp only [CutMem, TailCells, StoreCells2, LimbCells, BoolCells, frameTop] at hm ⊢
        rw [← h15] at hm
        rw [hlo]
        xsep hm

theorem r_land {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 48 < 2 ^ 64)
    (hland : And.natAndC.Meets dg (Kraken.Labels.label! "nat_and")) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts dg x R ra t).Region (binopC.Outcome (dg + 48) x R ra t) (.op .land) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hop, hbx, hargs, hacc, hW, hregs⟩ := hpre
  obtain ⟨⟨hok, hgen, hpay⟩, hlr, hbools, hn1, hn2, hl53⟩ := id hargs
  obtain ⟨hsa, hga, hwL⟩ := id hacc
  obtain ⟨hW, hG⟩ := id hW
  obtain ⟨⟨i1, hp1, hik1, hv1, hc1⟩, ⟨i2, hp2, hik2, hv2, hc2⟩, h12, h13, hbp, hr8, hr9⟩ := hregs
  have hws := us_le hok
  have hB := hsa.2.1
  have hS : X86WP.WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.1
  xrun hk
  xcallH (andA_meets hland) with (⟨t.regs.r15.toBitVec, x.img.us, i1, s.regs.rsi.toBitVec.toNat, i2,
    s.regs.rcx.toBitVec.toNat, (x.L, x.lsp), ⟨by omega, by omega⟩⟩ : A2 OutZ)
  case hd => omega
  case hmem =>
    simp only [andAC, arenaC, lendC, outQ, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
      NodeCells, StoreCells2, LimbCells]
    rw [h15]
    xnormt
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    simp only [andAC, arenaC, lendC, pullC, andMk, And.natAndC, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    refine ⟨hp1, ofNat_slice_len hik1, hp2, ofNat_slice_len hik2, hr8, hr9, ?_, ?_, hl53⟩
    · rw [slice_len hik1]; omega
    · rw [slice_len hik2]; omega
  case hend => intro _ _ _ h; exact h.elim
  case hacc =>
    simp only [andAC, arenaC, lendC, pullC, andMk, And.natAndC, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    exact ⟨slice_rd hB hik1 hws, slice_rd hB hik2 hws, hwL⟩
  case hstk => exact ⟨X86WP.RdOK.of_wr hG, hG⟩
  case hret =>
    intro s1 _
    simp only [andAC, arenaC, lendC, outQ, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine wpS_open fun o' ho => ?_
    xrun hk
    ·
      xend
      exact b_exit ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 rfl hkept hm
        (by repeat (first | exact Make.any_base | refine Make.any_step ?_))
    · have hne : (s1.regs.rax.toBitVec == 18446744073709551615#64) = false := by assumption
      obtain ⟨hlo, hres⟩ := ho
      simp only [andMk, afterCall, A2.a, A2.b] at hlo hres
      rcases ite_cases hres with ⟨-, hres⟩ | ⟨hcnd, hres⟩
      · exact absurd hne (by rw [hres.1]; decide)
      obtain ⟨hr, hv, hcan, -⟩ := hres
      rw [hv1, hv2] at hv
      xrun hk
      xcut (.make (x.n1 &&& x.n2) o')
      · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept⟩, hargs, hacc, ⟨hW, hG⟩, ⟨?_, ?_, ?_⟩, ?_, hlo, 0, ?_, ?_, ?_, ?_⟩
        · rw [hop]; rfl
        · rw [hop]; rfl
        · rw [hop]; rfl
        · rw [hop]; rfl
        · simp
        · omega
        · simpa using hv
        · simpa using hcan
      · simp only [CutMem, TailCells, StoreCells2, LimbCells, BoolCells, frameTop] at hm ⊢
        rw [← h15] at hm
        rw [hlo]
        xsep hm

theorem r_lor {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 48 < 2 ^ 64)
    (hlor : Or.natOrC.Meets dg (Kraken.Labels.label! "nat_or")) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts dg x R ra t).Region (binopC.Outcome (dg + 48) x R ra t) (.op .lor) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hop, hbx, hargs, hacc, hW, hregs⟩ := hpre
  obtain ⟨⟨hok, hgen, hpay⟩, hlr, hbools, hn1, hn2, hl53⟩ := id hargs
  obtain ⟨hsa, hga, hwL⟩ := id hacc
  obtain ⟨hW, hG⟩ := id hW
  obtain ⟨⟨i1, hp1, hik1, hv1, hc1⟩, ⟨i2, hp2, hik2, hv2, hc2⟩, h12, h13, hbp, hr8, hr9⟩ := hregs
  have hws := us_le hok
  have hB := hsa.2.1
  have hS : X86WP.WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.1
  xrun hk
  xcallH (orA_meets hlor) with (⟨t.regs.r15.toBitVec, x.img.us, i1, s.regs.rsi.toBitVec.toNat, i2,
    s.regs.rcx.toBitVec.toNat, (x.L, x.lsp), ⟨by omega, by omega⟩⟩ : A2 OutZ)
  case hd => omega
  case hmem =>
    simp only [orAC, arenaC, lendC, outQ, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
      NodeCells, StoreCells2, LimbCells]
    rw [h15]
    xnormt
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    simp only [orAC, arenaC, lendC, pullC, orMk, Or.natOrC, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    refine ⟨hp1, ofNat_slice_len hik1, hp2, ofNat_slice_len hik2, hr8, hr9, ?_, ?_, hl53, hc1, hc2⟩
    · rw [slice_len hik1]; omega
    · rw [slice_len hik2]; omega
  case hend => intro _ _ _ h; exact h.elim
  case hacc =>
    simp only [orAC, arenaC, lendC, pullC, orMk, Or.natOrC, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    exact ⟨slice_rd hB hik1 hws, slice_rd hB hik2 hws, hwL⟩
  case hstk => exact ⟨X86WP.RdOK.of_wr hG, hG⟩
  case hret =>
    intro s1 _
    simp only [orAC, arenaC, lendC, outQ, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine wpS_open fun o' ho => ?_
    xrun hk
    ·
      xend
      exact b_exit ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 rfl hkept hm
        (by repeat (first | exact Make.any_base | refine Make.any_step ?_))
    · have hne : (s1.regs.rax.toBitVec == 18446744073709551615#64) = false := by assumption
      obtain ⟨hlo, hres⟩ := ho
      simp only [orMk, afterCall, A2.a, A2.b] at hlo hres
      rcases ite_cases hres with ⟨-, hres⟩ | ⟨hcnd, hres⟩
      · exact absurd hne (by rw [hres.1]; decide)
      obtain ⟨hr, hv, hcan, -⟩ := hres
      rw [hv1, hv2] at hv
      xrun hk
      xcut (.make (x.n1 ||| x.n2) o')
      · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept⟩, hargs, hacc, ⟨hW, hG⟩, ⟨?_, ?_, ?_⟩, ?_, hlo, 0, ?_, ?_, ?_, ?_⟩
        · rw [hop]; rfl
        · rw [hop]; rfl
        · rw [hop]; rfl
        · rw [hop]; rfl
        · simp
        · omega
        · simpa using hv
        · simpa using hcan
      · simp only [CutMem, TailCells, StoreCells2, LimbCells, BoolCells, frameTop] at hm ⊢
        rw [← h15] at hm
        rw [hlo]
        xsep hm

theorem r_xor {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 48 < 2 ^ 64)
    (hxor : Xor.natXorC.Meets dg (Kraken.Labels.label! "nat_xor")) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts dg x R ra t).Region (binopC.Outcome (dg + 48) x R ra t) (.op .xor) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hop, hbx, hargs, hacc, hW, hregs⟩ := hpre
  obtain ⟨⟨hok, hgen, hpay⟩, hlr, hbools, hn1, hn2, hl53⟩ := id hargs
  obtain ⟨hsa, hga, hwL⟩ := id hacc
  obtain ⟨hW, hG⟩ := id hW
  obtain ⟨⟨i1, hp1, hik1, hv1, hc1⟩, ⟨i2, hp2, hik2, hv2, hc2⟩, h12, h13, hbp, hr8, hr9⟩ := hregs
  have hws := us_le hok
  have hB := hsa.2.1
  have hS : X86WP.WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.1
  xrun hk
  xcallH (xorA_meets hxor) with (⟨t.regs.r15.toBitVec, x.img.us, i1, s.regs.rsi.toBitVec.toNat, i2,
    s.regs.rcx.toBitVec.toNat, (x.L, x.lsp), ⟨by omega, by omega⟩⟩ : A2 OutZ)
  case hd => omega
  case hmem =>
    simp only [xorAC, arenaC, lendC, outQ, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
      NodeCells, StoreCells2, LimbCells]
    rw [h15]
    xnormt
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    simp only [xorAC, arenaC, lendC, pullC, xorMk, Xor.natXorC, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    refine ⟨hp1, ofNat_slice_len hik1, hp2, ofNat_slice_len hik2, hr8, hr9, ?_, ?_, hl53⟩
    · rw [slice_len hik1]; omega
    · rw [slice_len hik2]; omega
  case hend => intro _ _ _ h; exact h.elim
  case hacc =>
    simp only [xorAC, arenaC, lendC, pullC, xorMk, Xor.natXorC, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    exact ⟨slice_rd hB hik1 hws, slice_rd hB hik2 hws, hwL⟩
  case hstk => exact ⟨X86WP.RdOK.of_wr hG, hG⟩
  case hret =>
    intro s1 _
    simp only [xorAC, arenaC, lendC, outQ, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine wpS_open fun o' ho => ?_
    xrun hk
    ·
      xend
      exact b_exit ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 rfl hkept hm
        (by repeat (first | exact Make.any_base | refine Make.any_step ?_))
    · have hne : (s1.regs.rax.toBitVec == 18446744073709551615#64) = false := by assumption
      obtain ⟨hlo, hres⟩ := ho
      simp only [xorMk, afterCall, A2.a, A2.b] at hlo hres
      rcases ite_cases hres with ⟨-, hres⟩ | ⟨hcnd, hres⟩
      · exact absurd hne (by rw [hres.1]; decide)
      obtain ⟨hr, hv, hcan, -⟩ := hres
      rw [hv1, hv2] at hv
      xrun hk
      xcut (.make (x.n1 ^^^ x.n2) o')
      · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept⟩, hargs, hacc, ⟨hW, hG⟩, ⟨?_, ?_, ?_⟩, ?_, hlo, 0, ?_, ?_, ?_, ?_⟩
        · rw [hop]; rfl
        · rw [hop]; rfl
        · rw [hop]; rfl
        · rw [hop]; rfl
        · simp
        · omega
        · simpa using hv
        · simpa using hcan
      · simp only [CutMem, TailCells, StoreCells2, LimbCells, BoolCells, frameTop] at hm ⊢
        rw [← h15] at hm
        rw [hlo]
        xsep hm

theorem r_lit {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 48 < 2 ^ 64)
    (hnl : ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets dg (Kraken.Labels.label! "st_mk_natlit")) (x : Args) (R : SepProp)
    (ra : Int64) (t : MachineData) (one : Bool) :
    (cuts dg x R ra t).Region (binopC.Outcome (dg + 48) x R ra t) (.lit one) := by
  cases one
  · xenter hk
    obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hargs, hacc, hW, href⟩ := hpre
    obtain ⟨⟨hok, hgen, hpay⟩, hlr, hbools, hn1, hn2, hl53⟩ := id hargs
    obtain ⟨hsa, hga, hwL⟩ := id hacc
    obtain ⟨hW, hG⟩ := id hW
    simp only [↓reduceIte, Bool.false_eq_true] at href
    xrun hk
    xcallH hnl with (⟨x.st, x.img, x.g, 0, x.lr⟩ : ConLecheX86.F2.Prove.Store.MkNatLit.Args)
    case hd => omega
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, NodeCells]
      xnormt
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      refine ⟨⟨hok, hgen, hpay⟩, hlr, ?_⟩
      simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rfl
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends.1 h14 h15 hkept,
        SepProp.Satisfies.mono (by repeat (first | exact Make.any_base | refine Make.any_step ?_)) hm'⟩))
    case hacc =>
      simp only [ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨by rw [h14, h15]; exact hsa, hga⟩
    case hstk => exact ⟨X86WP.RdOK.of_wr hG, hG⟩
    case hret =>
      intro s1 _
      simp only [ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xrun hk
      xend
      refine Or.inl ⟨rfl, ⟨?_, rfl, ⟨rfl, rfl, rfl, rfl, h14, h15⟩, ?_⟩, hkept, trivial⟩
      · rw [hsp]; bv_omega
      · apply sysv_ret_mem (by omega)
        rw [show dg + 48 = dg + 40 + 8 by omega, peel _ (dg + 40) (by omega),
          show dg + 40 = dg + 32 + 8 by omega, peel _ (dg + 32) (by omega),
          show dg + 32 = dg + 24 + 8 by omega, peel _ (dg + 24) (by omega),
          show dg + 24 = dg + 16 + 8 by omega, peel _ (dg + 16) (by omega),
          show dg + 16 = dg + 8 + 8 by omega, peel _ (dg + 8) (by omega), peel _ dg (by omega), hsp]
        refine SepProp.Satisfies.mono (sepConj_mono_right (sepConj_mono_right
          (sepConj_mono_left (post_made (o := x.lsp) href (.inr (by decide)) rfl (litPad_small (by decide)))))) ?_
        simp only [GenMadePost2, MachineData.noMem, frameTop, BoolCells, LimbCells] at hm ⊢
        rw [h14, h15] at hm
        xnormt
        xsep hm
  · xenter hk
    obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hargs, hacc, hW, href⟩ := hpre
    obtain ⟨⟨hok, hgen, hpay⟩, hlr, hbools, hn1, hn2, hl53⟩ := id hargs
    obtain ⟨hsa, hga, hwL⟩ := id hacc
    obtain ⟨hW, hG⟩ := id hW
    simp only [↓reduceIte, Bool.false_eq_true] at href
    xrun hk
    xcallH hnl with (⟨x.st, x.img, x.g, 1, x.lr⟩ : ConLecheX86.F2.Prove.Store.MkNatLit.Args)
    case hd => omega
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, NodeCells]
      xnormt
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      refine ⟨⟨hok, hgen, hpay⟩, hlr, ?_⟩
      simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rfl
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends.1 h14 h15 hkept,
        SepProp.Satisfies.mono (by repeat (first | exact Make.any_base | refine Make.any_step ?_)) hm'⟩))
    case hacc =>
      simp only [ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨by rw [h14, h15]; exact hsa, hga⟩
    case hstk => exact ⟨X86WP.RdOK.of_wr hG, hG⟩
    case hret =>
      intro s1 _
      simp only [ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xrun hk
      xend
      refine Or.inl ⟨rfl, ⟨?_, rfl, ⟨rfl, rfl, rfl, rfl, h14, h15⟩, ?_⟩, hkept, trivial⟩
      · rw [hsp]; bv_omega
      · apply sysv_ret_mem (by omega)
        rw [show dg + 48 = dg + 40 + 8 by omega, peel _ (dg + 40) (by omega),
          show dg + 40 = dg + 32 + 8 by omega, peel _ (dg + 32) (by omega),
          show dg + 32 = dg + 24 + 8 by omega, peel _ (dg + 24) (by omega),
          show dg + 24 = dg + 16 + 8 by omega, peel _ (dg + 16) (by omega),
          show dg + 16 = dg + 8 + 8 by omega, peel _ (dg + 8) (by omega), peel _ dg (by omega), hsp]
        refine SepProp.Satisfies.mono (sepConj_mono_right (sepConj_mono_right
          (sepConj_mono_left (post_made (o := x.lsp) href (.inr (by decide)) rfl (litPad_small (by decide)))))) ?_
        simp only [GenMadePost2, MachineData.noMem, frameTop, BoolCells, LimbCells] at hm ⊢
        rw [h14, h15] at hm
        xnormt
        xsep hm

theorem r_bool {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 48 < 2 ^ 64) (x : Args) (R : SepProp)
    (ra : Int64) (t : MachineData) (b : Bool) :
    (cuts dg x R ra t).Region (binopC.Outcome (dg + 48) x R ra t) (.bool b) := by
  cases b
  all_goals
    xenter hk
    obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hargs, hacc, hW, href, hval⟩ := hpre
    obtain ⟨hsa, hga, hwL⟩ := id hacc
    obtain ⟨hW, hG⟩ := id hW
    have hS : X86WP.WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.1
    simp only [CutMem, NodeCells, BoolCells, frameTop]
    xrun hk
    xend
    refine Or.inl ⟨rfl, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, h14, h15⟩, ?_⟩, hkept, trivial⟩
    · rw [hsp]; bv_omega
    · apply sysv_ret_mem (by omega)
      rw [show dg + 48 = dg + 40 + 8 by omega, peel _ (dg + 40) (by omega),
        show dg + 40 = dg + 32 + 8 by omega, peel _ (dg + 32) (by omega),
        show dg + 32 = dg + 24 + 8 by omega, peel _ (dg + 24) (by omega),
        show dg + 24 = dg + 16 + 8 by omega, peel _ (dg + 16) (by omega),
        show dg + 16 = dg + 8 + 8 by omega, peel _ (dg + 8) (by omega), peel _ dg (by omega), hsp]
      refine SepProp.Satisfies.mono (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_left (post_bool href hval (by simp))))) ?_
      simp only [MachineData.noMem, frameTop, BoolCells, LimbCells, CutMem, NodeCells] at hm ⊢
      rw [h14, h15] at hm
      xnormt
      xsep hm

theorem r_beq {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 48 < 2 ^ 64)
    (hcmp : Cmp.natCmpC.Meets dg (Kraken.Labels.label! "nat_cmp")) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts dg x R ra t).Region (binopC.Outcome (dg + 48) x R ra t) (.op .beq) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hop, hbx, hargs, hacc, hW, hregs⟩ := hpre
  obtain ⟨⟨hok, hgen, hpay⟩, hlr, hbools, hn1, hn2, hl53⟩ := id hargs
  obtain ⟨hsa, hga, hwL⟩ := id hacc
  obtain ⟨hW, hG⟩ := id hW
  obtain ⟨⟨i1, hp1, hik1, hv1, hc1⟩, ⟨i2, hp2, hik2, hv2, hc2⟩, h12, h13, hbp, hr8, hr9⟩ := hregs
  have hws := us_le hok
  have hB := hsa.2.1
  xrun hk
  xcallH (cmpA_meets hcmp) with (⟨t.regs.r15.toBitVec, x.img.us, i1, s.regs.rsi.toBitVec.toNat, i2,
    s.regs.rcx.toBitVec.toNat, (), ⟨by omega, by omega⟩⟩ : A2 Unit)
  case hd => omega
  case hmem =>
    simp only [cmpAC, arenaC, lendC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
      NodeCells, StoreCells2]
    rw [h15]
    xnormt
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    simp only [cmpAC, arenaC, lendC, pullC, cmpMk, Cmp.natCmpC, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    refine ⟨hp1, ofNat_slice_len hik1, hp2, ofNat_slice_len hik2, ?_, ?_, hc1, hc2⟩
    · rw [slice_len hik1]; omega
    · rw [slice_len hik2]; omega
  case hend => intro _ _ _ h; exact h.elim
  case hacc =>
    simp only [cmpAC, arenaC, lendC, pullC, cmpMk, Cmp.natCmpC, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    exact ⟨slice_rd hB hik1 hws, slice_rd hB hik2 hws⟩
  case hstk => exact ⟨X86WP.RdOK.of_wr hG, hG⟩
  case hret =>
    intro s1 hres
    simp only [cmpAC, arenaC, lendC, pullC, cmpMk, Cmp.natCmpC, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64, afterCall] at hres ⊢
    rw [hv1, hv2] at hres
    xrun hk
    · have he : BitVec.setWidth 32 s1.regs.rax.toBitVec = 1#32 := by assumption
      have h3 := ordCode_lt3 (compare x.n1 x.n2)
      have h1 : s1.regs.rax.toBitVec.toNat = 1 := by
        have := congrArg BitVec.toNat he
        simp only [BitVec.toNat_setWidth] at this
        rw [Nat.mod_eq_of_lt (by omega)] at this
        exact this
      have heq : x.n1 = x.n2 := ordCode_one.1 (hres ▸ h1)
      xcut (.bool true)
      · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept⟩, hargs, hacc, ⟨hW, hG⟩, by rw [hop]; rfl, ?_⟩
        rw [hop]; simp [opValue, heq]
      · simp only [CutMem, NodeCells, StoreCells2, LimbCells, BoolCells, frameTop] at hm ⊢
        rw [← h15] at hm
        xsep hm
    · have he : (BitVec.setWidth 32 s1.regs.rax.toBitVec == 1#32) = false := by assumption
      have h3 := ordCode_lt3 (compare x.n1 x.n2)
      have h1 : s1.regs.rax.toBitVec.toNat ≠ 1 := by
        intro h
        have : BitVec.setWidth 32 s1.regs.rax.toBitVec = 1#32 := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; rw [h]; rfl
        rw [this] at he; exact absurd he (by decide)
      have hne : x.n1 ≠ x.n2 := fun h => h1 (by rw [hres]; exact ordCode_one.2 h)
      xcut (.bool false)
      · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept⟩, hargs, hacc, ⟨hW, hG⟩, by rw [hop]; rfl, ?_⟩
        rw [hop]; simp [opValue, hne]
      · simp only [CutMem, NodeCells, StoreCells2, LimbCells, BoolCells, frameTop] at hm ⊢
        rw [← h15] at hm
        xsep hm

theorem r_ble {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 48 < 2 ^ 64)
    (hcmp : Cmp.natCmpC.Meets dg (Kraken.Labels.label! "nat_cmp")) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts dg x R ra t).Region (binopC.Outcome (dg + 48) x R ra t) (.op .ble) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hop, hbx, hargs, hacc, hW, hregs⟩ := hpre
  obtain ⟨⟨hok, hgen, hpay⟩, hlr, hbools, hn1, hn2, hl53⟩ := id hargs
  obtain ⟨hsa, hga, hwL⟩ := id hacc
  obtain ⟨hW, hG⟩ := id hW
  obtain ⟨⟨i1, hp1, hik1, hv1, hc1⟩, ⟨i2, hp2, hik2, hv2, hc2⟩, h12, h13, hbp, hr8, hr9⟩ := hregs
  have hws := us_le hok
  have hB := hsa.2.1
  xrun hk
  xcallH (cmpA_meets hcmp) with (⟨t.regs.r15.toBitVec, x.img.us, i1, s.regs.rsi.toBitVec.toNat, i2,
    s.regs.rcx.toBitVec.toNat, (), ⟨by omega, by omega⟩⟩ : A2 Unit)
  case hd => omega
  case hmem =>
    simp only [cmpAC, arenaC, lendC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
      NodeCells, StoreCells2]
    rw [h15]
    xnormt
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    simp only [cmpAC, arenaC, lendC, pullC, cmpMk, Cmp.natCmpC, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    refine ⟨hp1, ofNat_slice_len hik1, hp2, ofNat_slice_len hik2, ?_, ?_, hc1, hc2⟩
    · rw [slice_len hik1]; omega
    · rw [slice_len hik2]; omega
  case hend => intro _ _ _ h; exact h.elim
  case hacc =>
    simp only [cmpAC, arenaC, lendC, pullC, cmpMk, Cmp.natCmpC, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    exact ⟨slice_rd hB hik1 hws, slice_rd hB hik2 hws⟩
  case hstk => exact ⟨X86WP.RdOK.of_wr hG, hG⟩
  case hret =>
    intro s1 hres
    simp only [cmpAC, arenaC, lendC, pullC, cmpMk, Cmp.natCmpC, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64, afterCall] at hres ⊢
    rw [hv1, hv2] at hres
    xrun hk
    · have he : (1#32).ult (BitVec.setWidth 32 s1.regs.rax.toBitVec) = false := by assumption
      have h3 := ordCode_lt3 (compare x.n1 x.n2)
      simp only [BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat, decide_eq_false_iff_not,
        Nat.not_lt] at he
      have hle : x.n1 ≤ x.n2 := ordCode_le1.1 (by rw [← hres]; omega)
      xcut (.bool true)
      · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept⟩, hargs, hacc, ⟨hW, hG⟩, by rw [hop]; rfl, ?_⟩
        rw [hop]; simp [opValue, hle]
      · simp only [CutMem, NodeCells, StoreCells2, LimbCells, BoolCells, frameTop] at hm ⊢
        rw [← h15] at hm
        xsep hm
    · have he : (1#32).ult (BitVec.setWidth 32 s1.regs.rax.toBitVec) = true := by assumption
      have h3 := ordCode_lt3 (compare x.n1 x.n2)
      simp only [BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat, decide_eq_true_eq] at he
      have hgt : ¬ x.n1 ≤ x.n2 := fun h => absurd (ordCode_le1.2 h) (by rw [← hres]; omega)
      xcut (.bool false)
      · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept⟩, hargs, hacc, ⟨hW, hG⟩, by rw [hop]; rfl, ?_⟩
        rw [hop]; simp [opValue, hgt]
      · simp only [CutMem, NodeCells, StoreCells2, LimbCells, BoolCells, frameTop] at hm ⊢
        rw [← h15] at hm
        xsep hm

end ConLecheX86.F2.Prove.Nat.Big
