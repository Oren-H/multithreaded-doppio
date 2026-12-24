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

theorem r_div {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 48 < 2 ^ 64)
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (pl : Bool) :
    (cuts dg x R ra t).Region (binopC.Outcome (dg + 48) x R ra t) (.op .div pl) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hop, hbx, hargs, hacc, hW, hregs⟩ := hpre
  obtain ⟨⟨hok, hgen, hpay⟩, hlr, hbools, hn1, hn2, hl53⟩ := id hargs
  obtain ⟨hsa, hga, hwL⟩ := id hacc
  obtain ⟨hW, hG⟩ := id hW
  obtain ⟨⟨⟨i1, hp1, ⟨hik1, ht1⟩, hv1, hc1⟩, ⟨i2, hp2, ⟨hik2, ht2⟩, hv2, hc2⟩, -, -, hr9⟩, -⟩ := id hregs
  have hws := us_le hok
  have hB := hsa.2.1
  have hS : X86WP.WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.1
  have hidx : opIdx ConLeche.Cached.NatBinOp.div = 6 := rfl
  xrun hk
  ·
    have h0 := eq0_toNat (by assumption : s.regs.rcx.toBitVec = 0#64)
    have hn2' : x.n2 = 0 := by rw [← hv2, h0, View.limbsAt_zero]; simp
    xcut (.lit false)
    · refine ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hargs, hacc, ⟨hW, hG⟩, by rw [hop]; rfl, ?_, by rw [hop]; rfl⟩
      rw [hop, hn2']
      show Sum.inl (x.n1 / 0) = Sum.inl 0
      rw [Nat.div_zero]
    · simp only [CutMem, NodeCells, StoreCells2, LimbCells, BoolCells, frameTop] at hm ⊢
      xsep hm
  ·
    exfalso
    have := setw_ne6 (by assumption : (BitVec.setWidth 32 s.regs.rbx.toBitVec == 6#32) = false)
    omega
  ·
    xcut (.dm .div (s.regs.rsi.toBitVec.toNat))
    · refine ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hop, Or.inl rfl, hbx, hargs, hacc, ⟨hW, hG⟩,
        ⟨i1, hp1, ⟨hik1, ht1⟩, hv1, hc1⟩, ⟨i2, hp2, ⟨hik2, ht2⟩, hv2, hc2⟩, rfl, by have := beq0_false (by assumption : (s.regs.rsi.toBitVec == 0#64) = false); dsimp only; omega, by have := beq0_false (by assumption : (s.regs.rcx.toBitVec == 0#64) = false); dsimp only; omega, hr9⟩
    · simp only [CutMem, NodeCells, StoreCells2, LimbCells, BoolCells, frameTop] at hm ⊢
      xsep hm
  ·
    xcut (.dm .div (1))
    · refine ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hop, Or.inl rfl, hbx, hargs, hacc, ⟨hW, hG⟩,
        ⟨i1, hp1, ⟨hik1, ht1⟩, hv1, hc1⟩, ⟨i2, hp2, ⟨hik2, ht2⟩, hv2, hc2⟩, rfl, by have := eq0_toNat (by assumption : s.regs.rsi.toBitVec = 0#64); dsimp only; omega, by have := beq0_false (by assumption : (s.regs.rcx.toBitVec == 0#64) = false); dsimp only; omega, hr9⟩
    · simp only [CutMem, NodeCells, StoreCells2, LimbCells, BoolCells, frameTop] at hm ⊢
      xsep hm
  ·
    xend
    exact b_exit ConLecheX86.Prove.Exit.GiveUp.decline h14 h15 hdf hkept hm
      (by repeat (first | exact Make.any_base | refine Make.any_step ?_))
  ·
    xcut (.dm .div (s.regs.rsi.toBitVec.toNat))
    · refine ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hop, Or.inl rfl, hbx, hargs, hacc, ⟨hW, hG⟩,
        ⟨i1, hp1, ⟨hik1, ht1⟩, hv1, hc1⟩, ⟨i2, hp2, ⟨hik2, ht2⟩, hv2, hc2⟩, rfl, by have := beq0_false (by assumption : (s.regs.rsi.toBitVec == 0#64) = false); dsimp only; omega, by have := ult2_false (by assumption : s.regs.rcx.toBitVec.ult 2#64 = false); dsimp only; omega, hr9⟩
    · simp only [CutMem, NodeCells, StoreCells2, LimbCells, BoolCells, frameTop] at hm ⊢
      xsep hm
  ·
    xcut (.dm .div (1))
    · refine ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hop, Or.inl rfl, hbx, hargs, hacc, ⟨hW, hG⟩,
        ⟨i1, hp1, ⟨hik1, ht1⟩, hv1, hc1⟩, ⟨i2, hp2, ⟨hik2, ht2⟩, hv2, hc2⟩, rfl, by have := eq0_toNat (by assumption : s.regs.rsi.toBitVec = 0#64); dsimp only; omega, by have := ult2_false (by assumption : s.regs.rcx.toBitVec.ult 2#64 = false); dsimp only; omega, hr9⟩
    · simp only [CutMem, NodeCells, StoreCells2, LimbCells, BoolCells, frameTop] at hm ⊢
      xsep hm

theorem r_mod {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 48 < 2 ^ 64)
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (pl : Bool) :
    (cuts dg x R ra t).Region (binopC.Outcome (dg + 48) x R ra t) (.op .mod pl) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hop, hbx, hargs, hacc, hW, hregs⟩ := hpre
  obtain ⟨⟨hok, hgen, hpay⟩, hlr, hbools, hn1, hn2, hl53⟩ := id hargs
  obtain ⟨hsa, hga, hwL⟩ := id hacc
  obtain ⟨hW, hG⟩ := id hW
  obtain ⟨⟨⟨i1, hp1, ⟨hik1, ht1⟩, hv1, hc1⟩, ⟨i2, hp2, ⟨hik2, ht2⟩, hv2, hc2⟩, -, -, hr9⟩, -⟩ := id hregs
  have hws := us_le hok
  have hB := hsa.2.1
  have hS : X86WP.WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.1
  have hidx : opIdx ConLeche.Cached.NatBinOp.mod = 7 := rfl
  xrun hk
  ·
    exfalso
    have h := congrArg BitVec.toNat (by assumption : BitVec.setWidth 32 s.regs.rbx.toBitVec = 6#32)
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
    omega
  ·
    have h0 := eq0_toNat (by assumption : s.regs.rcx.toBitVec = 0#64)
    have hn2' : x.n2 = 0 := by rw [← hv2, h0, View.limbsAt_zero]; simp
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
        (sepConj_mono_left (post_same hargs hop hn2' rfl)))) ?_
      simp only [MachineData.noMem, frameTop, BoolCells, LimbCells, CutMem, NodeCells] at hm ⊢
      rw [h14, h15] at hm
      xnormt
      xsep hm
  ·
    xcut (.dm .mod (s.regs.rsi.toBitVec.toNat))
    · refine ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hop, Or.inr rfl, hbx, hargs, hacc, ⟨hW, hG⟩,
        ⟨i1, hp1, ⟨hik1, ht1⟩, hv1, hc1⟩, ⟨i2, hp2, ⟨hik2, ht2⟩, hv2, hc2⟩, rfl, by have := beq0_false (by assumption : (s.regs.rsi.toBitVec == 0#64) = false); dsimp only; omega, by have := beq0_false (by assumption : (s.regs.rcx.toBitVec == 0#64) = false); dsimp only; omega, hr9⟩
    · simp only [CutMem, NodeCells, StoreCells2, LimbCells, BoolCells, frameTop] at hm ⊢
      xsep hm
  ·
    xcut (.dm .mod (1))
    · refine ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hop, Or.inr rfl, hbx, hargs, hacc, ⟨hW, hG⟩,
        ⟨i1, hp1, ⟨hik1, ht1⟩, hv1, hc1⟩, ⟨i2, hp2, ⟨hik2, ht2⟩, hv2, hc2⟩, rfl, by have := eq0_toNat (by assumption : s.regs.rsi.toBitVec = 0#64); dsimp only; omega, by have := beq0_false (by assumption : (s.regs.rcx.toBitVec == 0#64) = false); dsimp only; omega, hr9⟩
    · simp only [CutMem, NodeCells, StoreCells2, LimbCells, BoolCells, frameTop] at hm ⊢
      xsep hm
  ·
    xend
    exact b_exit ConLecheX86.Prove.Exit.GiveUp.decline h14 h15 hdf hkept hm
      (by repeat (first | exact Make.any_base | refine Make.any_step ?_))
  ·
    xcut (.dm .mod (s.regs.rsi.toBitVec.toNat))
    · refine ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hop, Or.inr rfl, hbx, hargs, hacc, ⟨hW, hG⟩,
        ⟨i1, hp1, ⟨hik1, ht1⟩, hv1, hc1⟩, ⟨i2, hp2, ⟨hik2, ht2⟩, hv2, hc2⟩, rfl, by have := beq0_false (by assumption : (s.regs.rsi.toBitVec == 0#64) = false); dsimp only; omega, by have := ult2_false (by assumption : s.regs.rcx.toBitVec.ult 2#64 = false); dsimp only; omega, hr9⟩
    · simp only [CutMem, NodeCells, StoreCells2, LimbCells, BoolCells, frameTop] at hm ⊢
      xsep hm
  ·
    xcut (.dm .mod (1))
    · refine ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hop, Or.inr rfl, hbx, hargs, hacc, ⟨hW, hG⟩,
        ⟨i1, hp1, ⟨hik1, ht1⟩, hv1, hc1⟩, ⟨i2, hp2, ⟨hik2, ht2⟩, hv2, hc2⟩, rfl, by have := eq0_toNat (by assumption : s.regs.rsi.toBitVec = 0#64); dsimp only; omega, by have := ult2_false (by assumption : s.regs.rcx.toBitVec.ult 2#64 = false); dsimp only; omega, hr9⟩
    · simp only [CutMem, NodeCells, StoreCells2, LimbCells, BoolCells, frameTop] at hm ⊢
      xsep hm

theorem r_dm {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 48 < 2 ^ 64)
    (hdiv : natDivC.Meets dg (Kraken.Labels.label! "nat_divmod")) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (o : ConLeche.Cached.NatBinOp) (mm : Nat) :
    (cuts dg x R ra t).Region (binopC.Outcome (dg + 48) x R ra t) (.dm o mm) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hop, ho, hbx, hargs, hacc, hW, hregs⟩ := hpre
  obtain ⟨⟨hok, hgen, hpay⟩, hlr, hbools, hn1, hn2, hl53⟩ := id hargs
  obtain ⟨hsa, hga, hwL⟩ := id hacc
  obtain ⟨hW, hG⟩ := id hW
  obtain ⟨⟨i1, hp1, ⟨hik1, ht1⟩, hv1, hc1⟩, ⟨i2, hp2, ⟨hik2, ht2⟩, hv2, hc2⟩, h12, hm1, hk2, hr9⟩ := id hregs
  have hws := us_le hok
  have hB := hsa.2.1
  have hS : X86WP.WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.1
  have hk1 := slice_len hik1
  have hk2' := slice_len hik2
  simp only [CutMem, NodeCells, LimbCells]
  xrun hk
  · have hle := ult_false_le (by assumption :
      s.regs.r9.toBitVec.ult (s.regs.r12.toBitVec + s.regs.rcx.toBitVec + 1#64) = false)
    rw [hr9] at hle
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hle
    have hfit : mm + s.regs.rcx.toBitVec.toNat + 1 ≤ x.lsp.length := by omega
    rw [lsp_split x.L x.lsp mm (by omega)]
    xcallH (divA_meets hdiv) with (⟨t.regs.r15.toBitVec, x.img.us, i1, s.regs.rsi.toBitVec.toNat, i2,
      s.regs.rcx.toBitVec.toNat, (x.L, x.L + BitVec.ofNat 64 (8 * mm), x.lsp.take mm, x.lsp.drop mm), ⟨by omega, by omega⟩⟩ : A2 DvZ)
    case hd => omega
    case hmem =>
      simp only [divAC, arenaC, lendC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, StoreCells2]
      rw [h15]
      xnormt
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      simp only [divAC, arenaC, lendC, pullC, divMk, natDivC, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      refine ⟨hp1, ofNat_slice_len hik1, hp2, ofNat_slice_len hik2, trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hc1, hc2⟩
      · exact addr8 h12
      all_goals (simp only [A2.a, A2.b, View.limbsAt_length, List.length_take, List.length_drop]; omega)
    case hend => intro _ _ _ h; exact h.elim
    case hacc =>
      simp only [divAC, arenaC, lendC, pullC, divMk, natDivC, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      refine ⟨slice_rd hB hik1 hws, slice_rd hB hik2 hws, hwL.within ?_, hwL.within ?_⟩
      · simp only [BitVec.sub_self, BitVec.toNat_zero, List.length_take]; omega
      · rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; simp only [List.length_drop]; omega
    case hstk => exact ⟨X86WP.RdOK.of_wr hG, hG⟩
    case hret =>
      intro s1 _
      simp only [divAC, arenaC, lendC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine wpS_open fun w hw => ?_
      obtain ⟨hw1, hw2, hlq, hlr, hvq, hvr, hcq, hcr, -, -⟩ := hw
      simp only [divMk, afterCall, A2.a, A2.b, List.length_take, List.length_drop] at hw1 hw2 hlq hlr hvq hvr hcq hcr
      rw [hv1, hv2] at hvq hvr
      have hlen : (w.1 ++ w.2).length = x.lsp.length := by rw [List.length_append]; omega
      have hw1m : w.1.length = mm := by omega
      xrun hk
      ·
        have hne := setw_ne6 (by assumption : (BitVec.setWidth 32 s.regs.rbx.toBitVec == 6#32) = false)
        have ho' : o = .mod := by
          rcases ho with rfl | rfl
          · exfalso; have : opIdx ConLeche.Cached.NatBinOp.div = 6 := rfl; omega
          · rfl
        subst ho'
        have hn2z : x.n2 ≠ 0 := by
          have hne : View.limbsAt x.img.us i2 s.regs.rcx.toBitVec.toNat ≠ [] := by
            intro h
            have := congrArg List.length h
            rw [View.limbsAt_length, List.length_nil] at this
            omega
          have := natOfWords_ge_of_canonical _ hc2 hne
          rw [hv2] at this
          have := Nat.two_pow_pos (64 * ((View.limbsAt x.img.us i2 s.regs.rcx.toBitVec.toNat).length - 1))
          omega
        xcut (.make (x.n1 % x.n2) (w.1 ++ w.2))
        · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept⟩, hargs, hacc, ⟨hW, hG⟩, ⟨?_, ?_, ?_⟩, ?_, hlen, mm, ?_, ?_, ?_, ?_⟩
          · rw [hop]; rfl
          · rw [hop]; rfl
          · rw [hop]; rfl
          · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hn2z
            rw [hop, hn]; rfl
          · exact addr8 h12
          · omega
          · rw [show mm = w.1.length from hw1m.symm, List.drop_left]; exact hvr
          · rw [show mm = w.1.length from hw1m.symm, List.drop_left]; exact hcr
        · simp only [CutMem, TailCells, StoreCells2, LimbCells, BoolCells, frameTop] at hm ⊢
          rw [← h15] at hm
          rw [WordArrays.pointsToWords64_append, hw1m, hlen]
          xsep hm
      ·
        have h6 := congrArg BitVec.toNat (by assumption : BitVec.setWidth 32 s.regs.rbx.toBitVec = 6#32)
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h6
        have ho' : o = .div := by
          rcases ho with rfl | rfl
          · rfl
          · exfalso; have : opIdx ConLeche.Cached.NatBinOp.mod = 7 := rfl; omega
        subst ho'
        xcut (.make (x.n1 / x.n2) (w.1 ++ w.2))
        · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept⟩, hargs, hacc, ⟨hW, hG⟩, ⟨?_, ?_, ?_⟩, ?_, hlen, 0, ?_, ?_, ?_, ?_⟩
          · rw [hop]; rfl
          · rw [hop]; rfl
          · rw [hop]; rfl
          · rw [hop]; rfl
          · simp
          · omega
          · rw [List.drop_zero, List.take_append_of_le_length (by omega)]; exact hvq
          · rw [List.drop_zero, List.take_append_of_le_length (by omega)]; exact hcq
        · simp only [CutMem, TailCells, StoreCells2, LimbCells, BoolCells, frameTop] at hm ⊢
          rw [← h15] at hm
          rw [WordArrays.pointsToWords64_append, hw1m, hlen]
          xsep hm
  · xend
    exact b_exit ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 hdf hkept hm
      (by repeat (first | exact Make.any_base | refine Make.any_step ?_))

end ConLecheX86.F2.Prove.Nat.Big
