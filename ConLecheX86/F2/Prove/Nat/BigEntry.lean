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

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 48 < 2 ^ 64)
    (hview : View.viewC.Meets dg (Kraken.Labels.label! "nat_view")) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts dg x R ra t).Region (binopC.Outcome (dg + 48) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, hW⟩ := hpre
  obtain ⟨⟨hok, hgen, hpay⟩, hlr, hbools, hdi, hsi, hdx, hn1, hn2, hl53⟩ := id hargs
  obtain ⟨hsa, hga, hwL⟩ := id hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have hS : X86WP.WrOK s.regs.r14.toBitVec 4096 := hsa.1
  have hF := frame_of_entry hdg hW
  obtain ⟨hFW, hG⟩ := id hF
  have hsi' : s.regs.rsi.toBitVec = BitVec.ofNat 64 x.h1 := by
    rw [← hsi, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  xrun hk
  xcallH hview with (⟨x.st, x.img, x.h1, x.n1⟩ : View.Args)
  case hd => omega
  case hmem =>
    simp only [View.viewC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, binopC, NodeCells]
    rw [h14, h15]
    xnormt
    xent
  case hal => bv_omega
  case hdf => exact hdf
  case hargs =>
    simp only [View.viewC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hok, hpay, hn1, hsi⟩
  case hend => intro _ _ _ h; exact h.elim
  case hacc =>
    simp only [View.viewC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact hsa
  case hstk => exact ⟨X86WP.RdOK.of_wr hG, hG⟩
  case hret =>
    intro s1 _
    simp only [View.viewC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine wpS_pure0 fun hv1 => ?_
    xrun hk
    xcallH hview with (⟨x.st, x.img, x.h2, x.n2⟩ : View.Args)
    case hd => omega
    case hmem =>
      simp only [View.viewC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xnormt
      xent
    case hal => bv_omega
    case hdf => rfl
    case hargs =>
      simp only [View.viewC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, afterCall]
      exact ⟨hok, hpay, hn2, hdx⟩
    case hend => intro _ _ _ h; exact h.elim
    case hacc =>
      simp only [View.viewC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, afterCall]
      exact hsa
    case hstk => exact ⟨X86WP.RdOK.of_wr hG, hG⟩
    case hret =>
      intro s2 _
      simp only [View.viewC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine wpS_pure0 fun hv2 => ?_
      simp only [LimbCells]
      rw [← h14]
      xrun hk
      · have hidx : opIdx x.op = 0 := by
          have h := congrArg BitVec.toNat (by assumption : BitVec.setWidth 32 s.regs.rdi.toBitVec = 0#32)
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
          have := opIdx_lt x.op
          omega
        have hop : x.op = .add := opIdx_inj (hidx.trans rfl)
        xcut (.op .add)
        · exact ⟨⟨by rw [← hsp]; bv_omega, by bv_omega, h14, h15, rfl, hkept⟩, hop,
            by have := opIdx_lt x.op; simp only [BitVec.toNat_setWidth]; rw [← hop]; omega,
            ⟨⟨hok, hgen, hpay⟩, hlr, hbools, hn1, hn2, hl53⟩, ⟨by rw [← h14, ← h15]; exact hsa, hga, hwL⟩, hF,
            ⟨by rw [← h15]; exact hv1, by rw [← h15]; exact hv2, rfl, rfl, rfl, rfl, rfl⟩⟩
        · simp only [CutMem, frameTop, NodeCells, binopC, MachineData.noMem, LimbCells] at hm ⊢
          rw [hbx, hbp, h12, h13, hsi', Nat.sub_self, memRegion_zero, SepProp.emp_sepConj] at hm
          xnormt
          xsep hm
      · have hidx : opIdx x.op = 1 := by
          have h := congrArg BitVec.toNat (by assumption : BitVec.setWidth 32 s.regs.rdi.toBitVec = 1#32)
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
          have := opIdx_lt x.op
          omega
        have hop : x.op = .sub := opIdx_inj (hidx.trans rfl)
        xcut (.op .sub)
        · exact ⟨⟨by rw [← hsp]; bv_omega, by bv_omega, h14, h15, rfl, hkept⟩, hop,
            by have := opIdx_lt x.op; simp only [BitVec.toNat_setWidth]; rw [← hop]; omega,
            ⟨⟨hok, hgen, hpay⟩, hlr, hbools, hn1, hn2, hl53⟩, ⟨by rw [← h14, ← h15]; exact hsa, hga, hwL⟩, hF,
            ⟨by rw [← h15]; exact hv1, by rw [← h15]; exact hv2, rfl, rfl, rfl, rfl, rfl⟩⟩
        · simp only [CutMem, frameTop, NodeCells, binopC, MachineData.noMem, LimbCells] at hm ⊢
          rw [hbx, hbp, h12, h13, hsi', Nat.sub_self, memRegion_zero, SepProp.emp_sepConj] at hm
          xnormt
          xsep hm
      · have hidx : opIdx x.op = 2 := by
          have h := congrArg BitVec.toNat (by assumption : BitVec.setWidth 32 s.regs.rdi.toBitVec = 2#32)
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
          have := opIdx_lt x.op
          omega
        have hop : x.op = .mul := opIdx_inj (hidx.trans rfl)
        xcut (.op .mul)
        · exact ⟨⟨by rw [← hsp]; bv_omega, by bv_omega, h14, h15, rfl, hkept⟩, hop,
            by have := opIdx_lt x.op; simp only [BitVec.toNat_setWidth]; rw [← hop]; omega,
            ⟨⟨hok, hgen, hpay⟩, hlr, hbools, hn1, hn2, hl53⟩, ⟨by rw [← h14, ← h15]; exact hsa, hga, hwL⟩, hF,
            ⟨by rw [← h15]; exact hv1, by rw [← h15]; exact hv2, rfl, rfl, rfl, rfl, rfl⟩⟩
        · simp only [CutMem, frameTop, NodeCells, binopC, MachineData.noMem, LimbCells] at hm ⊢
          rw [hbx, hbp, h12, h13, hsi', Nat.sub_self, memRegion_zero, SepProp.emp_sepConj] at hm
          xnormt
          xsep hm
      · have hidx : opIdx x.op = 3 := by
          have h := congrArg BitVec.toNat (by assumption : BitVec.setWidth 32 s.regs.rdi.toBitVec = 3#32)
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
          have := opIdx_lt x.op
          omega
        have hop : x.op = .pow := opIdx_inj (hidx.trans rfl)
        xcut (.op .pow)
        · exact ⟨⟨by rw [← hsp]; bv_omega, by bv_omega, h14, h15, rfl, hkept⟩, hop,
            by have := opIdx_lt x.op; simp only [BitVec.toNat_setWidth]; rw [← hop]; omega,
            ⟨⟨hok, hgen, hpay⟩, hlr, hbools, hn1, hn2, hl53⟩, ⟨by rw [← h14, ← h15]; exact hsa, hga, hwL⟩, hF,
            ⟨by rw [← h15]; exact hv1, by rw [← h15]; exact hv2, rfl, rfl, rfl, rfl, rfl⟩⟩
        · simp only [CutMem, frameTop, NodeCells, binopC, MachineData.noMem, LimbCells] at hm ⊢
          rw [hbx, hbp, h12, h13, hsi', Nat.sub_self, memRegion_zero, SepProp.emp_sepConj] at hm
          xnormt
          xsep hm
      · have hidx : opIdx x.op = 4 := by
          have h := congrArg BitVec.toNat (by assumption : BitVec.setWidth 32 s.regs.rdi.toBitVec = 4#32)
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
          have := opIdx_lt x.op
          omega
        have hop : x.op = .beq := opIdx_inj (hidx.trans rfl)
        xcut (.op .beq)
        · exact ⟨⟨by rw [← hsp]; bv_omega, by bv_omega, h14, h15, rfl, hkept⟩, hop,
            by have := opIdx_lt x.op; simp only [BitVec.toNat_setWidth]; rw [← hop]; omega,
            ⟨⟨hok, hgen, hpay⟩, hlr, hbools, hn1, hn2, hl53⟩, ⟨by rw [← h14, ← h15]; exact hsa, hga, hwL⟩, hF,
            ⟨by rw [← h15]; exact hv1, by rw [← h15]; exact hv2, rfl, rfl, rfl, rfl, rfl⟩⟩
        · simp only [CutMem, frameTop, NodeCells, binopC, MachineData.noMem, LimbCells] at hm ⊢
          rw [hbx, hbp, h12, h13, hsi', Nat.sub_self, memRegion_zero, SepProp.emp_sepConj] at hm
          xnormt
          xsep hm
      · have hidx : opIdx x.op = 5 := by
          have h := congrArg BitVec.toNat (by assumption : BitVec.setWidth 32 s.regs.rdi.toBitVec = 5#32)
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
          have := opIdx_lt x.op
          omega
        have hop : x.op = .ble := opIdx_inj (hidx.trans rfl)
        xcut (.op .ble)
        · exact ⟨⟨by rw [← hsp]; bv_omega, by bv_omega, h14, h15, rfl, hkept⟩, hop,
            by have := opIdx_lt x.op; simp only [BitVec.toNat_setWidth]; rw [← hop]; omega,
            ⟨⟨hok, hgen, hpay⟩, hlr, hbools, hn1, hn2, hl53⟩, ⟨by rw [← h14, ← h15]; exact hsa, hga, hwL⟩, hF,
            ⟨by rw [← h15]; exact hv1, by rw [← h15]; exact hv2, rfl, rfl, rfl, rfl, rfl⟩⟩
        · simp only [CutMem, frameTop, NodeCells, binopC, MachineData.noMem, LimbCells] at hm ⊢
          rw [hbx, hbp, h12, h13, hsi', Nat.sub_self, memRegion_zero, SepProp.emp_sepConj] at hm
          xnormt
          xsep hm
      · have hidx : opIdx x.op = 6 := by
          have h := congrArg BitVec.toNat (by assumption : BitVec.setWidth 32 s.regs.rdi.toBitVec = 6#32)
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
          have := opIdx_lt x.op
          omega
        have hop : x.op = .div := opIdx_inj (hidx.trans rfl)
        xcut (.op .div)
        · exact ⟨⟨by rw [← hsp]; bv_omega, by bv_omega, h14, h15, rfl, hkept⟩, hop,
            by have := opIdx_lt x.op; simp only [BitVec.toNat_setWidth]; rw [← hop]; omega,
            ⟨⟨hok, hgen, hpay⟩, hlr, hbools, hn1, hn2, hl53⟩, ⟨by rw [← h14, ← h15]; exact hsa, hga, hwL⟩, hF,
            ⟨by rw [← h15]; exact hv1, by rw [← h15]; exact hv2, rfl, rfl, rfl, rfl, rfl⟩⟩
        · simp only [CutMem, frameTop, NodeCells, binopC, MachineData.noMem, LimbCells] at hm ⊢
          rw [hbx, hbp, h12, h13, hsi', Nat.sub_self, memRegion_zero, SepProp.emp_sepConj] at hm
          xnormt
          xsep hm
      · have hidx : opIdx x.op = 7 := by
          have h := congrArg BitVec.toNat (by assumption : BitVec.setWidth 32 s.regs.rdi.toBitVec = 7#32)
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
          have := opIdx_lt x.op
          omega
        have hop : x.op = .mod := opIdx_inj (hidx.trans rfl)
        xcut (.op .mod)
        · exact ⟨⟨by rw [← hsp]; bv_omega, by bv_omega, h14, h15, rfl, hkept⟩, hop,
            by have := opIdx_lt x.op; simp only [BitVec.toNat_setWidth]; rw [← hop]; omega,
            ⟨⟨hok, hgen, hpay⟩, hlr, hbools, hn1, hn2, hl53⟩, ⟨by rw [← h14, ← h15]; exact hsa, hga, hwL⟩, hF,
            ⟨by rw [← h15]; exact hv1, by rw [← h15]; exact hv2, rfl, rfl, rfl, rfl, rfl⟩⟩
        · simp only [CutMem, frameTop, NodeCells, binopC, MachineData.noMem, LimbCells] at hm ⊢
          rw [hbx, hbp, h12, h13, hsi', Nat.sub_self, memRegion_zero, SepProp.emp_sepConj] at hm
          xnormt
          xsep hm
      · have hidx : opIdx x.op = 8 := by
          have h := congrArg BitVec.toNat (by assumption : BitVec.setWidth 32 s.regs.rdi.toBitVec = 8#32)
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
          have := opIdx_lt x.op
          omega
        have hop : x.op = .gcd := opIdx_inj (hidx.trans rfl)
        xcut (.op .gcd)
        · exact ⟨⟨by rw [← hsp]; bv_omega, by bv_omega, h14, h15, rfl, hkept⟩, hop,
            by have := opIdx_lt x.op; simp only [BitVec.toNat_setWidth]; rw [← hop]; omega,
            ⟨⟨hok, hgen, hpay⟩, hlr, hbools, hn1, hn2, hl53⟩, ⟨by rw [← h14, ← h15]; exact hsa, hga, hwL⟩, hF,
            ⟨by rw [← h15]; exact hv1, by rw [← h15]; exact hv2, rfl, rfl, rfl, rfl, rfl⟩⟩
        · simp only [CutMem, frameTop, NodeCells, binopC, MachineData.noMem, LimbCells] at hm ⊢
          rw [hbx, hbp, h12, h13, hsi', Nat.sub_self, memRegion_zero, SepProp.emp_sepConj] at hm
          xnormt
          xsep hm
      · have hidx : opIdx x.op = 9 := by
          have h := congrArg BitVec.toNat (by assumption : BitVec.setWidth 32 s.regs.rdi.toBitVec = 9#32)
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
          have := opIdx_lt x.op
          omega
        have hop : x.op = .land := opIdx_inj (hidx.trans rfl)
        xcut (.op .land)
        · exact ⟨⟨by rw [← hsp]; bv_omega, by bv_omega, h14, h15, rfl, hkept⟩, hop,
            by have := opIdx_lt x.op; simp only [BitVec.toNat_setWidth]; rw [← hop]; omega,
            ⟨⟨hok, hgen, hpay⟩, hlr, hbools, hn1, hn2, hl53⟩, ⟨by rw [← h14, ← h15]; exact hsa, hga, hwL⟩, hF,
            ⟨by rw [← h15]; exact hv1, by rw [← h15]; exact hv2, rfl, rfl, rfl, rfl, rfl⟩⟩
        · simp only [CutMem, frameTop, NodeCells, binopC, MachineData.noMem, LimbCells] at hm ⊢
          rw [hbx, hbp, h12, h13, hsi', Nat.sub_self, memRegion_zero, SepProp.emp_sepConj] at hm
          xnormt
          xsep hm
      · have hidx : opIdx x.op = 10 := by
          have h := congrArg BitVec.toNat (by assumption : BitVec.setWidth 32 s.regs.rdi.toBitVec = 10#32)
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
          have := opIdx_lt x.op
          omega
        have hop : x.op = .lor := opIdx_inj (hidx.trans rfl)
        xcut (.op .lor)
        · exact ⟨⟨by rw [← hsp]; bv_omega, by bv_omega, h14, h15, rfl, hkept⟩, hop,
            by have := opIdx_lt x.op; simp only [BitVec.toNat_setWidth]; rw [← hop]; omega,
            ⟨⟨hok, hgen, hpay⟩, hlr, hbools, hn1, hn2, hl53⟩, ⟨by rw [← h14, ← h15]; exact hsa, hga, hwL⟩, hF,
            ⟨by rw [← h15]; exact hv1, by rw [← h15]; exact hv2, rfl, rfl, rfl, rfl, rfl⟩⟩
        · simp only [CutMem, frameTop, NodeCells, binopC, MachineData.noMem, LimbCells] at hm ⊢
          rw [hbx, hbp, h12, h13, hsi', Nat.sub_self, memRegion_zero, SepProp.emp_sepConj] at hm
          xnormt
          xsep hm
      · have hidx : opIdx x.op = 11 := by
          have h := congrArg BitVec.toNat (by assumption : BitVec.setWidth 32 s.regs.rdi.toBitVec = 11#32)
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
          have := opIdx_lt x.op
          omega
        have hop : x.op = .xor := opIdx_inj (hidx.trans rfl)
        xcut (.op .xor)
        · exact ⟨⟨by rw [← hsp]; bv_omega, by bv_omega, h14, h15, rfl, hkept⟩, hop,
            by have := opIdx_lt x.op; simp only [BitVec.toNat_setWidth]; rw [← hop]; omega,
            ⟨⟨hok, hgen, hpay⟩, hlr, hbools, hn1, hn2, hl53⟩, ⟨by rw [← h14, ← h15]; exact hsa, hga, hwL⟩, hF,
            ⟨by rw [← h15]; exact hv1, by rw [← h15]; exact hv2, rfl, rfl, rfl, rfl, rfl⟩⟩
        · simp only [CutMem, frameTop, NodeCells, binopC, MachineData.noMem, LimbCells] at hm ⊢
          rw [hbx, hbp, h12, h13, hsi', Nat.sub_self, memRegion_zero, SepProp.emp_sepConj] at hm
          xnormt
          xsep hm
      · have hidx : opIdx x.op = 12 := by
          have h := congrArg BitVec.toNat (by assumption : BitVec.setWidth 32 s.regs.rdi.toBitVec = 12#32)
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
          have := opIdx_lt x.op
          omega
        have hop : x.op = .shiftLeft := opIdx_inj (hidx.trans rfl)
        xcut (.op .shiftLeft)
        · exact ⟨⟨by rw [← hsp]; bv_omega, by bv_omega, h14, h15, rfl, hkept⟩, hop,
            by have := opIdx_lt x.op; simp only [BitVec.toNat_setWidth]; rw [← hop]; omega,
            ⟨⟨hok, hgen, hpay⟩, hlr, hbools, hn1, hn2, hl53⟩, ⟨by rw [← h14, ← h15]; exact hsa, hga, hwL⟩, hF,
            ⟨by rw [← h15]; exact hv1, by rw [← h15]; exact hv2, rfl, rfl, rfl, rfl, rfl⟩⟩
        · simp only [CutMem, frameTop, NodeCells, binopC, MachineData.noMem, LimbCells] at hm ⊢
          rw [hbx, hbp, h12, h13, hsi', Nat.sub_self, memRegion_zero, SepProp.emp_sepConj] at hm
          xnormt
          xsep hm
      · have hne : ∀ N : Nat, (BitVec.setWidth 32 s.regs.rdi.toBitVec == BitVec.ofNat 32 N) = false →
            opIdx x.op ≠ N := by
          intro N h e
          have hlt := opIdx_lt x.op
          have heq : BitVec.setWidth 32 s.regs.rdi.toBitVec = BitVec.ofNat 32 N := by
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
          rw [heq, beq_self_eq_true] at h
          exact Bool.noConfusion h
        have n0 := hne 0 (by assumption)
        have n1 := hne 1 (by assumption)
        have n2 := hne 2 (by assumption)
        have n3 := hne 3 (by assumption)
        have n4 := hne 4 (by assumption)
        have n5 := hne 5 (by assumption)
        have n6 := hne 6 (by assumption)
        have n7 := hne 7 (by assumption)
        have n8 := hne 8 (by assumption)
        have n9 := hne 9 (by assumption)
        have n10 := hne 10 (by assumption)
        have n11 := hne 11 (by assumption)
        have n12 := hne 12 (by assumption)
        have hidx : opIdx x.op = 13 := by
          have := opIdx_lt x.op
          omega
        have hop : x.op = .shiftRight := opIdx_inj (hidx.trans rfl)
        xcut (.op .shiftRight)
        · exact ⟨⟨by rw [← hsp]; bv_omega, by bv_omega, h14, h15, rfl, hkept⟩, hop,
            by have := opIdx_lt x.op; simp only [BitVec.toNat_setWidth]; rw [← hop]; omega,
            ⟨⟨hok, hgen, hpay⟩, hlr, hbools, hn1, hn2, hl53⟩, ⟨by rw [← h14, ← h15]; exact hsa, hga, hwL⟩, hF,
            ⟨by rw [← h15]; exact hv1, by rw [← h15]; exact hv2, rfl, rfl, rfl, rfl, rfl⟩⟩
        · simp only [CutMem, frameTop, NodeCells, binopC, MachineData.noMem, LimbCells] at hm ⊢
          rw [hbx, hbp, h12, h13, hsi', Nat.sub_self, memRegion_zero, SepProp.emp_sepConj] at hm
          xnormt
          xsep hm

end ConLecheX86.F2.Prove.Nat.Big
