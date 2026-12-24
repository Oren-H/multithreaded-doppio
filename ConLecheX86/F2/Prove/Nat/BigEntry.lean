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
open ConLecheX86.F2.Prove.Store.BigPlace (limb0 place_l room_l)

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
  case hd => lia
  case hmem =>
    simp only [View.viewC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, binopC, NodeCells]
    rw [h14, h15]
    xnormt
    xent
  case hal => ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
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
    case hd => lia
    case hmem =>
      simp only [View.viewC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xnormt
      xent
    case hal => ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => rfl
    case hargs =>
      simp only [View.viewC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hok, hpay, hn2, hdx⟩
    case hend => intro _ _ _ h; exact h.elim
    case hacc =>
      simp only [View.viewC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact hsa
    case hstk => exact ⟨X86WP.RdOK.of_wr hG, hG⟩
    case hret =>
      intro s2 _
      simp only [View.viewC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine wpS_pure0 fun hv2 => ?_
      simp only [LimbCells, StoreCells2]
      rw [← h14]
      have hcap := hok.wf2.cap_le
      have htop := hok.wf2.top_le
      have hit := hok.top
      have hlim : x.img.limit = x.img.us.length := by rw [hok.limit, hok.arena.len]
      have hpl := place_l (top := x.img.top) (by lia)
      xrun hk
      ·
        xcut (.atL false)
        · exact ⟨⟨by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), h14, h15, rfl, hkept⟩,
            by have := opIdx_lt x.op; simp only [BitVec.toNat_setWidth]; lia,
            ⟨⟨hok, hgen, hpay⟩, hlr, hbools, hn1, hn2, hl53⟩, ⟨by rw [← h14, ← h15]; exact hsa, hga, hwL⟩, hF,
            ⟨by rw [← h15]; exact hv1, by rw [← h15]; exact hv2, RoomP.no x, rfl, rfl⟩⟩
        · simp only [CutMem, frameTop, NodeCells, LimbCells, StoreCells2] at hm ⊢
          rw [hbx, hbp, h12, h13, hsi', Nat.sub_self, memRegion_zero, SepProp.emp_sepConj] at hm
          xnormt
          xsep hm
      ·
        have hr := (by assumption : BitVec.ult (BitVec.ofNat 64 x.img.limit) _ = false)
        rw [hpl] at hr
        have hus := us_le hok
        have hroom := room_l (by lia) (by lia) hl53 hr
        xcut (.atL true)
        · refine ⟨⟨by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), h14, h15, rfl, hkept⟩,
            by have := opIdx_lt x.op; simp only [BitVec.toNat_setWidth]; lia,
            ⟨⟨hok, hgen, hpay⟩, hlr, hbools, hn1, hn2, hl53⟩, ⟨by rw [← h14, ← h15]; exact hsa, hga, hwL⟩, hF,
            ⟨by rw [← h15]; exact hv1, by rw [← h15]; exact hv2, fun _ => by rw [← hlim]; exact hroom, ?_, rfl⟩⟩
          show s.regs.r15.toBitVec + _ * 4#64 = t.regs.r15.toBitVec + _
          rw [hpl, h15, View.unit_addr]
          rfl
        · simp only [CutMem, frameTop, NodeCells, LimbCells, StoreCells2] at hm ⊢
          rw [hbx, hbp, h12, h13, hsi', Nat.sub_self, memRegion_zero, SepProp.emp_sepConj] at hm
          xnormt
          xsep hm

/-- The low half of `rbx` is the literal `N`: the operation's number is `N`. -/
theorem idx_of_eq {w : BitVec 64} {o : ConLeche.Cached.NatBinOp} {N : Nat} (hN : N < 14) (hw : w.toNat = opIdx o)
    (h : BitVec.setWidth 32 w = BitVec.ofNat 32 N) : opIdx o = N := by
  have h := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
  have := opIdx_lt o
  lia

/-- It is not: the operation's number is another. -/
theorem idx_of_ne {w : BitVec 64} {o : ConLeche.Cached.NatBinOp} {N : Nat} (hw : w.toNat = opIdx o)
    (h : (BitVec.setWidth 32 w == BitVec.ofNat 32 N) = false) : opIdx o ≠ N := by
  intro e
  have heq : BitVec.setWidth 32 w = BitVec.ofNat 32 N := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
  rw [heq, beq_self_eq_true] at h
  exact Bool.noConfusion h

/-- The jump on the operation: each arm is its operation's cut, with the registers and the cells as they are. -/
theorem r_atL {k : Nat} (hk : XInfixAt code k) (dg : Nat) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (pl : Bool) :
    (cuts dg x R ra t).Region (binopC.Outcome (dg + 48) x R ra t) (.atL pl) := by
  xenter hk
  obtain ⟨hfr, hbx, hargs, hacc, hW, hregs⟩ := hpre
  xrun hk
  · have hop : x.op = .add := opIdx_inj ((idx_of_eq (N := 0) (by decide) hbx (by assumption)).trans rfl)
    xcut (.op .add pl)
    · exact ⟨hfr, hop, by rw [hbx, hop], hargs, hacc, hW, hregs, hregs.2.2.2.1⟩
    · exact hm
  · have hop : x.op = .sub := opIdx_inj ((idx_of_eq (N := 1) (by decide) hbx (by assumption)).trans rfl)
    xcut (.op .sub pl)
    · exact ⟨hfr, hop, by rw [hbx, hop], hargs, hacc, hW, hregs, hregs.2.2.2.1⟩
    · exact hm
  · have hop : x.op = .mul := opIdx_inj ((idx_of_eq (N := 2) (by decide) hbx (by assumption)).trans rfl)
    xcut (.op .mul pl)
    · exact ⟨hfr, hop, by rw [hbx, hop], hargs, hacc, hW, hregs, hregs.2.2.2.1⟩
    · exact hm
  · have hop : x.op = .pow := opIdx_inj ((idx_of_eq (N := 3) (by decide) hbx (by assumption)).trans rfl)
    xcut (.op .pow pl)
    · exact ⟨hfr, hop, by rw [hbx, hop], hargs, hacc, hW, hregs, hregs.2.2.2.1⟩
    · exact hm
  · have hop : x.op = .beq := opIdx_inj ((idx_of_eq (N := 4) (by decide) hbx (by assumption)).trans rfl)
    xcut (.op .beq pl)
    · exact ⟨hfr, hop, by rw [hbx, hop], hargs, hacc, hW, hregs, hregs.2.2.2.1⟩
    · exact hm
  · have hop : x.op = .ble := opIdx_inj ((idx_of_eq (N := 5) (by decide) hbx (by assumption)).trans rfl)
    xcut (.op .ble pl)
    · exact ⟨hfr, hop, by rw [hbx, hop], hargs, hacc, hW, hregs, hregs.2.2.2.1⟩
    · exact hm
  · have hop : x.op = .div := opIdx_inj ((idx_of_eq (N := 6) (by decide) hbx (by assumption)).trans rfl)
    xcut (.op .div pl)
    · exact ⟨hfr, hop, by rw [hbx, hop], hargs, hacc, hW, hregs, hregs.2.2.2.1⟩
    · exact hm
  · have hop : x.op = .mod := opIdx_inj ((idx_of_eq (N := 7) (by decide) hbx (by assumption)).trans rfl)
    xcut (.op .mod pl)
    · exact ⟨hfr, hop, by rw [hbx, hop], hargs, hacc, hW, hregs, hregs.2.2.2.1⟩
    · exact hm
  · have hop : x.op = .gcd := opIdx_inj ((idx_of_eq (N := 8) (by decide) hbx (by assumption)).trans rfl)
    xcut (.op .gcd pl)
    · exact ⟨hfr, hop, by rw [hbx, hop], hargs, hacc, hW, hregs, hregs.2.2.2.1⟩
    · exact hm
  · have hop : x.op = .land := opIdx_inj ((idx_of_eq (N := 9) (by decide) hbx (by assumption)).trans rfl)
    xcut (.op .land pl)
    · exact ⟨hfr, hop, by rw [hbx, hop], hargs, hacc, hW, hregs, hregs.2.2.2.1⟩
    · exact hm
  · have hop : x.op = .lor := opIdx_inj ((idx_of_eq (N := 10) (by decide) hbx (by assumption)).trans rfl)
    xcut (.op .lor pl)
    · exact ⟨hfr, hop, by rw [hbx, hop], hargs, hacc, hW, hregs, hregs.2.2.2.1⟩
    · exact hm
  · have hop : x.op = .xor := opIdx_inj ((idx_of_eq (N := 11) (by decide) hbx (by assumption)).trans rfl)
    xcut (.op .xor pl)
    · exact ⟨hfr, hop, by rw [hbx, hop], hargs, hacc, hW, hregs, hregs.2.2.2.1⟩
    · exact hm
  · have hop : x.op = .shiftLeft := opIdx_inj ((idx_of_eq (N := 12) (by decide) hbx (by assumption)).trans rfl)
    xcut (.op .shiftLeft pl)
    · exact ⟨hfr, hop, by rw [hbx, hop], hargs, hacc, hW, hregs, hregs.2.2.2.1⟩
    · exact hm
  ·
    have n0 := idx_of_ne (N := 0) hbx (by assumption)
    have n1 := idx_of_ne (N := 1) hbx (by assumption)
    have n2 := idx_of_ne (N := 2) hbx (by assumption)
    have n3 := idx_of_ne (N := 3) hbx (by assumption)
    have n4 := idx_of_ne (N := 4) hbx (by assumption)
    have n5 := idx_of_ne (N := 5) hbx (by assumption)
    have n6 := idx_of_ne (N := 6) hbx (by assumption)
    have n7 := idx_of_ne (N := 7) hbx (by assumption)
    have n8 := idx_of_ne (N := 8) hbx (by assumption)
    have n9 := idx_of_ne (N := 9) hbx (by assumption)
    have n10 := idx_of_ne (N := 10) hbx (by assumption)
    have n11 := idx_of_ne (N := 11) hbx (by assumption)
    have n12 := idx_of_ne (N := 12) hbx (by assumption)
    have hidx : opIdx x.op = 13 := by
      have := opIdx_lt x.op
      lia
    have hop : x.op = .shiftRight := opIdx_inj (hidx.trans rfl)
    xcut (.op .shiftRight pl)
    · exact ⟨hfr, hop, by rw [hbx, hop], hargs, hacc, hW, hregs, hregs.2.2.2.1⟩
    · exact hm

end ConLecheX86.F2.Prove.Nat.Big
