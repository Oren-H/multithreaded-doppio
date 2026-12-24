import ConLecheX86.Hand.F2.Prove.Kept.NamesLater.FirstCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk.Wrap (wrapC WrapArgs)
open ConLecheX86.Prove.F9.Lp (PsOK names lpKind LpP LpKind lpAns)
open ConLecheX86.F2.Prove.F9.Lp (NArgs NCells allLPN lpGoC LpCells LArgs wpS_callLp LpAns LpNo)
open ConLecheX86.Hand.Lp (usedN allLP_of_usedN LpInvU DictOK Claim)
open ConLecheX86.Hand.Prove.Lpu (UArgs RCells tOff tOff8 tWords uslot uidx slotA slot_key slot_mask uslot_words idx_eq)
open ConLecheX86.Hand.Prove.Lpu.Top (rOff RInv TCells)
open ConLecheX86.Hand.Prove.Lpu2 (R2Cells d2Off sOff sWords)
open ConLecheX86.Hand.Prove.Lpu2.Top (TArgs2 RInv2 TCells2 TArgsOK2 TPost2 TAcc2 allLPU2 firstC firstW FirstSays)
open ConLecheX86.Hand.Kept

namespace ConLecheX86.Hand.F2.Prove.Kept.NamesLater

variable [XHost]

set_option maxHeartbeats 1000000 in
/-- The number goes up by one; where it wraps, the old marks are cleared (`walk_wrap`). -/
theorem f_try {k : Nat} (hk : XInfixAt firstCode k) (hw : wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) (x : TArgs2) (R : SepProp) (ra : Int64) (t : MachineData) :
    (fcuts x R ra t).Region (firstC.Outcome 0 x R ra t) .try := by
  xenter hk
  have hmid := hpre
  obtain ⟨hsp, ⟨hbp, h13, h14, h15⟩, hr12, hdf, hkept, hargs, hacc, hal16, hretT, hlpT⟩ := id hmid
  obtain ⟨hargsN, ⟨hR1, hRb, hR2, hRb2, hlo48, hq0⟩, hlo64⟩ := id hargs
  obtain ⟨hwf, har, hve, hps, hml, hst, hslack, hA, hlo⟩ := id hargsN
  obtain ⟨haccN, hwR, hwT, hwD2, hwS, hqa⟩ := id hacc
  obtain ⟨hrB, hrP, hrL, hwG, hr928, hwA, hsa⟩ := id haccN
  have hrsp := t.regs.rsp.toBitVec.isLt
  have hsN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hs8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e1 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsa8 : StackArea x.n.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := hsa.below (n := 32) (by lia)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    exact this
  have hRd : RdOK s.regs.rsp.toBitVec 32 := by
    have := (StackArea.guard (slack := 24) hsa (by lia)).1
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec by rw [hsp]] at this
    exact this
  have hR0 : RdOK s.regs.rsp.toBitVec 8 := hRd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hR8 : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := hRd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hR16 : RdOK (s.regs.rsp.toBitVec + 16#64) 8 := hRd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hR24 : RdOK (s.regs.rsp.toBitVec + 24#64) 8 := by rw [← e0]; exact hretT
  simp only [FMem, NCells]
  rw [← hsp, e1, e2, e0, ← h14, ← h15]
  rw [← h14] at hrL hwG hr928
  xrun hk
  ·
    rename_i hc
    have hnc : x.n.gen.toNat + 1 < 2 ^ 32 := by simp only [decide_eq_false_iff_not] at hc; lia
    have hb := memo_bump hst hnc
    xcut (.go (x.n.gen + 1#32) x.n.aws)
    · exact ⟨⟨hsp, ⟨hbp, h13, h14, h15⟩, hr12, hdf, hkept, hargs, hacc, hal16, hretT, hlpT⟩, ⟨hml, hb.2.1, fun j hj _ => LiveFrom.bump hj hst hnc⟩, LpMark.fresh_of_memo fun P => hb.1 P _ (by decide)⟩
    · simp only [FMem, NCells]
      rw [← hsp, e1, e2, e0, ← h14, ← h15]
      xsep hm
  ·
    have hwr := memo_wrap hml
    have hc8 : s.regs.rsp.toBitVec - 8 = s.regs.rsp.toBitVec - 8#64 := rfl
    rw [area_cut (lo := x.n.lo) (r := s.regs.rsp.toBitVec) (by lia)]
    xcallHe hw with (⟨x.n.aws, x.n.A, x.n.gen + 1#32⟩ : WrapArgs) (frame := Fw)
    case Fw =>
      exact ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r12.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.rsi.toBitVec) ∗
        (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.n.us) ∗ ConLecheX86.Prove.F9.pointsToWords32RO t.regs.rdi.toBitVec x.n.pv ∗
        ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.n.lim) ∗ memRegion x.n.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.n.lo.toNat) ∗
        (RCells (s.regs.r14.toBitVec + rOff) x.D x.dw x.ws ∗ (R2Cells (s.regs.r14.toBitVec + rOff) x.D2 x.dw2 x.ws2 ∗ (FrLater.cells s.regs.r14.toBitVec (acct x.q x.q.sum) ∗ R)))
    case hd => lia
    case hmem =>
      simp only [wrapC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hc8, memRegion_zero, SepProp.emp_sepConj]
      xent
    case hal => xnormt; lia
    case hdf => exact hdf
    case hargs => exact ⟨hml, hA⟩
    case hacc =>
      simp only [wrapC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hwA, hwG, hr928⟩
    case hstk =>
      simp only [Reg64s.get64]
      rw [hc8]
      exact hsa8.guard (by lia)
    case hend => intro _ _ _ h; exact h.elim
    case hret =>
      intro s' hres
      simp only [wrapC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hc8, memRegion_zero, SepProp.emp_sepConj]
      xrun hk
      xcut (.go 1#32 (clearStamps x.n.aws))
      · exact ⟨⟨hsp, ⟨hbp, h13, h14, h15⟩, hr12, rfl, hkept, hargs, hacc, hal16, hretT, hlpT⟩,
          ⟨(length_clearStamps _).trans hml, hwr.2.1, fun j hj _ => LiveFrom.wrap hj hml⟩, LpMark.fresh_of_memo fun P => hwr.1 P _ (by decide)⟩
      · simp only [FMem, NCells]
        rw [← hsp, e1, e2, e0, ← h14, ← h15, area_cut (lo := x.n.lo) (r := s.regs.rsp.toBitVec) (by lia)]
        xsep hm

end ConLecheX86.Hand.F2.Prove.Kept.NamesLater
