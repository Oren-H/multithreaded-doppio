import ConLecheX86.F2.Prove.F11.Blk.CGLem
import ConLecheX86.F2.Prove.F11.Blk.CGRSt
import ConLecheX86.F2.Prove.F11.Blk.CGCode
import ConLecheX86.F2.Prove.F11.Blk.CGCuts
import ConLecheX86.F2.Prove.F11.Blk.CGModel
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Blk.CGREntry

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F11 (lo32 hi32 IbRoom IbRoomOK IbRoomAcc IbList round8 ibAllocC AllocArgs wordsRO_split)
open_if_ns ConLecheX86.Prove.F11.G0
open_if_ns ConLecheX86.F2.Prove.F11.G0

namespace ConLecheX86.F2.Prove.F11.Blk
open_if_ns ConLecheX86.Prove.F11.Blk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk

variable {σ : Type} [IndCtx σ] [XHost]

omit [XHost] in
/-- The constructor count as the prologue computes it (`movzwl` of the BLOCK header's bits 16..31). -/
theorem cge_nC (x : CGArgs σ) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 ((List.drop x.o x.bw).getD 0 0#64 >>> 16))) =
      BitVec.ofNat 64 x.nC := by
  show _ = BitVec.ofNat 64 ((x.bw.getD x.o 0#64).toNat / 2 ^ 16 % 2 ^ 16)
  apply BitVec.eq_of_toNat_eq
  rw [ConLecheX86.Prove.F11.Blk.cge_getD_drop0]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  lia

omit [XHost] in
/-- The member array's `round8 (4 nC)` bytes as pass 1's start: no code yet, the `4 nC` cells, the pad. -/
theorem cge_codes0 (x : CGArgs σ) (hn : round8 (4 * x.nC) < 2 ^ 64) (P : SepProp) :
    (memRegion x.top (round8 (4 * x.nC)) ∗ P) =
      (IbList x.top (cgCodes32 x 0) ∗ memRegion (x.top + BitVec.ofNat 64 (4 * 0)) (4 * (x.nC - 0)) ∗
        memRegion (x.top + BitVec.ofNat 64 (4 * x.nC)) (round8 (4 * x.nC) - 4 * x.nC) ∗ P) := by
  have hr : 4 * x.nC ≤ round8 (4 * x.nC) := by simp only [round8]; lia
  rw [show round8 (4 * x.nC) = 4 * x.nC + (round8 (4 * x.nC) - 4 * x.nC) by lia,
    memRegion_split _ _ _ (by lia), Nat.add_sub_cancel_left]
  simp only [cgCodes32, List.range_zero, List.map_nil, Nat.mul_zero, Nat.sub_zero, BitVec.add_zero]
  show _ = (emp ∗ _)
  rw [emp_sepConj, sepConj_assoc]

set_option maxHeartbeats 8000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k)
    (hia : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (x : CGArgs σ) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region ((ctorGroupsC σ).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, hstk⟩ := hpre
  obtain ⟨hdi, hsi, hok, hlo⟩ := hargs
  have hacct : (ctorGroupsC σ).acc x t.noMem := by
    have h := hacc
    simp only [ctorGroupsC, MachineData.noMem] at h ⊢
    rw [← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2, ← hsp]; exact h
  simp only [ctorGroupsC] at hacc
  obtain ⟨hA, hP, hPw, hMr, hMw, hCw, hNr, hBBr, hBr, ⟨hR1, hR2, hR3, hR4⟩, hsa⟩ := hacc
  have hsp' : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  have hTn := t.regs.rsp.toBitVec.isLt
  have hlo' : x.lo.toNat + 64 ≤ s.regs.rsp.toBitVec.toNat := hlo
  have e56 : s.regs.rsp.toBitVec - 56#64 + 56#64 = t.regs.rsp.toBitVec := by rw [hsp']; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have h56 : (s.regs.rsp.toBitVec - 56#64).toNat = s.regs.rsp.toBitVec.toNat - 56 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hst := ConLecheX86.Prove.F11.Blk.stk_split x.lo (s.regs.rsp.toBitVec - 56#64) (by lia) (by lia)
  rw [e56] at hst
  have ⟨hr64, hw64⟩ := StackArea.guard (slack := 64) hsa (by lia)
  have hhl : x.hdr.length = 9 := hok.hdr_len
  have hkl : x.k < 2 ^ 16 := by have := hok.nT; lia
  have hnl : x.nC < 2 ^ 16 := by simp only [ConLecheX86.F2.Prove.F11.Blk.CGArgs.nC]; lia
  have ho : x.o < x.bw.length := cg_header_lt hok
  have hlt : (x.bw.take x.o).length = x.o := by rw [List.length_take]; lia
  have hb5 : x.hdr.getD 5 0#64 = x.bb + BitVec.ofNat 64 (8 * x.o) := hok.blkA
  have hro : RdOK (x.hdr.getD 5 0#64) (8 * (List.drop x.o x.bw).length) := by
    rw [hb5, List.length_drop]; exact hBr.sub _ _ (by lia)
  simp only [ctorGroupsC, CGMem, StackMem, MachineData.noMem]
  rw [hst, ← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2, wordsRO_split x.bb x.bw x.o, hlt, ← hb5, ← hdi]
  rw [← hdi] at hP hPw
  have hdl : 0 < (List.drop x.o x.bw).length := by rw [List.length_drop]; lia
  xnormt
  xrun hk
  xcallHe hia with (⟨x.base, x.top, x.lim⟩ : AllocArgs) (frame := F)
  case hd => decide
  case hmem =>
    simp only [ibAllocC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    try rw [memRegion_zero]
    try rw [show s.regs.rsp.toBitVec - 56#64 - 8 = s.regs.rsp.toBitVec - 64#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    xent
  case hal => show (s.regs.rsp.toBitVec - 56#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs => exact hok.room
  case hacc =>
    simp only [ibAllocC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hR1, hR2, hR3, hR4⟩
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 56#64 - 8#64)
    rw [show s.regs.rsp.toBitVec - 56#64 - 8#64 = s.regs.rsp.toBitVec - 64#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact ⟨hr64.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia),
      hw64.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)⟩
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends hsaved.2.2.2.2.1
      hsaved.2.2.2.2.2 hkept, ConLecheX86.Prove.F11.Blk.cge_any_of (by xent) hm'⟩))
  case hret =>
    intro s' hres
    simp only [ibAllocC, afterCall, MachineData.noMem] at hres
    obtain ⟨hrax, hrdi⟩ := hres
    simp only [ibAllocC, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64, sepConj_assoc,
      sepConj_pure_left_comm]
    apply ConLecheX86.Prove.F11.Blk.cge_wpS_pure_front
    intro ⟨hle, _⟩
    have h4 : (BitVec.ofNat 64 x.nC * 4#64).toNat = 4 * x.nC := by
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; lia
    simp only [cge_nC, h4] at hle ⊢
    have hr8 : round8 (4 * x.nC) < 2 ^ 64 := by simp only [round8]; lia
    rw [cge_codes0 x hr8]
    xrun hk
    xcut .p1
    · refine ⟨⟨?_, ?_, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, rfl, hkept, hdi, hok, ?_, hacct, hle⟩, ?_, ?_⟩
      · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 56#64 + 56#64
        rw [← hsp']; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · show (s.regs.rsp.toBitVec - 56#64).toNat % 16 = 0
        rw [h56]; lia
      · show x.lo.toNat + 64 ≤ t.regs.rsp.toBitVec.toNat
        rw [← hsp']; exact hlo
      · show (0#64 : BitVec 64).toNat ≤ x.nC
        simp
      · show _ = x.bb + BitVec.ofNat 64 (8 * x.recW 0)
        exact r10_eq x hok
    · simp only [Frame, Body1, Mem0, Pad, top2]
      rw [hrax, hsi] at hm
      rw [← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1,
        show s.regs.rsp.toBitVec - 56#64 + 56#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 56#64 + 48#64 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 56#64 + 40#64 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 56#64 + 32#64 = s.regs.rsp.toBitVec - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 56#64 + 24#64 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 56#64 + 16#64 = s.regs.rsp.toBitVec - 40#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 56#64 + 8#64 = s.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 56#64 - 8#64 = s.regs.rsp.toBitVec - 64#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        wordsRO_split x.bb x.bw x.o, hlt, ← hb5]
      simp only [Nat.mul_zero, Nat.sub_zero, BitVec.add_zero] at hm ⊢
      xsep hm
    · show _ < _
      simp only [W1]; lia

end ConLecheX86.F2.Prove.F11.Blk
