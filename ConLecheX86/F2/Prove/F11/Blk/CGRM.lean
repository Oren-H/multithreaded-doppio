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
import ConLecheX86.Prove.F11.Blk.CGRM

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F11 (lo32 hi32 IbRoom IbRoomOK IbRoomAcc IbList round8 ibAllocC AllocArgs)
open_if_ns ConLecheX86.Prove.F11.G0
open_if_ns ConLecheX86.F2.Prove.F11.G0

namespace ConLecheX86.F2.Prove.F11.Blk
open_if_ns ConLecheX86.Prove.F11.Blk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk

variable {σ : Type} [IndCtx σ] [XHost]

set_option maxHeartbeats 8000000 in
theorem r_m {k : Nat} (hk : XInfixAt code k) (x : CGArgs σ) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region ((ctorGroupsC σ).Outcome 0 x R ra t) .m := by
  xenter hk
  obtain ⟨⟨hT, hal, h14, h15, hdf, hkept, hbx, hok, hlo, hacc, hroom⟩, hmk, h13, h12, h11⟩ := hpre
  have hacc0 := hacc
  simp only [ctorGroupsC, MachineData.noMem] at hacc
  obtain ⟨hA, hP, hPw, hMr, hMw, hCw, hNr, hBBr, hBr, ⟨hR1, hR2, hR3, hR4⟩, hsa⟩ := hacc
  have hTn := t.regs.rsp.toBitVec.isLt
  have hspT : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 56#64 := by rw [hT]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have ⟨hr56, hw56⟩ := StackArea.guard (slack := 56) hsa (by lia)
  rw [← hspT, show 56 + 8 = 64 from rfl] at hr56 hw56
  have hhl : x.hdr.length = 9 := hok.hdr_len
  rw [← hbx] at hP hPw
  rw [← h14] at hBBr hR1 hR2 hR3
  rw [← h15] at hA
  have hA' : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hA
  have hkl : x.k < 2 ^ 16 := by have := hok.nT; lia
  have hnl : x.nC < 2 ^ 16 := by simp only [ConLecheX86.F2.Prove.F11.Blk.CGArgs.nC]; lia
  have hml : x.ms.length = 5 * x.k := hok.ms_len
  obtain ⟨mi, hmq⟩ : ∃ mi, s.regs.rbp.toBitVec.toNat = mi := ⟨_, rfl⟩
  rw [hmq] at hmk h13 h12 h11
  simp only [hmq, Body2, Frame, Mem0, Pad, IbRoom]
  by_cases hmn : mi < x.k
  · have hlt : ((cgMsDone x mi).take (5 * mi)).length = 5 * mi := by
      rw [List.length_take, cgMsDone_length]; lia
    have h11' : x.msA + BitVec.ofNat 64 (8 * (5 * mi)) = s.regs.r11.toBitVec := by
      rw [h11]; congr 2; lia
    rw [ConLecheX86.Prove.F11.Blk.words_split x.msA (cgMsDone x mi) (5 * mi), hlt, h11']
    have hr11 : RdOK s.regs.r11.toBitVec (8 * ((cgMsDone x mi).drop (5 * mi)).length) := by
      rw [← h11', List.length_drop, cgMsDone_length]; exact hMr.sub _ _ (by lia)
    have hw11 : WrOK s.regs.r11.toBitVec (8 * ((cgMsDone x mi).drop (5 * mi)).length) := by
      rw [← h11', List.length_drop, cgMsDone_length]; exact hMw.sub _ _ (by lia)
    have hdl : 5 ≤ ((cgMsDone x mi).drop (5 * mi)).length := by rw [List.length_drop, cgMsDone_length]; lia
    have hk0 : (x.hdr.getD 0 0#64).toNat % 2 ^ 32 = x.k := (ConLecheX86.Prove.F11.Blk.lo32_eq x.hdr 0).symm
    xrun hk
    all_goals first
      | (exfalso; have := ult32_false.mp ‹(BitVec.setWidth 32 s.regs.rbp.toBitVec).ult
          (BitVec.setWidth 32 (x.hdr.getD 0 0#64)) = false›; lia)
      | skip
    have hc0 : x.ctor0 mi < 2 ^ 32 := by have := cg_ctor0_le x mi (Nat.zero_le x.nC); rw [cgCnt_zero] at this; lia
    xcut .j
    · refine ⟨⟨hT, hal, h14, h15, hdf, hkept, hbx, hok, hlo, hacc0, hroom⟩, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · show s.regs.rbp.toBitVec.toNat < x.k; lia
      · show (0#64).toNat ≤ x.nC; simp
      · show s.regs.r13.toBitVec.toNat = x.ctor0 s.regs.rbp.toBitVec.toNat + cgCnt x s.regs.rbp.toBitVec.toNat (0#64).toNat
        rw [hmq, h13]; simp [cgCnt_zero]
      · show s.regs.r12.toBitVec = x.csA + BitVec.ofNat 64 (24 * (x.ctor0 s.regs.rbp.toBitVec.toNat +
          cgCnt x s.regs.rbp.toBitVec.toNat (0#64).toNat))
        rw [hmq, h12]; simp [cgCnt_zero]
      · show s.regs.r11.toBitVec = x.msA + BitVec.ofNat 64 (40 * s.regs.rbp.toBitVec.toNat)
        rw [hmq, h11]
      · show _ = x.bb + BitVec.ofNat 64 (8 * x.recW (0#64).toNat)
        exact r10_eq x hok
    · simp only [hmq, Body2, Frame, Mem0, Pad, IbRoom, msMid, BitVec.toNat_ofNat, Nat.zero_mod, cgCnt_zero,
        Nat.add_zero]
      rw [ConLecheX86.Prove.F11.Blk.words_split_set x.msA (cgMsDone x mi) (5 * mi) 2 _ (by rw [cgMsDone_length]; lia), h11']
      have hg : (cgMsDone x mi).getD (5 * mi + 2) 0#64 = x.ms.getD (5 * mi + 2) 0 := cgMsDone_getD x mi
      rw [getD_drop', hg, ConLecheX86.Prove.F11.Blk.setWidth_code h13] at hm
      xsep hm
    · show _ < _
      simp only [hmq]; lia
  ·
    have hmN : mi = x.k := by lia
    subst hmN
    have hk0 : (x.hdr.getD 0 0#64).toNat % 2 ^ 32 = x.k := (ConLecheX86.Prove.F11.Blk.lo32_eq x.hdr 0).symm
    xrun hk
    all_goals first
      | (exfalso; have := ult32.mp ‹(BitVec.setWidth 32 s.regs.rbp.toBitVec).ult
          (BitVec.setWidth 32 (x.hdr.getD 0 0#64)) = true›; lia)
      | skip
    have hc0 : x.total < 2 ^ 32 := by
      have := cg_ctor0_le x x.k (Nat.zero_le x.nC); rw [cgCnt_zero] at this; simp only [ConLecheX86.F2.Prove.F11.Blk.CGArgs.total]; lia
    xend
    refine Or.inl ⟨rfl, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, h14, h15⟩, sysv_ret_mem (by decide) ?_⟩, hkept,
      cg_blockGroups hok, ConLecheX86.Prove.F11.Blk.cg_room2 hok.room hroom, hroom⟩
    · show s.regs.rsp.toBitVec + 64#64 = t.regs.rsp.toBitVec + 8#64
      rw [hT]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · rw [ConLecheX86.Prove.F11.Blk.setWidth_code h13, ConLecheX86.Prove.F11.Blk.putW4_32 _ _ hc0, cgMsDone_k hok, cgCsDone_k] at hm
      have hm3 : m ⊨ memRegion x.top (round8 (4 * x.nC)) ∗ ?F :=
        SepProp.Satisfies.mono (sepConj_mono (codes_region x (by simp only [round8]; lia)) (entails_refl _))
          (by xsep hm)
      have hsN : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
        rw [hspT]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
      simp only [ctorGroupsC, CGMem, CSOut, StackMem, IbRoom, MachineData.noMem, cgHdr]
      rw [memRegion_zero, hT, ConLecheX86.Prove.F11.Blk.stk_split x.lo s.regs.rsp.toBitVec (by lia) (by lia), ← h14, ← h15, ← hbx]
      xsep hm3

end ConLecheX86.F2.Prove.F11.Blk
