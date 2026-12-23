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
import ConLecheX86.Prove.F11.Blk.CGRJ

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
/-- The member array's cell `j`. -/
theorem cgj_codes_getD (x : CGArgs σ) {j : Nat} (hj : j < x.nC) :
    (cgCodes32 x x.nC).getD j 0#32 = BitVec.ofNat 32 (x.code j) := by
  simp [cgCodes32, List.getD_eq_getElem?_getD, hj]

omit [IndCtx σ] [XHost] in
/-- The CS room at entry `c` split after one entry (three words). -/
theorem cgj_cs_split (x : CGArgs σ) (c : Nat) (hc : c + 1 ≤ x.nC) (hn : 24 * x.nC < 2 ^ 64) :
    memRegion (x.csA + BitVec.ofNat 64 (24 * c)) (24 * (x.nC - c)) =
      (memRegion (x.csA + BitVec.ofNat 64 (24 * c)) (8 * 3) ∗
        memRegion (x.csA + BitVec.ofNat 64 (24 * (c + 1))) (24 * (x.nC - (c + 1)))) := by
  rw [show 24 * (x.nC - c) = 8 * 3 + 24 * (x.nC - (c + 1)) by omega, memRegion_split _ _ _ (by omega)]
  have e : x.csA + BitVec.ofNat 64 (24 * c) + BitVec.ofNat 64 (8 * 3) = x.csA + BitVec.ofNat 64 (24 * (c + 1)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_add]; omega
  rw [e]

omit [IndCtx σ] [XHost] in
/-- The BLOCK pointer of the next constructor. -/
theorem cgj_r10_next (x : CGArgs σ) (j : Nat) :
    x.bb + BitVec.ofNat 64 (8 * x.recW j) + 32#64 = x.bb + BitVec.ofNat 64 (8 * x.recW (j + 1)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_add, ConLecheX86.F2.Prove.F11.Blk.CGArgs.recW]; omega

set_option maxHeartbeats 8000000 in
theorem r_j {k : Nat} (hk : XInfixAt code k) (x : CGArgs σ) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region ((ctorGroupsC σ).Outcome 0 x R ra t) .j := by
  xenter hk
  obtain ⟨⟨hT, hal, h14, h15, hdf, hkept, hbx, hok, hlo, hacc, hroom⟩, hmk, hjle, h13, h12, h11, h10, h8⟩ := hpre
  have hacc0 := hacc
  simp only [ctorGroupsC, MachineData.noMem] at hacc
  obtain ⟨hA, hP, hPw, hMr, hMw, hCw, hNr, hBBr, hBr, ⟨hR1, hR2, hR3, hR4⟩, hsa⟩ := hacc
  have hTn := t.regs.rsp.toBitVec.isLt
  have hspT : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 56#64 := by rw [hT]; bv_omega
  have ⟨hr56, hw56⟩ := StackArea.guard (slack := 56) hsa (by omega)
  rw [← hspT, show 56 + 8 = 64 from rfl] at hr56 hw56
  have hhl : x.hdr.length = 9 := hok.hdr_len
  rw [← hbx] at hP hPw
  rw [← h14] at hBBr hR1 hR2 hR3
  rw [← h15] at hA
  have hA' : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hA
  have hkl : x.k < 2 ^ 16 := by have := hok.nT; omega
  have hnl : x.nC < 2 ^ 16 := by simp only [ConLecheX86.F2.Prove.F11.Blk.CGArgs.nC]; omega
  have hml : x.ms.length = 5 * x.k := hok.ms_len
  obtain ⟨mi, hmq⟩ : ∃ mi, s.regs.rbp.toBitVec.toNat = mi := ⟨_, rfl⟩
  obtain ⟨j, hjq⟩ : ∃ j, s.regs.r9.toBitVec.toNat = j := ⟨_, rfl⟩
  rw [hmq] at hmk h13 h12 h11
  rw [hjq] at hjle h13 h12 h10
  simp only [hmq, hjq, Body2, Frame, Mem0, Pad, IbRoom]
  by_cases hjn : j < x.nC
  · obtain ⟨hty, hnf, hrec⟩ := cg_ctor_words hok hjn
    have hlt : (x.bw.take (x.recW j)).length = x.recW j := by rw [List.length_take]; omega
    rw [wordsRO_split x.bb x.bw (x.recW j), hlt, ← h10]
    have hr10 : RdOK s.regs.r10.toBitVec (8 * (List.drop (x.recW j) x.bw).length) := by
      rw [h10, List.length_drop]; exact hBr.sub _ _ (by omega)
    have hdl : 3 < (List.drop (x.recW j) x.bw).length := by rw [List.length_drop]; omega
    have hcl : (cgCodes32 x x.nC).length = x.nC := by simp [cgCodes32]
    have hrc : RdOK x.top (4 * (cgCodes32 x x.nC).length) := by
      rw [hcl]; exact fun i hi => RdOK.of_wr hR4 i (by omega)
    have hcjk := cg_code_le hok j
    rw [← h8] at hrc ⊢
    xrun hk
    all_goals first
      | (exfalso; have := ConLecheX86.Prove.F11.Blk.cgj_ult64_false (by omega) ‹s.regs.r9.toBitVec.ult (BitVec.ofNat 64 x.nC) = false›; omega)
      | skip
    ·
      have hhit : BitVec.setWidth 32 s.regs.rbp.toBitVec =
          (cgCodes32 x x.nC).getD s.regs.r9.toBitVec.toNat 0#32 := ‹_›
      rw [hjq, cgj_codes_getD x hjn, ConLecheX86.Prove.F11.Blk.setWidth_code hmq] at hhit
      have hcj : x.code j = mi := by
        have := congrArg BitVec.toNat hhit
        simp only [BitVec.toNat_ofNat] at this; omega
      have hc1 : x.ctor0 mi + cgCnt x mi j + 1 ≤ x.nC := by
        have := cg_ctor0_le x mi (j := j + 1) (by omega)
        rw [cgCnt_succ, if_pos hcj] at this; omega
      have hw12 : WrOK s.regs.r12.toBitVec 24 := by
        rw [h12]; exact hCw.sub _ _ (by omega)
      rw [cgj_cs_split x (x.ctor0 mi + cgCnt x mi j) hc1 (by omega), ← h12, memRegion_cells _ 3 (by decide)]
      simp only [cells_succ, cells_zero, sepExists_sepConj_left, sepExists_sepConj_right, sepConj_emp]
      intro mm hmm
      obtain ⟨hh, ⟨v0, v1, v2, hh1⟩, hh2⟩ := hmm
      refine (?g : wpS _ _ _ _ (SepProp.Satisfies _)) mm ⟨hh, hh1, hh2⟩
      case g =>
        xrun hk
        have hr9 : (s.regs.r9.toBitVec + 1#64).toNat = j + 1 := by
          rw [BitVec.toNat_add, hjq]; simp only [BitVec.toNat_ofNat]; omega
        have hc1' : x.ctor0 mi + cgCnt x mi (j + 1) = x.ctor0 mi + cgCnt x mi j + 1 := by
          rw [cgCnt_succ, if_pos hcj]; omega
        xcut .j
        · refine ⟨⟨hT, hal, h14, h15, hdf, hkept, hbx, hok, hlo, hacc0, hroom⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · show s.regs.rbp.toBitVec.toNat < x.k; omega
          · show (s.regs.r9.toBitVec + 1#64).toNat ≤ x.nC; omega
          · show (s.regs.r13.toBitVec + 1#64).toNat = x.ctor0 s.regs.rbp.toBitVec.toNat +
              cgCnt x s.regs.rbp.toBitVec.toNat (s.regs.r9.toBitVec + 1#64).toNat
            rw [hr9, hmq, hc1', BitVec.toNat_add, h13]; simp only [BitVec.toNat_ofNat]; omega
          · show s.regs.r12.toBitVec + 24#64 = x.csA + BitVec.ofNat 64 (24 * (x.ctor0 s.regs.rbp.toBitVec.toNat +
              cgCnt x s.regs.rbp.toBitVec.toNat (s.regs.r9.toBitVec + 1#64).toNat))
            rw [hr9, hmq, hc1', h12, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_ofNat, BitVec.toNat_add]; omega
          · show s.regs.r11.toBitVec = x.msA + BitVec.ofNat 64 (40 * s.regs.rbp.toBitVec.toNat)
            rw [hmq]; exact h11
          · show s.regs.r10.toBitVec + 32#64 = x.bb + BitVec.ofNat 64 (8 * x.recW (s.regs.r9.toBitVec + 1#64).toNat)
            rw [hr9, h10]; exact cgj_r10_next x j
          · show s.regs.r8.toBitVec = x.top; exact h8
        · have hcs : x.csA + BitVec.ofNat 64 (8 * (cgCsDone x mi j).length) = s.regs.r12.toBitVec := by
            rw [cgCsDone_length, h12]; congr 2; omega
          simp only [hmq, hr9, Body2, Frame, Mem0, Pad, IbRoom, cgCsDone_succ, if_pos hcj, hc1']
          rw [WordList.words_append, hcs, wordsRO_split x.bb x.bw (x.recW j), hlt, ← h10, ← h8]
          simp only [cgEntry, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
          rw [← ConLecheX86.Prove.F11.Blk.cgj_w0 x.bw (x.recW j) v0, ← ConLecheX86.Prove.F11.Blk.cgj_w1 x.bw (x.recW j) mi v1 s.regs.rbp.toBitVec hmq (by omega),
            ← ConLecheX86.Prove.F11.Blk.cgj_w2 x.bb x.bw (x.recW j), BitVec.add_assoc s.regs.r12.toBitVec 8#64 8#64,
            show (8#64 + 8#64 : BitVec 64) = 16#64 from rfl]
          xsep hm
        · show _ < _
          simp only [hmq, hr9]; omega
    ·
      have hne : (BitVec.setWidth 32 s.regs.rbp.toBitVec ==
          (cgCodes32 x x.nC).getD s.regs.r9.toBitVec.toNat 0#32) = false := ‹_›
      rw [hjq, cgj_codes_getD x hjn, ConLecheX86.Prove.F11.Blk.setWidth_code hmq] at hne
      have hcj : x.code j ≠ mi := by
        intro h; rw [h] at hne; simp at hne
      have hr9 : (s.regs.r9.toBitVec + 1#64).toNat = j + 1 := by
        rw [BitVec.toNat_add, hjq]; simp only [BitVec.toNat_ofNat]; omega
      xcut .j
      · refine ⟨⟨hT, hal, h14, h15, hdf, hkept, hbx, hok, hlo, hacc0, hroom⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · show s.regs.rbp.toBitVec.toNat < x.k; omega
        · show (s.regs.r9.toBitVec + 1#64).toNat ≤ x.nC; omega
        · show s.regs.r13.toBitVec.toNat = x.ctor0 s.regs.rbp.toBitVec.toNat +
            cgCnt x s.regs.rbp.toBitVec.toNat (s.regs.r9.toBitVec + 1#64).toNat
          rw [hr9, hmq, cgCnt_succ, if_neg hcj]; omega
        · show s.regs.r12.toBitVec = x.csA + BitVec.ofNat 64 (24 * (x.ctor0 s.regs.rbp.toBitVec.toNat +
            cgCnt x s.regs.rbp.toBitVec.toNat (s.regs.r9.toBitVec + 1#64).toNat))
          rw [hr9, hmq, cgCnt_succ, if_neg hcj, Nat.add_zero]; exact h12
        · show s.regs.r11.toBitVec = x.msA + BitVec.ofNat 64 (40 * s.regs.rbp.toBitVec.toNat)
          rw [hmq]; exact h11
        · show s.regs.r10.toBitVec + 32#64 = x.bb + BitVec.ofNat 64 (8 * x.recW (s.regs.r9.toBitVec + 1#64).toNat)
          rw [hr9, h10]; exact cgj_r10_next x j
        · show s.regs.r8.toBitVec = x.top; exact h8
      · simp only [hmq, hr9, Body2, Frame, Mem0, Pad, IbRoom, cgCsDone_succ, if_neg hcj, List.append_nil,
          cgCnt_succ, Nat.add_zero]
        rw [wordsRO_split x.bb x.bw (x.recW j), hlt, ← h10, ← h8]
        xsep hm
      · show _ < _
        simp only [hmq, hr9]; omega
  · have hjN : j = x.nC := by omega
    subst hjN
    have hlt5 : ((cgMsDone x mi).take (5 * mi)).length = 5 * mi := by
      rw [List.length_take, cgMsDone_length]; omega
    have h11' : x.msA + BitVec.ofNat 64 (8 * (5 * mi)) = s.regs.r11.toBitVec := by
      rw [h11]; congr 2; omega
    simp only [msMid]
    rw [ConLecheX86.Prove.F11.Blk.words_split_set x.msA (cgMsDone x mi) (5 * mi) 2 _ (by rw [cgMsDone_length]; omega), h11']
    have hr11 : RdOK s.regs.r11.toBitVec 40 := by
      rw [← h11']; exact hMr.sub _ _ (by omega)
    have hw11 : WrOK s.regs.r11.toBitVec 40 := by
      rw [← h11']; exact hMw.sub _ _ (by omega)
    have hdl : 5 ≤ ((cgMsDone x mi).drop (5 * mi)).length := by rw [List.length_drop, cgMsDone_length]; omega
    xrun hk
    all_goals first
      | (exfalso; have := ConLecheX86.Prove.F11.Blk.cgj_ult64 (by omega) ‹s.regs.r9.toBitVec.ult (BitVec.ofNat 64 x.nC) = true›; omega)
      | skip
    have hcnt : cgCnt x mi x.nC = x.cnt mi := cgCnt_nC x mi
    have hc0 := cg_ctor0_le x mi (j := x.nC) (Nat.le_refl _)
    have hrbp : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec + 1#32)).toNat = mi + 1 := by
      simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, hmq]; omega
    have hl2 : 2 < ((cgMsDone x mi).drop (5 * mi)).length := by omega
    xcut .m
    · refine ⟨⟨hT, hal, h14, h15, hdf, hkept, hbx, hok, hlo, hacc0, hroom⟩, ?_, ?_, ?_, ?_⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec + 1#32)).toNat ≤ x.k
        rw [hrbp]; omega
      · show s.regs.r13.toBitVec.toNat = x.ctor0 (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec + 1#32)).toNat
        rw [hrbp, cg_ctor0_succ, h13, hcnt]
      · show s.regs.r12.toBitVec = x.csA + BitVec.ofNat 64 (24 * x.ctor0
          (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec + 1#32)).toNat)
        rw [hrbp, cg_ctor0_succ, h12, hcnt]
      · show s.regs.r11.toBitVec + 40#64 = x.msA + BitVec.ofNat 64 (40 *
          (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec + 1#32)).toNat)
        rw [hrbp, h11, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat, BitVec.toNat_add]; omega
    · rw [ConLecheX86.Prove.F11.Blk.cgj_mend_word _ _ _ (x.ctor0 mi) (cgCnt x mi x.nC) hl2 (by rw [h13]) (by omega)] at hm
      simp only [hrbp, Body2, Frame, Mem0, Pad, IbRoom, cgCsDone_next, cg_ctor0_succ, cgMsDone_succ]
      rw [ConLecheX86.Prove.F11.Blk.words_split_set x.msA (cgMsDone x mi) (5 * mi) 2 _ (by rw [cgMsDone_length]; omega), h11', ← hcnt]
      xsep hm
    · show _ < _
      simp only [hrbp]; omega

end ConLecheX86.F2.Prove.F11.Blk
