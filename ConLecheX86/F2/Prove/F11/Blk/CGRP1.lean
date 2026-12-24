import ConLecheX86.F2.Prove.F11.Blk.CGFacts
import ConLecheX86.F2.Prove.F11.Blk.CGCode
import ConLecheX86.F2.Prove.F11.Blk.CGCuts
import ConLecheX86.F2.Prove.F11.Blk.CGModel
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Blk.CGRP1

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

omit [IndCtx σ] [XHost] in
theorem k1_iff (x : CGArgs σ) : BitVec.setWidth 32 (x.hdr.getD 0 0#64) = 1#32 ↔ x.k = 1 := by
  change _ ↔ (lo32 x.hdr 0).toNat = 1
  rw [ConLecheX86.Prove.F11.Blk.lo32_eq]
  constructor
  · intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_setWidth] at this; rw [this]; rfl
  · intro h; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; rw [h]; rfl

set_option maxHeartbeats 8000000 in
theorem r_p1 {k : Nat} (hk : XInfixAt code k)
    (hsp : (ConLecheX86.F2.Prove.F11.G0.stripPisBodyC σ).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body"))
    (x : CGArgs σ) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region ((ctorGroupsC σ).Outcome 0 x R ra t) .p1 := by
  xenter hk
  obtain ⟨⟨hT, hal, h14, h15, hdf, hkept, hbx, hok, hlo, hacc, hroom⟩, hjle, h12⟩ := hpre
  have hacc0 := hacc
  simp only [ctorGroupsC, MachineData.noMem] at hacc
  obtain ⟨hA, hP, hPw, hMr, hMw, hCw, hNr, hBBr, hBr, ⟨hR1, hR2, hR3, hR4⟩, hsa⟩ := hacc
  have hTn := t.regs.rsp.toBitVec.isLt
  have hspT : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 56#64 := by rw [hT]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have ⟨hr64, hw64⟩ := StackArea.guard (slack := 64) hsa (by lia)
  have ⟨hr56, hw56⟩ := StackArea.guard (slack := 56) hsa (by lia)
  rw [← hspT, show 56 + 8 = 64 from rfl] at hr56 hw56
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by rw [hspT]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show 64 + 8 = 72 from rfl] at hr64 hw64
  have hhl : x.hdr.length = 9 := hok.hdr_len
  rw [← hbx] at hP hPw
  rw [← h14] at hBBr hR1 hR2 hR3
  rw [← h15] at hA
  have hA' : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hA
  have hkl : x.k < 2 ^ 16 := by have := hok.nT; lia
  have hnl : x.nC < 2 ^ 16 := by simp only [ConLecheX86.F2.Prove.F11.Blk.CGArgs.nC]; lia
  have hcap := hok.arena.1.cap_le
  obtain ⟨j, hjq⟩ : ∃ j, s.regs.r13.toBitVec.toNat = j := ⟨_, rfl⟩
  rw [hjq] at hjle h12
  simp only [hjq, Body1, Frame, Mem0, Pad, IbRoom]
  by_cases hjn : j < x.nC
  · obtain ⟨hty, hnf, hrec⟩ := cg_ctor_words hok hjn
    have hlt : (x.bw.take (x.recW j)).length = x.recW j := by rw [List.length_take]; lia
    rw [wordsRO_split x.bb x.bw (x.recW j), hlt, ← h12]
    have hr12 : RdOK s.regs.r12.toBitVec (8 * (List.drop (x.recW j) x.bw).length) := by
      rw [h12, List.length_drop]; exact hBr.sub _ _ (by lia)
    have hdl : 3 < (List.drop (x.recW j) x.bw).length := by rw [List.length_drop]; lia
    xrun hk
    all_goals first
      | (exfalso; have := ConLecheX86.Prove.F11.Blk.ult64_nat_false (by lia) ‹s.regs.r13.toBitVec.ult (BitVec.ofNat 64 x.nC) = false›; lia)
      | skip
    ·
      have hk1 : x.k = 1 := (k1_iff x).mp ‹BitVec.setWidth 32 (x.hdr.getD 0 0#64) = 1#32›
      xcut .st
      · refine ⟨?_, ?_, ?_⟩
        · unfold Pre1 PreC
          refine ⟨⟨hT, hal, h14, h15, hdf, hkept, hbx, hok, hlo, hacc0, hroom⟩, ?_, ?_⟩
          · dsimp only; lia
          · dsimp only; rw [hjq]; exact h12
        · lia
        · rw [hjq, code_eq, if_pos hk1]
      · simp only [hjq, Body1, Frame, Mem0, Pad, IbRoom]
        rw [wordsRO_split x.bb x.bw (x.recW j), hlt, ← h12]
        xsep hm
      · simp only [hjq, W1]; lia
    ·
      have hk1 : x.k ≠ 1 := fun h => by
        have h' := ‹(BitVec.setWidth 32 (x.hdr.getD 0 0#64) == 1#32) = false›
        rw [(k1_iff x).mpr h] at h'; exact absurd h' (by decide)
      have hsiN : (BitVec.setWidth 64 (BitVec.setWidth 32 ((List.drop (x.recW j) x.bw).getD 2 0#64 >>> 0))).toNat =
          (x.ctors.getD j default).1.type := by
        rw [ConLecheX86.Prove.F11.Blk.lo32_nat, ConLecheX86.Prove.F11.Blk.getD_drop', hty, ConLecheX86.Prove.F11.Blk.lo32_eq]
      have hdiN : (BitVec.setWidth 64 (BitVec.setWidth 32 ((List.drop (x.recW j) x.bw).getD 3 0#64 >>> 32)) +
          BitVec.setWidth 64 (BitVec.setWidth 32 (x.hdr.getD 1 0#64 >>> 32))).toNat =
          x.nP + (x.ctors.getD j default).2 := by
        simp only [ConLecheX86.F2.Prove.F11.Blk.CGArgs.nP]
        rw [BitVec.toNat_add, ConLecheX86.Prove.F11.Blk.hi32_nat, ConLecheX86.Prove.F11.Blk.hi32_nat, ConLecheX86.Prove.F11.Blk.getD_drop', hnf, ConLecheX86.Prove.F11.Blk.hi32_eq, ConLecheX86.Prove.F11.Blk.hi32_eq]; lia
      xcallHe hsp with (⟨x.s, x.img, top2 x⟩ : ConLecheX86.F2.Prove.F11.G0.BArgs σ) (frame := F)
      case hd => decide
      case hmem =>
        simp only [ConLecheX86.F2.Prove.F11.G0.stripPisBodyC, ConLecheX86.F2.Prove.F11.G0.stripBodyC, ConLecheX86.F2.Prove.F11.G0.BCells, ConLecheX86.F2.Prove.F11.G0.Arena, callEntry, MachineData.noMem, Reg64s.get64,
          Reg64s.set64]
        rw [memRegion_zero]
        xent
      case hal => exact hal
      case hdf => exact hdf
      case hargs =>
        simp only [ConLecheX86.F2.Prove.F11.G0.stripPisBodyC, ConLecheX86.F2.Prove.F11.G0.stripBodyC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hok.arena, ?_⟩
        rw [hsiN]; exact cg_type_node hok hjn
      case hacc =>
        simp only [ConLecheX86.F2.Prove.F11.G0.stripPisBodyC, ConLecheX86.F2.Prove.F11.G0.stripBodyC, ConLecheX86.F2.Prove.F11.G0.ArenaAcc, callEntry, MachineData.noMem, Reg64s.get64,
          Reg64s.set64]
        exact ⟨hA', RdOK.of_wr hR2⟩
      case hstk =>
        simp only [Reg64s.get64, StackAt]
        refine ⟨hr64.within ?_, hw64.within ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hend =>
        intro _ _ _ h _; exact h.elim
      case hret =>
        intro s' hres
        simp only [ConLecheX86.F2.Prove.F11.G0.stripPisBodyC, ConLecheX86.F2.Prove.F11.G0.stripBodyC, callEntry, afterCall, MachineData.noMem, Reg64s.get64,
          Reg64s.set64] at hres
        obtain ⟨r, hrun, hrax⟩ := hres
        rw [hdiN, hsiN] at hrun
        have hbody := cg_strip_body hok.arena.1.toWF (cg_type_node hok hjn) hrun
        rw [hbody] at hrax
        simp only [ConLecheX86.F2.Prove.F11.G0.stripPisBodyC, ConLecheX86.F2.Prove.F11.G0.stripBodyC, ConLecheX86.F2.Prove.F11.G0.BCells, ConLecheX86.F2.Prove.F11.G0.Arena, callEntry, afterCall, MachineData.noMem,
          Reg64s.get64, Reg64s.set64, memRegion_zero, emp_sepConj]
        have hcs : (cgStripP (IndCtx.store x.s) (x.nP + (x.ctors.getD j default).2)
              (x.ctors.getD j default).1.type = none ∧ s'.regs.rax.toBitVec.toNat = 0) ∨
            (∃ b : Nat, cgStripP (IndCtx.store x.s) (x.nP + (x.ctors.getD j default).2)
              (x.ctors.getD j default).1.type = some b ∧
              s'.regs.rax.toBitVec.toNat = b ∧ 1 ≤ b ∧ b < 2 ^ 32 ∧ ((IndCtx.store x.s).viewE? b).isSome) := by
          revert hrax
          cases hs : cgStripP (IndCtx.store x.s) (x.nP + (x.ctors.getD j default).2)
              (x.ctors.getD j default).1.type with
          | none => intro hrax; exact Or.inl ⟨rfl, hrax⟩
          | some b =>
            intro hrax
            have hvb := cgStripP_node hok.arena.1.toWF (cg_type_node hok hjn) hs
            obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hvb
            obtain ⟨h1, -, h3⟩ := cgNode_span hok.arena.1 hok.arena.2 hv
            refine Or.inr ⟨b, rfl, hrax, h1, ?_, hvb⟩
            cgomega
        xrun hk
        ·
          obtain ⟨hnone, hr0⟩ | ⟨b, hsb, hrb, hb1, hb2, hvb⟩ := hcs
          · exfalso
            have := ConLecheX86.Prove.F11.Blk.ne32_nat ‹(BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false› (by lia)
            simp only [BitVec.toNat_ofNat] at this; lia
          xcut .head
          · refine ⟨?_, ?_, hk1, ?_, ?_⟩
            · unfold Pre1 PreC
              refine ⟨⟨hT, hal, h14, h15, rfl, hkept, hbx, hok, hlo, hacc0, hroom⟩, ?_, ?_⟩
              · show s.regs.r13.toBitVec.toNat ≤ x.nC; lia
              · show s.regs.r12.toBitVec = x.bb + BitVec.ofNat 64 (8 * x.recW s.regs.r13.toBitVec.toNat)
                rw [hjq]; exact h12
            · show s.regs.r13.toBitVec.toNat < x.nC; lia
            · show ((IndCtx.store x.s).viewE? s'.regs.rax.toBitVec.toNat).isSome
              rw [hrb]; exact hvb
            · show cgHeadOf x s.regs.r13.toBitVec.toNat =
                some (cgAppFnP (IndCtx.store x.s) s'.regs.rax.toBitVec.toNat)
              rw [hjq, hrb, cgHeadOf, hsb]; rfl
          · simp only [hjq, Body1, Frame, Mem0, Pad, IbRoom]
            rw [wordsRO_split x.bb x.bw (x.recW j), hlt, ← h12]
            xsep hm
          · show _ < _
            simp only [hjq, hrb, W1]; lia
        ·
          obtain ⟨hnone, hr0⟩ | ⟨b, hsb, hrb, hb1, hb2, hvb⟩ := hcs
          · xcut .st
            · refine ⟨?_, ?_, ?_⟩
              · unfold Pre1 PreC
                refine ⟨⟨hT, hal, h14, h15, rfl, hkept, hbx, hok, hlo, hacc0, hroom⟩, ?_, ?_⟩
                · show s.regs.r13.toBitVec.toNat ≤ x.nC; lia
                · show s.regs.r12.toBitVec = x.bb + BitVec.ofNat 64 (8 * x.recW s.regs.r13.toBitVec.toNat)
                  rw [hjq]; exact h12
              · show s.regs.r13.toBitVec.toNat < x.nC; lia
              · show (BitVec.setWidth 64 (BitVec.setWidth 32 (x.hdr.getD 0 0#64))).toNat = x.code s.regs.r13.toBitVec.toNat
                rw [k_val, hjq, code_eq, if_neg hk1, cgHeadOf, hnone]; rfl
            · simp only [hjq, Body1, Frame, Mem0, Pad, IbRoom]
              rw [wordsRO_split x.bb x.bw (x.recW j), hlt, ← h12]
              xsep hm
            · show _ < _
              simp only [hjq, W1]; lia
          · exfalso
            have := ConLecheX86.Prove.F11.Blk.eq32_nat ‹BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32› (by lia)
            simp only [BitVec.toNat_ofNat] at this; lia
  · xrun hk
    all_goals first
      | (exfalso; have := ConLecheX86.Prove.F11.Blk.ult64_nat (by lia) ‹s.regs.r13.toBitVec.ult (BitVec.ofNat 64 x.nC) = true›; lia)
      | skip
    have hjN : j = x.nC := by lia
    xcut .m
    · refine ⟨⟨hT, hal, h14, h15, hdf, hkept, hbx, hok, hlo, hacc0, hroom⟩, ?_, ?_, ?_, ?_⟩
      · show (0#64).toNat ≤ x.k; simp
      · show (0#64).toNat = x.ctor0 (0#64).toNat; simp [cg_ctor0_zero]
      · show x.hdr.getD 7 0#64 = x.hdr.getD 7 0 + BitVec.ofNat 64 (24 * x.ctor0 (0#64).toNat)
        simp [cg_ctor0_zero]
      · rfl
    · simp only [Body2, Frame, Mem0, Pad, IbRoom]
      rw [hjN, Nat.sub_self, Nat.mul_zero, memRegion_zero] at hm
      simp only [cgMsDone_zero, cgCsDone_zero_zero, cg_ctor0_zero, pointsToWords64_nil, Nat.mul_zero,
        Nat.sub_zero, BitVec.add_zero]
      xsep hm
    · show _ < _; simp only [W1]; lia

end ConLecheX86.F2.Prove.F11.Blk
