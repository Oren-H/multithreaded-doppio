import ConLecheX86.F2.Prove.F11.Blk.CGFacts
import ConLecheX86.F2.Prove.F11.Blk.CGCode
import ConLecheX86.F2.Prove.F11.Blk.CGCuts
import ConLecheX86.F2.Prove.F11.Blk.CGModel
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Blk.CGFacts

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

set_option maxHeartbeats 4000000 in
theorem r_find {k : Nat} (hk : XInfixAt code k) (x : CGArgs σ) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region ((ctorGroupsC σ).Outcome 0 x R ra t) .find := by
  xenter hk
  obtain ⟨⟨⟨hT, hal, h14, h15, hdf, hkept, hbx, hok, hlo, hacc, hroom⟩, hjle, h12⟩, hj, hk1, hhd, hv, hsi, hik,
    hpre⟩ := hpre
  have hacc0 := hacc
  simp only [ctorGroupsC, MachineData.noMem] at hacc
  obtain ⟨hA, hP, hPw, hMr, hMw, hCw, hNr, hBBr, hBr, ⟨hR1, hR2, hR3, hR4⟩, hsa⟩ := hacc
  have hTn := t.regs.rsp.toBitVec.isLt
  have hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 56#64 := by rw [hT]; bv_omega
  have ⟨hr56, hw56⟩ := StackArea.guard (slack := 56) hsa (by omega)
  rw [← hsp, show 56 + 8 = 64 from rfl] at hr56 hw56
  have hhl : x.hdr.length = 9 := hok.hdr_len
  have hnl : x.nms.length = x.k := hok.nms_len
  rw [← hbx] at hP hPw
  rw [← hsi] at hNr
  have hkl : x.k < 2 ^ 16 := by have := hok.nT; omega
  simp only [Body1, Frame, Mem0, Pad, IbRoom]
  rw [← hsi]
  have hkv : (x.hdr.getD 0 0#64).toNat % 2 ^ 32 = x.k := by rw [ConLecheX86.F2.Prove.F11.Blk.CGArgs.k, ConLecheX86.Prove.F11.Blk.lo32_eq]
  obtain ⟨hn32, -⟩ := cgNode_const hok.arena.1 hok.arena.2 hv
  have hrdx : s.regs.rdx.toBitVec.toNat < 2 ^ 32 := by rw [← hn32]; exact (x.img.us.getD _ 0).isLt
  have hcode := code_of_head x hk1 hhd
  rw [ConLecheX86.Prove.F11.Blk.memberIdx_const hv, show (x.lvls == x.lvls) = true from beq_self_eq_true _] at hcode
  have hrcx : s.regs.rcx.toBitVec.toNat % 2 ^ 32 = s.regs.rcx.toBitVec.toNat := by omega
  by_cases hi : s.regs.rcx.toBitVec.toNat < x.k
  · have hb : s.regs.rcx.toBitVec.toNat < x.nms.length := by omega
    xrun hk
    ·
      rename_i _ hne
      have hne' := ConLecheX86.Prove.F11.Blk.ne32_nat hne hrdx
      have hc1 : (s.regs.rcx.toBitVec + 1#64).toNat = s.regs.rcx.toBitVec.toNat + 1 := by
        rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      xcut .find
      · unfold Pre1 PreC
        dsimp only
        rw [hc1]
        refine ⟨⟨⟨hT, hal, h14, h15, hdf, hkept, hbx, hok, hlo, hacc0, hroom⟩, hjle, h12⟩, hj, hk1, hhd, hv, hsi,
          by omega, fun i hi' => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h | h
        · exact hpre i h
        · subst h; rw [names_getD x hb]; exact hne'
      · simp only [Body1, Frame, Mem0, Pad, IbRoom]
        rw [← hsi]
        xsep hm
      · rw [hc1]; simp only [W1]; omega
    ·
      rename_i hge
      rw [ConLecheX86.Prove.F11.Blk.ult32_false, hkv, hrcx] at hge
      exact absurd hi hge
    ·
      rename_i _ heq
      have heq' := ConLecheX86.Prove.F11.Blk.eq32_nat heq hrdx
      have hfi : x.names.findIdx? (· == s.regs.rdx.toBitVec.toNat) = some s.regs.rcx.toBitVec.toNat :=
        cg_findIdx_some (by rw [names_length]; exact hb) hpre (by rw [names_getD x hb]; exact heq')
      rw [hfi] at hcode
      xcut .st
      · unfold Pre1 PreC
        dsimp only
        rw [ConLecheX86.Prove.F11.Blk.w32_nat (by omega), hcode]
        exact ⟨⟨⟨hT, hal, h14, h15, hdf, hkept, hbx, hok, hlo, hacc0, hroom⟩, hjle, h12⟩, hj, rfl⟩
      · simp only [Body1, Frame, Mem0, Pad, IbRoom]
        rw [← hsi]
        xsep hm
      · simp only [W1]; omega
  · xrun hk
    · rename_i hlt
      rw [ConLecheX86.Prove.F11.Blk.ult32, hkv, hrcx] at hlt
      exact absurd hlt hi
    ·
      have hrk : s.regs.rcx.toBitVec.toNat = x.k := by omega
      have hfi : x.names.findIdx? (· == s.regs.rdx.toBitVec.toNat) = none :=
        cg_findIdx_none (fun i hi' => hpre i (by rw [names_length, hnl] at hi'; omega))
      rw [hfi] at hcode
      xcut .st
      · unfold Pre1 PreC
        dsimp only
        rw [k_val, hcode]
        exact ⟨⟨⟨hT, hal, h14, h15, hdf, hkept, hbx, hok, hlo, hacc0, hroom⟩, hjle, h12⟩, hj, rfl⟩
      · simp only [Body1, Frame, Mem0, Pad, IbRoom]
        rw [← hsi]
        xsep hm
      · simp only [W1]; omega

end ConLecheX86.F2.Prove.F11.Blk
