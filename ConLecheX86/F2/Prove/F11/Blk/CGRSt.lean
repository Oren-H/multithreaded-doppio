import ConLecheX86.F2.Prove.F11.Blk.CGCuts
import ConLecheX86.F2.Prove.F11.Blk.CGCode
import ConLecheX86.F2.Prove.F11.Blk.CGModel
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Blk.CGRSt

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

omit [XHost] in
theorem codes_step (x : CGArgs σ) (a r : BitVec 64) (j : Nat) (hr : r.toNat = j) (v : BitVec 32)
    (hv : v = BitVec.ofNat 32 (x.code j)) :
    IbList a (cgCodes32 x (j + 1)) = (IbList a (cgCodes32 x j) ∗ ((a + r * 4#64) ↦₃₂ v)) := by
  have e : cgCodes32 x (j + 1) = cgCodes32 x j ++ [BitVec.ofNat 32 (x.code j)] := by
    simp only [cgCodes32, List.range_succ, List.map_append, List.map_cons, List.map_nil]
  have hl : (cgCodes32 x j).length = j := by simp [cgCodes32]
  have ea : a + BitVec.ofNat 64 (4 * j) = a + r * 4#64 := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_mul, hr]; lia
  rw [e, IbList, WordList.words32_append, hl, ea, hv, X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil,
    sepConj_emp]

set_option maxHeartbeats 4000000 in
theorem r_st {k : Nat} (hk : XInfixAt code k) (x : CGArgs σ) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region ((ctorGroupsC σ).Outcome 0 x R ra t) .st := by
  xenter hk
  obtain ⟨⟨⟨hT, hal, h14, h15, hdf, hkept, hbx, hok, hlo, hacc, hroom⟩, hjle, h12⟩, hj, hax⟩ := hpre
  obtain ⟨j, hjq⟩ : ∃ j, s.regs.r13.toBitVec.toNat = j := ⟨_, rfl⟩
  rw [hjq] at hjle h12 hj hax
  simp only [hjq, Body1, Frame, Mem0, Pad, IbRoom]
  rw [ConLecheX86.Prove.F11.Blk.mr4_split x.top s.regs.r13.toBitVec j x.nC hjq hj (by lia)]
  have hacc0 := hacc
  simp only [ctorGroupsC, MachineData.noMem] at hacc
  obtain ⟨hA, hP, hPw, hMr, hMw, hCw, hNr, hBBr, hBr, ⟨hR1, hR2, hR3, hR4⟩, hsa⟩ := hacc
  have hTn := t.regs.rsp.toBitVec.isLt
  have hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 56#64 := by rw [hT]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have ⟨hr56, hw56⟩ := StackArea.guard (slack := 56) hsa (by lia)
  rw [← hsp, show 56 + 8 = 64 from rfl] at hr56 hw56
  xrun hk
  have hj1 : (s.regs.r13.toBitVec + 1#64).toNat = j + 1 := by
    rw [BitVec.toNat_add, hjq]; simp only [BitVec.toNat_ofNat]; lia
  xcut .p1
  · unfold Pre1 PreC
    refine ⟨⟨hT, hal, h14, h15, hdf, hkept, hbx, hok, hlo, hacc0, hroom⟩, ?_, ?_⟩
    · dsimp only; rw [hj1]; lia
    · dsimp only; rw [hj1, h12, BitVec.add_assoc, show (32#64) = BitVec.ofNat 64 32 from rfl, BitVec.ofNat_add_ofNat]
      congr 2
  · simp only [hj1, Body1, Frame, Mem0, Pad, IbRoom]
    rw [codes_step x x.top s.regs.r13.toBitVec j hjq _ (ConLecheX86.Prove.F11.Blk.setWidth_code hax)]
    xsep hm
  · rw [hj1]; simp only [W1]; lia

end ConLecheX86.F2.Prove.F11.Blk
