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
import ConLecheX86.F2.Store.WordsAt2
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
theorem r_head {k : Nat} (hk : XInfixAt code k) (x : CGArgs σ) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region ((ctorGroupsC σ).Outcome 0 x R ra t) .head := by
  xenter hk
  obtain ⟨⟨⟨hT, hal, h14, h15, hdf, hkept, hbx, hok, hlo, hacc, hroom⟩, hjle, h12⟩, hj, hk1, hnode, hhd⟩ := hpre
  have hacc0 := hacc
  simp only [ctorGroupsC, MachineData.noMem] at hacc
  obtain ⟨hA, hP, hPw, hMr, hMw, hCw, hNr, hBBr, hBr, ⟨hR1, hR2, hR3, hR4⟩, hsa⟩ := hacc
  have hTn := t.regs.rsp.toBitVec.isLt
  have hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 56#64 := by rw [hT]; bv_omega
  have ⟨hr56, hw56⟩ := StackArea.guard (slack := 56) hsa (by omega)
  rw [← hsp, show 56 + 8 = 64 from rfl] at hr56 hw56
  rw [← h15] at hA
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hnode
  have hA' : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hA
  have hlen : x.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.2.len]; exact hok.arena.1.cap_le
  obtain ⟨hc1, hc3, -⟩ := cgNode_span hok.arena.1 hok.arena.2 hv
  have hhl : x.hdr.length = 9 := hok.hdr_len
  rw [← hbx] at hP hPw
  rw [← h14] at hBBr hR1 hR2 hR3
  have hc3' : s.regs.rax.toBitVec.toNat + 3 ≤ x.img.us.length := hc3
  have hb0 : s.regs.rax.toBitVec.toNat < x.img.us.length := by omega
  have hb1 : s.regs.rax.toBitVec.toNat + 1 < x.img.us.length := by omega
  have htag := tag8 hok.arena.2 hv
  have hcur := hhd
  simp only [Body1, Frame, Mem0, Pad, IbRoom]
  xrun hk
  ·
    rename_i h5
    rw [htag] at h5
    obtain ⟨f, a, rfl⟩ := tag_app.1 h5
    obtain ⟨hf, hfn, hf3⟩ := cgNode_app hok.arena.1 hok.arena.2 hv
    have hf3' := hf3
    dsimp only [ConLecheX86.Model.Handle] at hf3'
    have hraxf : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rax.toBitVec.toNat + 1) 0#32)).toNat = f := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by
        have := (x.img.us.getD (s.regs.rax.toBitVec.toNat + 1) 0#32).isLt; omega)]
      exact hf
    xcut .head
    · unfold Pre1 PreC
      dsimp only
      rw [hraxf, ← cgAppFnP_app hok.arena.1.toWF hv]
      exact ⟨⟨⟨hT, hal, h14, h15, hdf, hkept, hbx, hok, hlo, hacc0, hroom⟩, hjle, h12⟩, hj, hk1, hfn, hcur⟩
    · simp only [Body1, Frame, Mem0, Pad, IbRoom]
      xsep hm
    · rw [hraxf]; simp only [W1]; omega
  ·
    rename_i h5 h4
    have h4' := h4
    rw [htag] at h4' h5
    obtain ⟨n, us, rfl⟩ := tag_const.1 h4'
    obtain ⟨hn, hus, hb4⟩ := cgNode_const hok.arena.1 hok.arena.2 hv
    have hb2 : s.regs.rax.toBitVec.toNat + 2 < x.img.us.length := by omega
    have hb3 : s.regs.rax.toBitVec.toNat + 3 < x.img.us.length := Nat.lt_of_succ_le hb4
    xrun hk
    ·
      rename_i hlv _
      have hus' : us = x.lvls := by rw [← hus, hlv]
      have hrdx : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat = n := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by
          have := (x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32).isLt; omega)]
        exact hn
      have hh : cgAppFnP (IndCtx.store x.s) s.regs.rax.toBitVec.toNat = s.regs.rax.toBitVec.toNat :=
        cgAppFnP_not_app hv (fun f a h => nomatch h)
      have hkl : x.k < 2 ^ 16 := by have := hok.nT; omega
      xcut .find
      · unfold Pre1 PreC
        dsimp only
        rw [hrdx]
        refine ⟨⟨⟨hT, hal, h14, h15, hdf, hkept, hbx, hok, hlo, hacc0, hroom⟩, hjle, h12⟩, hj, hk1, ?_, ?_, rfl,
          Nat.zero_le _, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
        · rw [hcur, hh]
        · rw [hv, hus']
      · simp only [Body1, Frame, Mem0, Pad, IbRoom]
        xsep hm
      · simp only [W1]; omega
    ·
      rename_i hlv
      have hus' : us ≠ x.lvls := by
        intro he
        have e : x.img.us.getD (s.regs.rax.toBitVec.toNat + 3) 0#32 = BitVec.setWidth 32 (x.hdr.getD 3 0#64 >>> 32) :=
          BitVec.eq_of_toNat_eq (by rw [hus, he])
        rw [e] at hlv; simp at hlv
      have hcode : x.code s.regs.r13.toBitVec.toNat = x.k := by
        rw [code_of_head x hk1 (hcur.trans (by rw [cgAppFnP_not_app hv (fun f a h => nomatch h)])),
          ConLecheX86.Prove.F11.Blk.memberIdx_const hv, show (us == x.lvls) = false from by simpa using hus']
        rfl
      xcut .st
      · unfold Pre1 PreC
        dsimp only
        rw [k_val, hcode]
        exact ⟨⟨⟨hT, hal, h14, h15, hdf, hkept, hbx, hok, hlo, hacc0, hroom⟩, hjle, h12⟩, hj, rfl⟩
      · simp only [Body1, Frame, Mem0, Pad, IbRoom]
        xsep hm
      · simp only [W1]; omega
  ·
    rename_i h5 h4
    rw [htag] at h4 h5
    have hcode : x.code s.regs.r13.toBitVec.toNat = x.k := by
      rw [code_of_head x hk1 (hcur.trans (by rw [cgAppFnP_not_app hv (ConLecheX86.Prove.F11.Blk.not_app_of h5)])),
        ConLecheX86.Prove.F11.Blk.memberIdx_not_const hv (ConLecheX86.Prove.F11.Blk.not_const_of h4)]
      rfl
    xcut .st
    · unfold Pre1 PreC
      dsimp only
      rw [k_val, hcode]
      exact ⟨⟨⟨hT, hal, h14, h15, hdf, hkept, hbx, hok, hlo, hacc0, hroom⟩, hjle, h12⟩, hj, rfl⟩
    · simp only [Body1, Frame, Mem0, Pad, IbRoom]
      xsep hm
    · simp only [W1]; omega

end ConLecheX86.F2.Prove.F11.Blk
