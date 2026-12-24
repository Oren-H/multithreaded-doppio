import ConLecheX86.Prove.F1.PaIndResCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
  ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1 (end_mem)

namespace ConLecheX86.Prove.F1.PaIndRes

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Apply

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_ct {k0 : Nat} (hk : XInfixAt code k0) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (k : Nat) :
    (cuts x R ra t).Region (iresC.Outcome 32 x R ra t) (.ct k) := by
  xenter hk
  obtain ⟨⟨hsp, h12, h13, h14, h15, hdf, hkept, hargs, hacc, hstk, hal⟩, hkC, hD, hbx, hbp, hdx, hsi, hr8, hr9⟩ :=
    hpre
  have hargs0 := hargs
  obtain ⟨hLRl, hL2, hL3, hL4, hL5, hL6, hL7, hT, hC, hR, hU, hLay, hnm, hex, hcap, hiw, hlw, hrw⟩ := hargs0
  have hacc0 := hacc
  obtain ⟨hS, hNM, hEX, hLR, hIB, hLB, hRB⟩ := hacc0
  rw [← h14] at hS
  rw [← h12] at hLR
  have hcl := hnm.len
  have hcle := hex.len
  simp only [LoopMem, Cells, IdCells]
  rw [← h14, ← h12]
  by_cases hkk : k = x.cts.length
  · subst hkk
    have hbp0 : s.regs.rbp.toBitVec = 0#64 := by rw [hbp, Nat.sub_self]
    xrun hk
    xcut (.rc 0)
    · exact ⟨⟨hsp, h12, h13, h14, h15, hdf, hkept, hargs, hacc, hstk, hal⟩, Nat.zero_le _, hD,
        by simpa using hL6, by simpa using hL7⟩
    · rw [RWs_zero]
      simp only [LoopMem, Cells, IdCells]
      rw [← h14, ← h12]
      xsep hm
    · omega
  · have hkl : k < x.cts.length := by omega
    have hbp0 : s.regs.rbp.toBitVec ≠ 0#64 := by
      rw [hbp]; intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hC.1; omega)] at this
      simp at this; omega
    have hq : x.oc + 10 * k + 10 ≤ (IWs x x.tys.length k 0).length := by
      rw [IWs, sel_length]; have := hC.1; omega
    rw [win_split x.ib (IWs x x.tys.length k 0) (x.oc + 10 * k) 10 hq, ← hbx, iws_blk_ct hLay hkl]
    obtain ⟨blk, hblk⟩ : ∃ b, b = (x.IW.drop (x.oc + 10 * k)).take 10 := ⟨_, rfl⟩
    rw [← hblk]
    have hbl : blk.length = 10 := by
      rw [hblk, List.length_take, List.length_drop]; have := hC.1; omega
    have hbR : WrOK s.regs.rbx.toBitVec 80 := by
      rw [hbx]; exact hIB.sub _ _ (by have := hC.1; omega)
    have hb : ∀ f, f < 10 → blk.getD f 0#64 = x.iw (x.oc + 10 * k + f) := fun f hf => by
      rw [hblk]; exact getD_win hf
    have hb0' : blk.getD 0 0#64 = x.iw (x.oc + 10 * k) := hb 0 (by omega)
    xrun hk
    · have hz : BitVec.setWidth 8 (blk.getD 0 0#64) &&& 1#8 = 0#8 := by assumption
      have hz' := (byte_bit0 _).1 hz
      rw [hb0'] at hz'
      xcut (.ctb k)
      · refine ⟨⟨hsp, h12, h13, h14, h15, hdf, hkept, hargs, hacc, hstk, hal⟩, hkl, hD, hbx, hbp, hdx, hsi,
          hr8, hr9, fun hsh => ?_⟩
        obtain ⟨h8, h7⟩ := shr32_or hsh
        refine ⟨?_, ?_, fun h0 => ?_⟩
        · rw [← hb 8 (by omega)]; exact shr32_lt h8
        · rw [← hb 7 (by omega)]; exact shr32_lt h7
        · rw [hz'] at h0; exact absurd h0 (by decide)
      · simp only [LoopMem, Cells, IdCells]
        rw [← h14, ← h12, iws_mem_ct0 hLay hkl hq, ← hbx, ← hblk]
        xsep hm
      · omega
    · xcut (.ctb k)
      · refine ⟨⟨hsp, h12, h13, h14, h15, hdf, hkept, hargs, hacc, hstk, hal⟩, hkl, hD, hbx, hbp, hdx, hsi,
          hr8, hr9, fun hsh => ?_⟩
        obtain ⟨h87, h1⟩ := shr32_or hsh
        obtain ⟨h8, h7⟩ := shr32_or h87
        refine ⟨?_, ?_, fun _ => ?_⟩
        · rw [← hb 8 (by omega)]; exact shr32_lt h8
        · rw [← hb 7 (by omega)]; exact shr32_lt h7
        · rw [← hb 1 (by omega)]; exact shr32_lt h1
      · simp only [LoopMem, Cells, IdCells]
        rw [← h14, ← h12, iws_mem_ct0 hLay hkl hq, ← hbx, ← hblk]
        xsep hm
      · omega

set_option maxHeartbeats 4000000 in
theorem r_ctb {k0 : Nat} (hk : XInfixAt code k0) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData)
    (k : Nat) : (cuts x R ra t).Region (iresC.Outcome 32 x R ra t) (.ctb k) := by
  xenter hk
  obtain ⟨⟨hsp, h12, h13, h14, h15, hdf, hkept, hargs, hacc, hstk, hal⟩, hkl, hD, hbx, hbp, hdx, hsi, hr8, hr9,
    hcnt⟩ := hpre
  have hargs0 := hargs
  obtain ⟨hLRl, hL2, hL3, hL4, hL5, hL6, hL7, hT, hC, hR, hU, hLay, hnm, hex, hcap, hiw, hlw, hrw⟩ := hargs0
  have hacc0 := hacc
  obtain ⟨hS, hNM, hEX, hLR, hIB, hLB, hRB⟩ := hacc0
  rw [← h14] at hS
  rw [← hsi] at hNM
  have hcl := hnm.len
  simp only [LoopMem, Cells, IdCells]
  rw [← h14, ← h12, ← hsi]
  have hq : x.oc + 10 * k + 10 ≤ (IWs x x.tys.length k 0).length := by
    rw [IWs, sel_length]; have := hC.1; omega
  rw [iws_mem_ct0 hLay hkl hq, ← hbx]
  obtain ⟨blk, hblk⟩ : ∃ b, b = (x.IW.drop (x.oc + 10 * k)).take 10 := ⟨_, rfl⟩
  rw [← hblk]
  have hbl : blk.length = 10 := by
    rw [hblk, List.length_take, List.length_drop]; have := hC.1; omega
  have hbR : WrOK s.regs.rbx.toBitVec 80 := by
    rw [hbx]; exact hIB.sub _ _ (by have := hC.1; omega)
  have hb : ∀ f, f < 10 → blk.getD f 0#64 = x.iw (x.oc + 10 * k + f) := fun f hf => by
    rw [hblk]; exact getD_win hf
  have hb0' : blk.getD 0 0#64 = x.iw (x.oc + 10 * k) := hb 0 (by omega)
  xstep 8
  · xend; simp only [← SepProp.sepConj_assoc] at hm
    exact Or.inr ⟨⟨GiveUp.decline, h14, h15, hdf, hkept⟩, end_left hm⟩
  · have hsh : s.regs.rax.toBitVec >>> 32 = 0#64 := by assumption
    have hz : BitVec.setWidth 8 (blk.getD 0 0#64) &&& 2#8 = 0#8 := by assumption
    have hbit : (x.iw (x.oc + 10 * k)).toNat.testBit 1 = false := by rw [← hb0']; exact (byte_bit1 _).1 hz
    xcut (.ctn k)
    · exact ⟨⟨hsp, h12, h13, h14, h15, hdf, hkept, hargs, hacc, hstk, hal⟩, hkl, hD, hbx, hbp, hdx, hsi,
        hr8, hr9, hcnt hsh, fun h => by rw [hbit] at h; exact absurd h (by decide)⟩
    · simp only [LoopMem, Cells, IdCells]
      rw [← h14, ← h12, ← hsi, iwc_nobit hbit, iws_mem_ct0 hLay hkl hq, ← hbx, ← hblk]
      xsep hm
    · omega
  · xend; simp only [← SepProp.sepConj_assoc] at hm
    exact Or.inr ⟨⟨by first | exact ConLecheX86.Prove.Exit.GiveUp.reject | exact ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, hdf, hkept⟩, end_left hm⟩
  · have hsh : s.regs.rax.toBitVec >>> 32 = 0#64 := by assumption
    have hz0 : (BitVec.setWidth 8 (blk.getD 0 0#64) &&& 2#8 == 0#8) = false := by assumption
    have hz : ¬ (BitVec.setWidth 8 (blk.getD 0 0#64) &&& 2#8 = 0#8) := by
      intro h; rw [h] at hz0; exact absurd hz0 (by decide)
    have hbit : (x.iw (x.oc + 10 * k)).toNat.testBit 1 = true := by
      rw [← hb0']
      cases h : (blk.getD 0 0#64).toNat.testBit 1
      · exact absurd ((byte_bit1 _).2 h) hz
      · rfl
    have hn0 : (blk.getD 2 0#64).toNat < x.m.cap := by
      have h : (blk.getD 2 0#64).ult s.regs.rdx.toBitVec = true := by assumption
      rw [hdx] at h
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h; omega
    have hi4 : ((blk.getD 2 0#64) * 4#64).toNat = 4 * (blk.getD 2 0#64).toNat := PaLps.mul4_toNat (by omega)
    xrun hk
    · xend; simp only [← SepProp.sepConj_assoc] at hm
      exact Or.inr ⟨⟨GiveUp.reject, h14, h15, by first | exact hdf | rfl, hkept⟩, end_left hm⟩
    all_goals have hz4 := bnd_of hi4 hn0 (by assumption)
    xcut (.ctn k)
    · exact ⟨⟨hsp, h12, h13, h14, h15, hdf, hkept, hargs, hacc, hstk, hal⟩, hkl, hD, hbx, hbp, hdx, hsi,
        hr8, hr9, hcnt hsh, fun _ => by rw [← hb 2 (by omega)]; exact hz4⟩
    · have hv0 : BitVec.setWidth 64 (x.m.nm.cells.getD (BitVec.toNat (blk.getD 2 0#64 * 4#64) / 4) 0#32) =
          rsN x (x.IW.getD (x.oc + 10 * k + 2) 0#64) := by
        rw [hi4, show 4 * (blk.getD 2 0#64).toNat / 4 = (blk.getD 2 0#64).toNat by omega, hb 2 (by omega)]
        rfl
      rw [hv0, hblk] at hm
      simp only [LoopMem, Cells, IdCells]
      rw [← h14, ← h12, ← hsi, iwc_mem_bit hLay hkl hq hbit, ← hbx]
      xsep hm
    · omega

end ConLecheX86.Prove.F1.PaIndRes
