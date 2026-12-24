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
theorem r_ctn {k0 : Nat} (hk : XInfixAt code k0) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData)
    (k : Nat) : (cuts x R ra t).Region (iresC.Outcome 32 x R ra t) (.ctn k) := by
  xenter hk
  obtain ⟨⟨hsp, h12, h13, h14, h15, hdf, hkept, hargs, hacc, hstk, hal⟩, hkl, hD, hbx, hbp, hdx, hsi, hr8, hr9,
    hcnt, hind⟩ := hpre
  have hargs0 := hargs
  obtain ⟨hLRl, hL2, hL3, hL4, hL5, hL6, hL7, hT, hC, hR, hU, hLay, hnm, hex, hcap, hiw, hlw, hrw⟩ := hargs0
  have hacc0 := hacc
  obtain ⟨hS, hNM, hEX, hLR, hIB, hLB, hRB⟩ := hacc0
  rw [← h14] at hS
  rw [← hsi] at hNM
  rw [← hr9] at hEX
  have hcl := hnm.len
  have hcle := hex.len
  simp only [LoopMem, Cells, IdCells]
  rw [← h14, ← h12, ← hsi, ← hr9]
  have hlen := hC.1
  have hq : x.oc + 10 * k + 10 ≤ (IWc x k).length := by rw [IWc, sel_length]; omega
  rw [win_split x.ib (IWc x k) (x.oc + 10 * k) 10 hq, ← hbx]
  obtain ⟨blk, hblk⟩ : ∃ b, b = ((IWc x k).drop (x.oc + 10 * k)).take 10 := ⟨_, rfl⟩
  rw [← hblk]
  have hbl : blk.length = 10 := by
    rw [hblk, List.length_take, List.length_drop, IWc, sel_length]; omega
  have hbR : WrOK s.regs.rbx.toBitVec 80 := by
    rw [hbx]; exact hIB.sub _ _ (by omega)
  have hb6 : blk.getD 6 0#64 = x.iw (x.oc + 10 * k + 6) := by
    rw [hblk, getD_win (n := 10) (f := 6) (by omega)]
    refine sel_getD_none (fun h => ?_) (fun h => ?_)
    · rcases h with h | ⟨h, -⟩
      · have := (nmask_ct hLay hkl (f := 6) (by omega) (Nat.le_refl _) (Nat.zero_le _)).1 h; omega
      · omega
    · have := (emask_ct hLay hkl (f := 6) (by omega) (Nat.le_refl _) (Nat.zero_le _)).1 h; omega
  have hb9 : blk.getD 9 0#64 = x.iw (x.oc + 10 * k + 9) := by
    rw [hblk, getD_win (n := 10) (f := 9) (by omega)]
    refine sel_getD_none (fun h => ?_) (fun h => ?_)
    · rcases h with h | ⟨h, -⟩
      · have := (nmask_ct hLay hkl (f := 9) (by omega) (Nat.le_refl _) (Nat.zero_le _)).1 h; omega
      · omega
    · have := (emask_ct hLay hkl (f := 9) (by omega) (Nat.le_refl _) (Nat.zero_le _)).1 h; omega
  have F := fun (_ : Unit) => And.intro hsp <| And.intro h12 <| And.intro h13 <| And.intro h14 <| And.intro h15 <|
    And.intro hdf <| And.intro hkept <| And.intro hargs <| And.intro hacc <| And.intro hstk <| And.intro hal <|
    And.intro hD <| And.intro hbx <| And.intro hbp <| And.intro hdx <| And.intro hsi <| And.intro hr8 <|
    And.intro hr9 <| And.intro hcnt <| And.intro hind <| And.intro hlen <| And.intro hiw <| And.intro hLay <|
    And.intro hblk <| And.intro hb6 hb9
  have G := And.intro hbl <| And.intro hcl <| And.intro hcle hcap
  clear hsp h12 h13 h14 h15 hdf hkept hargs hacc hstk hal hD hbx hbp hdx hsi hr8 hr9 hcnt hind hlen hiw hLay hblk
    hb6 hb9 hLRl hL2 hL3 hL4 hL5 hL6 hL7 hT hC hR hU hnm hex hcap hlw hrw hLR hIB hLB hRB hcl hcle hbl hq
  xrun hk
  · obtain ⟨-, -, -, h14, h15, hdf, hkept, -⟩ := F ()
    xend; simp only [← SepProp.sepConj_assoc] at hm
    exact Or.inr ⟨⟨by first | exact ConLecheX86.Prove.Exit.GiveUp.reject | exact ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, hdf, hkept⟩, end_left hm⟩
  have hn1 : (blk.getD 6 0#64).toNat < x.m.cap := by
    have h : (blk.getD 6 0#64).ult s.regs.rdx.toBitVec = true := by assumption
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hdx, -⟩ := F ()
    rw [hdx] at h
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h; omega
  have hi4 : ((blk.getD 6 0#64) * 4#64).toNat = 4 * (blk.getD 6 0#64).toNat := PaLps.mul4_toNat (by omega)
  have G1 := And.intro hn1 hi4
  clear hn1 hi4
  xrun hk
  · obtain ⟨-, -, -, h14, h15, hdf, hkept, -⟩ := F ()
    xend; simp only [← SepProp.sepConj_assoc] at hm
    exact Or.inr ⟨⟨GiveUp.reject, h14, h15, by first | exact hdf | rfl, hkept⟩, end_left hm⟩
  all_goals have hz4 := bnd_of G1.2 G1.1 (by assumption)
  · obtain ⟨-, -, -, h14, h15, hdf, hkept, -⟩ := F ()
    xend; simp only [← SepProp.sepConj_assoc] at hm
    exact Or.inr ⟨⟨by first | exact ConLecheX86.Prove.Exit.GiveUp.reject | exact ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, hdf, hkept⟩, end_left hm⟩
  have hs9 : ∀ v, (blk.set 6 v).getD 9 0#64 = blk.getD 9 0#64 := fun v => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set]; simp
  rw [hs9]
  have hn2 : (blk.getD 9 0#64).toNat < x.m.cap := by
    have h : ((blk.set 6 (BitVec.setWidth 64 (x.m.nm.cells.getD (BitVec.toNat (blk.getD 6 0#64 * 4#64) / 4)
      0#32))).getD 9 0#64).ult s.regs.r8.toBitVec = true := by assumption
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hr8, -⟩ := F ()
    rw [hs9, hr8] at h
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h; omega
  have hi5 : ((blk.getD 9 0#64) * 4#64).toNat = 4 * (blk.getD 9 0#64).toNat := PaLps.mul4_toNat (by omega)
  have G2 := And.intro hn2 hi5
  clear hn2 hi5
  xrun hk
  · obtain ⟨-, -, -, h14, h15, hdf, hkept, -⟩ := F ()
    xend; simp only [← SepProp.sepConj_assoc] at hm
    exact Or.inr ⟨⟨GiveUp.reject, h14, h15, by first | exact hdf | rfl, hkept⟩, end_left hm⟩
  all_goals have hz5 := bnd_of G2.2 G2.1 (by assumption)
  obtain ⟨hn1, hi4⟩ := G1
  obtain ⟨hn2, hi5⟩ := G2
  xcut (.ct (k + 1))
  · obtain ⟨hsp, h12, h13, h14, h15, hdf, hkept, hargs, hacc, hstk, hal, hD, hbx, hbp, hdx, hsi, hr8, hr9, hcnt,
      hind, hlen, hiw, hLay, hblk, hb6, hb9⟩ := F ()
    refine ⟨⟨hsp, h12, h13, h14, h15, hdf, hkept, hargs, hacc, hstk, hal⟩, hkl,
      Done.sct hD hind (by rw [← hb6]; exact hz4) (by rw [← hb9]; exact hz5) hcnt, ?_, ?_, hdx, hsi, hr8, hr9⟩
    · rw [hbx]; exact add_ofNat8 _ _ _ _ (by omega)
    · rw [hbp, dec_ofNat (by omega) (by omega)]; congr 1
  · obtain ⟨-, h12, -, h14, -, -, -, -, -, -, -, -, hbx, -, -, hsi, -, hr9, -, -, hlen, -, hLay, hblk, hb6, hb9⟩ := F ()
    have hv1 : BitVec.setWidth 64 (x.m.nm.cells.getD (BitVec.toNat (blk.getD 6 0#64 * 4#64) / 4) 0#32) =
        rsN x (x.IW.getD (x.oc + 10 * k + 6) 0#64) := by
      rw [hi4, show 4 * (blk.getD 6 0#64).toNat / 4 = (blk.getD 6 0#64).toNat by omega, hb6]
      rfl
    have hv2 : BitVec.setWidth 64 (x.m.ex.cells.getD (BitVec.toNat (blk.getD 9 0#64 * 4#64) / 4) 0#32) =
        rsE x (x.IW.getD (x.oc + 10 * k + 9) 0#64) := by
      rw [hi5, show 4 * (blk.getD 9 0#64).toNat / 4 = (blk.getD 9 0#64).toNat by omega, hb9]
      rfl
    rw [hv1, hv2, hblk] at hm
    simp only [LoopMem, Cells, IdCells]
    rw [← h14, ← h12, ← hsi, ← hr9, iws_mem_ctn hLay hkl (by omega), ← hbx]
    xsep hm
  · omega

end ConLecheX86.Prove.F1.PaIndRes
