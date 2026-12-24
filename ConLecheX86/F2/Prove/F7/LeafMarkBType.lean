import ConLecheX86.F2.Prove.F7.LeafMarkBCall

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F7.IotaB.LeafMarkProofB
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB

open ConLecheX86.Prove.F7.IotaB.Leaf
open ConLecheX86.F2.Prove.F7.IotaB.LeafB

variable [XHost]

theorem r_type {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.LeafGuardBCode.code k) (N : Nat)
    (ih : (leafMarkC N).Meets 0 (Kraken.Labels.label! "leaf_mark_b"))
    (x : GoArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c : Nat) (L0 : List Handle) (b1 : Blk) :
    (cuts3 (N + 1) x R ra t).Region ((leafMarkC (N + 1)).Outcome 0 x R ra t) (.type c L0 b1) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, h10, h11, hdf, hkept⟩, hstatic, h8, hb10, hty, hdt, hfld, hix6, hLf, hb1, hg1, hd1⟩ :=
    hpre
  try simp only [Handle] at hty
  obtain ⟨hargs, hacc, hal, hg, hfvT⟩ := id hstatic
  obtain ⟨hdit, heN, himg, hdec, hbok, hml, hwb, hst, hdead, hmemo, hlim, hr10, hr11, hmT, hr8, hc0⟩ := id hargs
  obtain ⟨hB, h56, h532, h928, hW, hWs, hSA⟩ := id hacc
  dsimp only [leafMarkC, leafGoC, MachineData.noMem] at hdit hB h56 h532 h928 hWs hSA hr10 hr11
  obtain ⟨he32, hix⟩ := e_bounds himg hdec
  try simp only [Handle] at hbx hdit heN he32 hix
  have hrt := t.regs.rsp.toBitVec.isLt
  have hst24 : (t.regs.rsp.toBitVec - 8#64).toNat = t.regs.rsp.toBitVec.toNat - 8 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; lia
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [hsp, hst24]; lia
  have hlo' : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by rw [hsp, hst24]; lia
  have hSA' : StackArea x.lo s.regs.rsp.toBitVec := by rw [hsp]; exact hSA.below (n := 8) (by lia)
  have hpi0 := parInv0 hmemo hml (Nat.lt_trans he32 (by lia))
  obtain ⟨hl0, hs0, hd0⟩ := wsP_ok hml hst hdead
  have h10x : s.regs.r10.toBitVec = x.wbase := by rw [h10]; exact hr10
  have hG11 : BitVec.setWidth 32 s.regs.r11.toBitVec = x.gen := by rw [h11]; exact hr11
  have hlo16 : x.lo.toNat + 16 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hRst : RdOK (s.regs.rsp.toBitVec - 8#64) (16 + 8) := by
    have h := (hSA.guard (slack := 16) (by lia)).1
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
  rw [← h15] at hB
  rw [← h14] at h56 h532 h928
  rw [← hbp] at hWs
  rw [armMem_eq hsp, ← h14, ← h15, ← hbp]
  try simp only [Handle] at hix6
  have hpiG := hpi0.grow hg1
  simp only [AMem, GoMem, WalkCells]
  xrun hk
  have hpost : ∀ b2 ws2, GoPost { x with e := c, mws := wsP x, b := b1 } b2 ws2 → GoPost x b2 ws2 := by
    intro b2 ws2 hp2
    obtain ⟨hb2, hg2, hd2, hl2, hs2, hde2, hm2, hk2⟩ := hp2
    have hpi2 := hpiG.step hty hg2 hm2 hk2
    refine post_of_par hpi2 hb2 ?_ ?_ hl2 hs2 hde2
    · rw [hLf]
      exact ConLecheX86.Prove.F7.IotaB.Leaf.Grows.trans (hg1.monoL fun l h => List.mem_append_left _ h) (hg2.monoL fun l h => List.mem_append_right _ h)
    · rw [hLf]; exact Done.append (Done.mono hg2 hd1) hd2
  refine tail_go ih (c := c) ?_ ?_ ?_ ?_ ?_ (by exact ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩) hal hSA hlo16 (by lia) himg hdt hb1 hl0 hwb hs0
    hd0 (hpiG.pre hty) hlim (by xn h10) (by xn h11) hr10 hr11 hmT (by xn h8) hb10 (by rw [← h15]; exact hB)
    (by rw [← h14]; exact h56) (by rw [← h14]; exact h532) (by rw [← h14]; exact h928) hW
    (by rw [← hbp]; exact hWs) hpost
  · rw [armMem_eq hsp, ← h14, ← h15, ← hbp]
    unfold AMem GoMem WalkCells
    xent
  · xnormt; rw [hsp]
    first
      | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      | (simp only [Kraken.X64.Width.bits]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
      | (simp only [Width.bits]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
      | (apply BitVec.eq_of_toNat_eq
         simp only [Width.bits, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
         lia)
  · exact ⟨by xnormt; rfl, by xn hbp, by xn h12, by xn h13, by xn h14, by xn h15⟩
  · xnormt
    first
      | exact ConLecheX86.Prove.Store.unit_val hfld (by lia)
      | (rw [hbx]; exact ConLecheX86.Prove.Store.unit_val hfld (by lia))
      | (rw [idx_add4 hbx he32 (d := 12) (q := 3) (by lia) rfl]; exact ConLecheX86.Prove.Store.unit_val hfld (by lia))
      | (simp only [hbx]; exact ConLecheX86.Prove.Store.unit_val hfld (by lia))
  · first | (xnormt; rfl) | xn hdf

end ConLecheX86.F2.Prove.F7.IotaB.LeafMarkProofB
