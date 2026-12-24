import ConLecheX86.F2.Prove.F7.LeafGoBCall
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.LeafGuardBC
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F7.IotaB.LeafGoProofB
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB

open ConLecheX86.Prove.F7.IotaB.Leaf
open ConLecheX86.F2.Prove.F7.IotaB.LeafB

variable [XHost]

theorem r_proj {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.LeafGuardBCode.code k) (N : Nat)
    (ih : (leafGoC N).Meets 0 (Kraken.Labels.label! "leaf_go_b"))
    (x : GoArgs) (R : SepProp) (ra : Int64) (t : MachineData) (e' : Nat) :
    (cuts2 (N + 1) x R ra t).Region ((leafGoC (N + 1)).Outcome 0 x R ra t) (.proj e') := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, h10, h11, hdf, hkept⟩, hstatic, ⟨sn, i, hv, hfld, hsn⟩, hlt, hdc⟩ := hpre
  try simp only [Handle] at hlt
  obtain ⟨hargs, hacc, hal, hg, hfvT⟩ := id hstatic
  obtain ⟨hdit, heN, himg, hdec, hbok, hml, hwb, hst, hdead, hmemo, hlim, hr10, hr11, hmd⟩ := id hargs
  obtain ⟨hB, h56, h532, h928, hW, hWs, hSA⟩ := id hacc
  dsimp only [MachineData.noMem] at hdit hB h56 h532 h928 hWs hSA hr10 hr11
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
  have hix6 : x.e + 6 ≤ x.img.us.length := by
    have h1 := (F2.Prove.F11.viewE_span himg.wf2 himg.arena hv).2
    rw [ConLecheX86.Prove.Store.units_big rfl] at h1
    have h3 := ConLecheX86.Prove.F11.words_e_ge (.proj sn i e')
    simp only [Handle] at h1 h3 ⊢
    lia
  try simp only [Handle] at hix6
  simp only [AMem, GoMem, WalkCells]
  xrun hk
  have hpost : ∀ b1 ws1, GoPost { x with e := e', mws := wsP x, b := x.b } b1 ws1 → GoPost x b1 ws1 := by
    intro b1 ws1 hp1
    obtain ⟨hb1, hg1, hd1, hl1, hs1, hde1, hm1, hk1⟩ := hp1
    have hLf : Lf x.st x.e = Lf x.st e' := Lf_proj_eq hfvT hv hlt
    exact post_of_par (hpi0.step hlt hg1 hm1 hk1) hb1 (by rw [hLf]; exact hg1) (by rw [hLf]; exact hd1) hl1 hs1 hde1
  refine tail_go ih (c := e') ?_ ?_ ?_ ?_ ?_ (by arm_kept) hal hSA hlo16 hmd (by lia) himg hdc hbok hl0 hwb hs0
    hd0 (hpi0.pre hlt) hlim (by xn h10) (by xn h11) hr10 hr11 (by rw [← h15]; exact hB)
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
  · uread (show x.img.us.getD (x.e + 3) 0 = BitVec.ofNat 32 e' from (ConLecheX86.Prove.Store.u64At_pack hfld hsn (by lia)).2) 12 3
  · first | (xnormt; rfl) | xn hdf

theorem r_two {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.LeafGuardBCode.code k) (N : Nat)
    (ih : (leafGoC N).Meets 0 (Kraken.Labels.label! "leaf_go_b"))
    (x : GoArgs) (R : SepProp) (ra : Int64) (t : MachineData) (f a : Nat) :
    (cuts2 (N + 1) x R ra t).Region ((leafGoC (N + 1)).Outcome 0 x R ra t) (.two f a) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, h10, h11, hdf, hkept⟩, hstatic, ⟨v, hv, hb⟩, hf, ha, hdff, hdfa, hfld⟩ := hpre
  try simp only [Handle] at hf ha
  obtain ⟨hargs, hacc, hal, hg, hfvT⟩ := id hstatic
  obtain ⟨hdit, heN, himg, hdec, hbok, hml, hwb, hst, hdead, hmemo, hlim, hr10, hr11, hmd⟩ := id hargs
  obtain ⟨hB, h56, h532, h928, hW, hWs, hSA⟩ := id hacc
  dsimp only [MachineData.noMem] at hdit hB h56 h532 h928 hWs hSA hr10 hr11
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
  simp only [AMem, GoMem, WalkCells]
  xrun hk
  refine call_go ih (c := f) (by unfold AMem GoMem WalkCells; xent) (by xtgt) (by xstf) (by xstf) (by xstf)
    (by xstf) ?_ (by xstf) (by xstf) (by xstf) (by arm_kept) hal' hlo' hSA' hmd (by lia) himg hdff hbok hl0 hwb hs0
    hd0 (hpi0.pre hf) hlim (by xn h10x) (by xn hG11) hB h56 h532 h928 hW hWs ?_
  · uread hfld.1 4 1
  intro σ1 b1 ws1 hq10 hq11 hp1
  have hq10 : σ1.regs.r10 = s.regs.r10 := hq10
  have hq11 : σ1.regs.r11 = s.regs.r11 := hq11
  obtain ⟨hb1, hg1, hd1, hl1, hs1, hde1, hm1, hk1⟩ := hp1
  have hpi1 := hpi0.step hf hg1 hm1 hk1
  have hpost : ∀ b2 ws2, GoPost { x with e := a, mws := ws1, b := b1 } b2 ws2 → GoPost x b2 ws2 := by
    intro b2 ws2 hp2
    obtain ⟨hb2, hg2, hd2, hl2, hs2, hde2, hm2, hk2⟩ := hp2
    have hpi2 := hpi1.step ha hg2 hm2 hk2
    have hLf : Lf x.st x.e = Lf x.st f ++ Lf x.st a := Lf_bin_eq hfvT hv hb hf ha
    refine post_of_par hpi2 hb2 ?_ ?_ hl2 hs2 hde2
    · rw [hLf]
      exact ConLecheX86.Prove.F7.IotaB.Leaf.Grows.trans (hg1.monoL fun l h => List.mem_append_left _ h)
        (hg2.monoL fun l h => List.mem_append_right _ h)
    · rw [hLf]; exact Done.append (Done.mono hg2 hd1) hd2
  simp only [AMem, GoMem, WalkCells]
  xrun hk
  refine tail_go ih (c := a) ?_ ?_ ?_ ?_ ?_ (by arm_kept) hal hSA hlo16 hmd (by lia) himg hdfa hb1 hl1 hwb hs1
    hde1 (hpi1.pre ha) hlim (by xn (hq10.trans h10)) (by xn (hq11.trans h11)) hr10 hr11 (by rw [← h15]; exact hB)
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
  · uread hfld.2 8 2
  · first | (xnormt; rfl) | xn hdf

end ConLecheX86.F2.Prove.F7.IotaB.LeafGoProofB
