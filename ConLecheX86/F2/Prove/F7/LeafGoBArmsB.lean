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

theorem r_let {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.LeafGuardBCode.code k) (N : Nat)
    (ih : (leafGoC N).Meets 0 (Kraken.Labels.label! "leaf_go_b"))
    (x : GoArgs) (R : SepProp) (ra : Int64) (t : MachineData) (ty w b : Nat) :
    (cuts2 (N + 1) x R ra t).Region ((leafGoC (N + 1)).Outcome 0 x R ra t) (.lt ty w b) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, h10, h11, hdf, hkept⟩, hstatic, hv, h1, h2, h3, d1, d2, d3, hfld1, hfld3⟩ :=
    hpre
  try simp only [Handle] at h1 h2 h3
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
  have hix4 : x.e + 8 ≤ x.img.us.length := by
    have := (F2.Prove.F11.viewE_span himg.wf2 himg.arena hv).2
    first
      | (simp only [Node.units, Node.small, Node.words, Handle] at this; lia)
      | (simp [Node.units, Node.small, Node.words] at this; lia)
  try simp only [Handle] at hix4
  simp only [AMem, GoMem, WalkCells]
  xrun hk
  refine call_go ih (c := ty) (by unfold AMem GoMem WalkCells; xent) (by xtgt) (by xstf) (by xstf) (by xstf)
    (by xstf) ?_ (by xstf) (by xstf) (by xstf) (by arm_kept) hal' hlo' hSA' hmd (by lia) himg d1 hbok hl0 hwb hs0
    hd0 (hpi0.pre h1) hlim (by xn h10x) (by xn hG11) hB h56 h532 h928 hW hWs ?_
  · uread (ConLecheX86.Prove.Store.u64At_pack hfld1 (by lia) (by lia)).1 8 2
  intro σ1 b1 ws1 hq10 hq11 hp1
  have hq10 : σ1.regs.r10 = s.regs.r10 := hq10
  have hq11 : σ1.regs.r11 = s.regs.r11 := hq11
  obtain ⟨hb1, hg1, hd1, hl1, hs1, hde1, hm1, hk1⟩ := hp1
  have hpi1 := hpi0.step h1 hg1 hm1 hk1
  simp only [AMem, GoMem, WalkCells]
  xrun hk
  refine call_go ih (c := w) (by unfold AMem GoMem WalkCells; xent) (by xtgt) (by xstf) (by xstf) (by xstf)
    (by xstf) ?_ (by xstf) (by xstf) (by xstf) (by arm_kept) hal' hlo' hSA' hmd (by lia) himg d2 hb1 hl1 hwb hs1
    hde1 (hpi1.pre h2) hlim (by xnormt; rw [hq10]; exact h10x) (by xnormt; rw [hq11]; exact hG11) hB h56 h532 h928 hW hWs ?_
  · uread (show x.img.us.getD (x.e + 3) 0 = BitVec.ofNat 32 w from (ConLecheX86.Prove.Store.u64At_pack hfld1 (by lia) (by lia)).2) 12 3
  intro σ2 b2 ws2 hr10' hr11' hp2
  have hr10' : σ2.regs.r10 = σ1.regs.r10 := hr10'
  have hr11' : σ2.regs.r11 = σ1.regs.r11 := hr11'
  obtain ⟨hb2, hg2, hd2, hl2, hs2, hde2, hm2, hk2⟩ := hp2
  have hpi2 := hpi1.step h2 hg2 hm2 hk2
  have hpost : ∀ b3 ws3, GoPost { x with e := b, mws := ws2, b := b2 } b3 ws3 → GoPost x b3 ws3 := by
    intro b3 ws3 hp3
    obtain ⟨hb3, hg3, hd3, hl3, hs3, hde3, hm3, hk3⟩ := hp3
    have hpi3 := hpi2.step h3 hg3 hm3 hk3
    have hLf : Lf x.st x.e = Lf x.st ty ++ Lf x.st w ++ Lf x.st b := Lf_let_eq hfvT hv h1 h2 h3
    refine post_of_par hpi3 hb3 ?_ ?_ hl3 hs3 hde3
    · rw [hLf]
      exact ConLecheX86.Prove.F7.IotaB.Leaf.Grows.trans (ConLecheX86.Prove.F7.IotaB.Leaf.Grows.trans (hg1.monoL fun l h => by simp [h]) (hg2.monoL fun l h => by simp [h]))
        (hg3.monoL fun l h => by simp [h])
    · rw [hLf]
      exact Done.append (Done.append (Done.mono hg3 (Done.mono hg2 hd1)) (Done.mono hg3 hd2)) hd3
  simp only [AMem, GoMem, WalkCells]
  xrun hk
  refine tail_go ih (c := b) ?_ ?_ ?_ ?_ ?_ (by arm_kept) hal hSA hlo16 hmd (by lia) himg d3 hb2 hl2 hwb hs2
    hde2 (hpi2.pre h3) hlim (by xn ((hr10'.trans hq10).trans h10)) (by xn ((hr11'.trans hq11).trans h11)) hr10 hr11 (by rw [← h15]; exact hB)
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
  · uread (ConLecheX86.Prove.Store.u64At_pack hfld3 (by lia) (by decide)).1 24 6
  · first | (xnormt; rfl) | xn hdf

theorem r_type {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.LeafGuardBCode.code k) (N : Nat)
    (ih : (leafGoC N).Meets 0 (Kraken.Labels.label! "leaf_go_b"))
    (x : GoArgs) (R : SepProp) (ra : Int64) (t : MachineData) (i ty : Nat) (b1 : Blk) :
    (cuts2 (N + 1) x R ra t).Region ((leafGoC (N + 1)).Outcome 0 x R ra t) (.type i ty b1) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, h10, h11, hdf, hkept⟩, hstatic, ⟨hv, hty, hdt, hfld, hi⟩, hb1, hg1, hd1⟩ :=
    hpre
  try simp only [Handle] at hty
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
    have h3 := ConLecheX86.Prove.F11.words_e_ge (.fvar i ty)
    simp only [Handle] at h1 h3 ⊢
    lia
  try simp only [Handle] at hix6
  have hpiG := hpi0.grow hg1
  simp only [AMem, GoMem, WalkCells]
  xrun hk
  have hpost : ∀ b2 ws2, GoPost { x with e := ty, mws := wsP x, b := b1 } b2 ws2 → GoPost x b2 ws2 := by
    intro b2 ws2 hp2
    obtain ⟨hb2, hg2, hd2, hl2, hs2, hde2, hm2, hk2⟩ := hp2
    have hpi2 := hpiG.step hty hg2 hm2 hk2
    have hLf : Lf x.st x.e = x.e :: Lf x.st ty := Lf_fvar_eq hfvT hv hty
    refine post_of_par hpi2 hb2 ?_ ?_ hl2 hs2 hde2
    · rw [hLf]
      exact ConLecheX86.Prove.F7.IotaB.Leaf.Grows.trans (hg1.monoL fun l h => by simp at h; simp [h]) (hg2.monoL fun l h => by simp [h])
    · rw [hLf]; exact Done.cons (Done.mono hg2 hd1) hd2
  refine tail_go ih (c := ty) ?_ ?_ ?_ ?_ ?_ (by arm_kept) hal hSA hlo16 hmd (by lia) himg hdt hb1 hl0 hwb hs0
    hd0 (hpiG.pre hty) hlim (by xn h10) (by xn h11) hr10 hr11 (by rw [← h15]; exact hB)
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
  · uread (show x.img.us.getD (x.e + 3) 0 = BitVec.ofNat 32 ty from (ConLecheX86.Prove.Store.u64At_pack hfld hi (by lia)).2) 12 3
  · first | (xnormt; rfl) | xn hdf

end ConLecheX86.F2.Prove.F7.IotaB.LeafGoProofB
