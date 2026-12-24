import ConLecheX86.F2.Prove.F7.LeafGoCall
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.LeafGuardC
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc Place IsPlace oWn wnWords wnSlots keyP)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Same SeenLE KeepA ParS putK Has)
open ConLecheX86.F2.Prove.F11 (KWalkCells)

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F7.IotaB.LeafGoProof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB

open ConLecheX86.Prove.F7.IotaB.Leaf
open ConLecheX86.F2.Prove.F7.IotaB.Leaf

variable [XHost]

theorem r_let {k : Nat} (hk : XInfixAt code k) (N : Nat)
    (ih : GoMet N)
    (x : GoArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c1 : NumSt) (ty w b : Nat) :
    (cuts2 (N + 1) x R ra t).Region (GoFin (N + 1) x R ra t) (.lt c1 ty w b) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩, hstatic, hpi0, hv, h1, h2, h3, d1, d2, d3, hfld1, hfld3⟩ :=
    hpre
  try simp only [Handle] at h1 h2 h3
  arm_setup
  have hix4 : x.e + 8 ≤ x.img.us.length := by
    have := (F2.Prove.F11.viewE_span himg.wf2 himg.arena hv).2
    first
      | (simp only [Node.units, Node.small, Node.words, Handle] at this; lia)
      | (simp [Node.units, Node.small, Node.words] at this; lia)
  try simp only [Handle] at hix4
  simp only [AMem, GoMem]
  xrun hk
  refine call_go ih (q := ty) (by unfold AMem GoMem; xent) (by xtgt) (by xstf) (by xstf) (by xstf)
    (by xstf) (by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm) (by rw [hbp]) ?_ (by xstf) (by xstf) (by xstf) (by arm_kept) hal' hlo' hSA' hmd (by lia) (hpi0.pre hgp hbok h1 d1) hpi0.same hB hT4 hna hWs hQd hWq ?_
  · uread (ConLecheX86.Prove.Store.u64At_pack hfld1 (by lia) (by lia)).1 8 2
  intro σ1 b1 c2 hp1
  have hpi1 := hpi0.step h1 hp1
  obtain ⟨hb1, hg1, hd1, -⟩ := hp1
  simp only [AMem, GoMem]
  xrun hk
  refine call_go ih (q := w) (by unfold AMem GoMem; xent) (by xtgt) (by xstf) (by xstf) (by xstf)
    (by xstf) (by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm) (by rw [hbp]) ?_ (by xstf) (by xstf) (by xstf) (by arm_kept) hal' hlo' hSA' hmd (by lia) (hpi1.pre hgp hb1 h2 d2) hpi1.same hB hT4 hna hWs hQd hWq ?_
  · uread (show x.img.us.getD (x.e + 3) 0 = BitVec.ofNat 32 w from (ConLecheX86.Prove.Store.u64At_pack hfld1 (by lia) (by lia)).2) 12 3
  intro σ2 b2 c3 hp2
  have hpi2 := hpi1.step h2 hp2
  obtain ⟨hb2, hg2, hd2, -⟩ := hp2
  have hpost : ∀ b3 c4, GoPost { x with e := b, c := c3, b := b2 } b3 c4 → GoPost x b3 c4 := by
    intro b3 c4 hp3
    have hpi3 := hpi2.step h3 hp3
    obtain ⟨hb3, hg3, hd3, -⟩ := hp3
    have hLf : Lf x.st x.e = Lf x.st ty ++ Lf x.st w ++ Lf x.st b := Lf_let_eq hfvT hv h1 h2 h3
    refine hpi3.post hb3 ?_ ?_
    · rw [hLf]
      exact ConLecheX86.Prove.F7.IotaB.Leaf.Grows.trans (ConLecheX86.Prove.F7.IotaB.Leaf.Grows.trans (hg1.monoL fun l h => by simp [h]) (hg2.monoL fun l h => by simp [h]))
        (hg3.monoL fun l h => by simp [h])
    · rw [hLf]
      exact Done.append (Done.append (Done.mono hg3 (Done.mono hg2 hd1)) (Done.mono hg3 hd2)) hd3
  simp only [AMem, GoMem]
  xrun hk
  refine tail_go ih (q := b) ?_ ?_ ?_ ?_ ?_ (by arm_kept) hal hSA hlo16 hmd (by lia) (hpi2.pre hgp hb2 h3 d3) hpi2.same (by rw [← h15]; exact hB)
    (by rw [← h14]; exact hT4) (by rw [← h14]; exact hna) (by rw [← hbp]; exact hWs) hQd hWq hpost
  · rw [armMem_eq hsp, ← h14, ← h15, ← hbp]
    unfold AMem GoMem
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

theorem r_type {k : Nat} (hk : XInfixAt code k) (N : Nat)
    (ih : GoMet N)
    (x : GoArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c1 : NumSt) (i ty : Nat) (b1 : Blk) :
    (cuts2 (N + 1) x R ra t).Region (GoFin (N + 1) x R ra t) (.type c1 i ty b1) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩, hstatic, hpi0, ⟨hv, hty, hdt, hfld, hi⟩, hb1, hg1, hd1⟩ :=
    hpre
  try simp only [Handle] at hty
  arm_setup
  have hix6 : x.e + 6 ≤ x.img.us.length := by
    have h1 := (F2.Prove.F11.viewE_span himg.wf2 himg.arena hv).2
    rw [ConLecheX86.Prove.Store.units_big rfl] at h1
    have h3 := ConLecheX86.Prove.F11.words_e_ge (.fvar i ty)
    simp only [Handle] at h1 h3 ⊢
    lia
  try simp only [Handle] at hix6
  simp only [AMem, GoMem]
  xrun hk
  have hpost : ∀ b2 c2, GoPost { x with e := ty, c := c1, b := b1 } b2 c2 → GoPost x b2 c2 := by
    intro b2 c2 hp2
    have hpi2 := hpi0.step hty hp2
    obtain ⟨hb2, hg2, hd2, -⟩ := hp2
    have hLf : Lf x.st x.e = x.e :: Lf x.st ty := Lf_fvar_eq hfvT hv hty
    refine hpi2.post hb2 ?_ ?_
    · rw [hLf]
      exact ConLecheX86.Prove.F7.IotaB.Leaf.Grows.trans (hg1.monoL fun l h => by simp at h; simp [h]) (hg2.monoL fun l h => by simp [h])
    · rw [hLf]; exact Done.cons (Done.mono hg2 hd1) hd2
  refine tail_go ih (q := ty) ?_ ?_ ?_ ?_ ?_ (by arm_kept) hal hSA hlo16 hmd (by lia) (hpi0.pre hgp hb1 hty hdt) hpi0.same (by rw [← h15]; exact hB)
    (by rw [← h14]; exact hT4) (by rw [← h14]; exact hna) (by rw [← hbp]; exact hWs) hQd hWq hpost
  · rw [armMem_eq hsp, ← h14, ← h15, ← hbp]
    unfold AMem GoMem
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

end ConLecheX86.F2.Prove.F7.IotaB.LeafGoProof
