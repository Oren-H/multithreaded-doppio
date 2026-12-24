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

theorem r_proj {k : Nat} (hk : XInfixAt code k) (N : Nat)
    (ih : GoMet N)
    (x : GoArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c1 : NumSt) (e' : Nat) :
    (cuts2 (N + 1) x R ra t).Region (GoFin (N + 1) x R ra t) (.proj c1 e') := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩, hstatic, hpi0, ⟨sn, i, hv, hfld, hsn⟩, hlt, hdc⟩ := hpre
  try simp only [Handle] at hlt
  arm_setup
  have hix6 : x.e + 6 ≤ x.img.us.length := by
    have h1 := (F2.Prove.F11.viewE_span himg.wf2 himg.arena hv).2
    rw [ConLecheX86.Prove.Store.units_big rfl] at h1
    have h3 := ConLecheX86.Prove.F11.words_e_ge (.proj sn i e')
    simp only [Handle] at h1 h3 ⊢
    lia
  try simp only [Handle] at hix6
  simp only [AMem, GoMem]
  xrun hk
  have hpost : ∀ b1 c2, GoPost { x with e := e', c := c1, b := x.b } b1 c2 → GoPost x b1 c2 := by
    intro b1 c2 hp1
    have hpi1 := hpi0.step hlt hp1
    obtain ⟨hb1, hg1, hd1, -⟩ := hp1
    have hLf : Lf x.st x.e = Lf x.st e' := Lf_proj_eq hfvT hv hlt
    exact hpi1.post hb1 (by rw [hLf]; exact hg1) (by rw [hLf]; exact hd1)
  refine tail_go ih (q := e') ?_ ?_ ?_ ?_ ?_ (by arm_kept) hal hSA hlo16 hmd (by lia) (hpi0.pre hgp hbok hlt hdc) hpi0.same (by rw [← h15]; exact hB)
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
  · uread (show x.img.us.getD (x.e + 3) 0 = BitVec.ofNat 32 e' from (ConLecheX86.Prove.Store.u64At_pack hfld hsn (by lia)).2) 12 3
  · first | (xnormt; rfl) | xn hdf

theorem r_two {k : Nat} (hk : XInfixAt code k) (N : Nat)
    (ih : GoMet N)
    (x : GoArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c1 : NumSt) (f a : Nat) :
    (cuts2 (N + 1) x R ra t).Region (GoFin (N + 1) x R ra t) (.two c1 f a) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩, hstatic, hpi0, ⟨v, hv, hb⟩, hf, ha, hdff, hdfa, hfld⟩ := hpre
  try simp only [Handle] at hf ha
  arm_setup
  simp only [AMem, GoMem]
  xrun hk
  refine call_go ih (q := f) (by unfold AMem GoMem; xent) (by xtgt) (by xstf) (by xstf) (by xstf)
    (by xstf) (by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm) (by rw [hbp]) ?_ (by xstf) (by xstf) (by xstf) (by arm_kept) hal' hlo' hSA' hmd (by lia) (hpi0.pre hgp hbok hf hdff) hpi0.same hB hT4 hna hWs hQd hWq ?_
  · uread hfld.1 4 1
  intro σ1 b1 c2 hp1
  have hpi1 := hpi0.step hf hp1
  obtain ⟨hb1, hg1, hd1, -⟩ := hp1
  have hpost : ∀ b2 c3, GoPost { x with e := a, c := c2, b := b1 } b2 c3 → GoPost x b2 c3 := by
    intro b2 c3 hp2
    have hpi2 := hpi1.step ha hp2
    obtain ⟨hb2, hg2, hd2, -⟩ := hp2
    have hLf : Lf x.st x.e = Lf x.st f ++ Lf x.st a := Lf_bin_eq hfvT hv hb hf ha
    refine hpi2.post hb2 ?_ ?_
    · rw [hLf]
      exact ConLecheX86.Prove.F7.IotaB.Leaf.Grows.trans (hg1.monoL fun l h => List.mem_append_left _ h)
        (hg2.monoL fun l h => List.mem_append_right _ h)
    · rw [hLf]; exact Done.append (Done.mono hg2 hd1) hd2
  simp only [AMem, GoMem]
  xrun hk
  refine tail_go ih (q := a) ?_ ?_ ?_ ?_ ?_ (by arm_kept) hal hSA hlo16 hmd (by lia) (hpi1.pre hgp hb1 ha hdfa) hpi1.same (by rw [← h15]; exact hB)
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
  · uread hfld.2 8 2
  · first | (xnormt; rfl) | xn hdf

end ConLecheX86.F2.Prove.F7.IotaB.LeafGoProof
