import ConLecheX86.F2.Prove.F7.LeafMarkCall

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F7.IotaB.LeafMarkProof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB

open ConLecheX86.Prove.F7.IotaB.Leaf
open ConLecheX86.F2.Prove.F7.IotaB.Leaf
open ConLecheX86.F2.Prove.F11 (KWalkCells)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc)

variable [XHost]

set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem r_two {k : Nat} (hk : XInfixAt code k) (N : Nat) (ih : MarkMet N)
    (x : GoArgs) (R : SepProp) (ra : Int64) (t : MachineData) (f a : Nat) (c2 : NumSt) :
    (cuts3 (N + 1) x R ra t).Region (MarkFin (N + 1) x R ra t) (.two f a c2) := by
  xenter hk
  obtain ⟨hreg, hstatic, h8, hpst, ⟨v, hv, hb⟩, hf, ha, hdff, hdfa, hfld⟩ := hpre
  try simp only [Handle] at hf ha
  have F := arm_facts hreg hstatic
  obtain ⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩ := id hreg
  obtain ⟨himg, hdec, hbok, -⟩ := id F.gp
  have he32 := F.e32
  have hix := F.ix
  have heN := F.eN
  have hB := F.B
  have hRst := F.rst
  try simp only [Handle] at he32 hix heN hbx
  have hLf : Lf x.st x.e = Lf x.st f ++ Lf x.st a := Lf_bin_eq F.fv hv hb hf ha
  rw [armMem_eq hsp, ← h14, ← h15, ← hbp]
  simp only [AMem, GoMem, KWalkCells]
  xrun hk
  refine call_go ih (q := f) (x := x) (R := R) (ra := ra) (S := s.regs.rsp.toBitVec) (B := s.regs.r15.toBitVec) (T := s.regs.r14.toBitVec) (sb := s.regs.rbp.toBitVec) (v1 := t.regs.rbx.toBitVec)
    (b := x.b) (c := c2) (by unfold AMem GoMem KWalkCells; xent) (by xtgt) (by xnormt <;> first | rfl | assumption) (by xnormt <;> first | rfl | assumption) (by xnormt <;> first | rfl | assumption)
    (by xnormt <;> first | rfl | assumption) (by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm) (by rw [hbp]) ?_ (by first | (xnormt; rfl) | xn hdf) (by xn h14) (by xn h15) Kept.intro F.al' F.lo' F.sa' (Nat.lt_of_lt_of_le hf (Nat.le_of_lt_succ F.eN)) (hpst.pre F.gp hbok hf hdff) hpst.same F.mT (by xn h8) F.c0
    F.B F.S F.N F.W ?_
  · xnormt
    first
      | exact ConLecheX86.Prove.Store.unit_val hfld.1 (by lia)
      | (rw [hbx]; exact ConLecheX86.Prove.Store.unit_val hfld.1 (by lia))
      | (rw [idx_add4 hbx he32 (d := 4) (q := 1) (by lia) rfl]; exact ConLecheX86.Prove.Store.unit_val hfld.1 (by lia))
      | (simp only [hbx]; exact ConLecheX86.Prove.Store.unit_val hfld.1 (by lia))
  intro σ1 b1 c1 hp1 hq8
  have hq8 : σ1.regs.r8.toBitVec.toNat = b1.c := hq8
  have hpst1 := hpst.step hf hp1
  obtain ⟨hb1, hg1, hd1, -⟩ := hp1
  have hpost : ∀ b' c', GoPost { x with e := a, c := c1, b := b1 } b' c' → GoPost x b' c' := by
    intro b2 c' hp2
    have hpst2 := hpst1.step ha hp2
    obtain ⟨hb2, hg2, hd2, -⟩ := hp2
    refine hpst2.post hb2 ?_ ?_
    · rw [hLf]
      exact ConLecheX86.Prove.F7.IotaB.Leaf.Grows.trans (hg1.monoL fun l h => List.mem_append_left _ h) (hg2.monoL fun l h => List.mem_append_right _ h)
    · rw [hLf]; exact Done.append (Done.mono hg2 hd1) hd2
  simp only [AMem, GoMem, KWalkCells]
  xrun hk stops ["leaf_mark__out"]
  ·
    rename_i hz
    have h0 : b1.c = 0 := by rw [← hq8, hz]; rfl
    xcut (Cut3.out b1 c1)
    · exact ⟨⟨by xn hsp, by xn hbx, by xn hbp, by xn h12, by xn h13, by xn h14, by xn h15, rfl, Kept.intro⟩, hstatic, by xn hq8,
        post_all hpst1 F.mT h0 hb1 hg1 (fun l h => by rw [hLf]; exact List.mem_append_left _ h)⟩
    · rw [armMem_eq hsp, ← h14, ← h15, ← hbp]
      unfold AMem GoMem KWalkCells
      xsep hm
  rename_i hz
  have b10 : 0 < b1.c := count_pos hq8 (by simpa using hz)
  refine tail_go ih (q := a) ?_ ?_ ?_ ?_ ?_ Kept.intro F.al F.sa F.lo (Nat.lt_of_lt_of_le ha (Nat.le_of_lt_succ F.eN)) (hpst1.pre F.gp hb1 ha hdfa) hpst1.same F.mT (by xn hq8) b10 (by rw [← h15]; exact F.B)
    (by rw [← h14]; exact F.S) (by rw [← h14]; exact F.N) (by rw [← hbp]; exact F.W) hpost
  · rw [armMem_eq hsp, ← h14, ← h15, ← hbp]
    unfold AMem GoMem KWalkCells
    xent
  · xnormt; exact popped hsp
  · exact ⟨by xnormt; rfl, by xn hbp, by xn h12, by xn h13, by xn h14, by xn h15⟩
  · xnormt
    first
      | exact ConLecheX86.Prove.Store.unit_val hfld.2 (by lia)
      | (rw [hbx]; exact ConLecheX86.Prove.Store.unit_val hfld.2 (by lia))
      | (rw [idx_add4 hbx he32 (d := 8) (q := 2) (by lia) rfl]; exact ConLecheX86.Prove.Store.unit_val hfld.2 (by lia))
      | (simp only [hbx]; exact ConLecheX86.Prove.Store.unit_val hfld.2 (by lia))
  · first | (xnormt; rfl) | xn hdf

end ConLecheX86.F2.Prove.F7.IotaB.LeafMarkProof
