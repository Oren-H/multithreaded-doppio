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
theorem r_type {k : Nat} (hk : XInfixAt code k) (N : Nat) (ih : MarkMet N)
    (x : GoArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c : Nat) (L0 : List Handle) (b1 : Blk) (c2 : NumSt) :
    (cuts3 (N + 1) x R ra t).Region (MarkFin (N + 1) x R ra t) (.type c L0 b1 c2) := by
  xenter hk
  obtain ⟨hreg, hstatic, h8, hpst, hb10, hty, hdt, hfld, hix6, hLf, hb1, hg1, hd1⟩ := hpre
  try simp only [Handle] at hty hix6
  have F := arm_facts hreg hstatic
  obtain ⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩ := id hreg
  obtain ⟨himg, hdec, hbok, -⟩ := id F.gp
  have he32 := F.e32
  have hix := F.ix
  have heN := F.eN
  have hB := F.B
  have hRst := F.rst
  try simp only [Handle] at he32 hix heN hbx
  have hpost : ∀ b' c', GoPost { x with e := c, c := c2, b := b1 } b' c' → GoPost x b' c' := by
    intro b2 c' hp2
    have hpst2 := hpst.step hty hp2
    obtain ⟨hb2, hg2, hd2, -⟩ := hp2
    refine hpst2.post hb2 ?_ ?_
    · rw [hLf]
      exact ConLecheX86.Prove.F7.IotaB.Leaf.Grows.trans (hg1.monoL fun l h => List.mem_append_left _ h) (hg2.monoL fun l h => List.mem_append_right _ h)
    · rw [hLf]; exact Done.append (Done.mono hg2 hd1) hd2
  rw [armMem_eq hsp, ← h14, ← h15, ← hbp]
  simp only [AMem, GoMem, KWalkCells]
  xrun hk
  refine tail_go ih (q := c) ?_ ?_ ?_ ?_ ?_ Kept.intro F.al F.sa F.lo (Nat.lt_of_lt_of_le hty (Nat.le_of_lt_succ F.eN)) (hpst.pre F.gp hb1 hty hdt) hpst.same F.mT (by xn h8) hb10 (by rw [← h15]; exact F.B)
    (by rw [← h14]; exact F.S) (by rw [← h14]; exact F.N) (by rw [← hbp]; exact F.W) hpost
  · rw [armMem_eq hsp, ← h14, ← h15, ← hbp]
    unfold AMem GoMem KWalkCells
    xent
  · xnormt; exact popped hsp
  · exact ⟨by xnormt; rfl, by xn hbp, by xn h12, by xn h13, by xn h14, by xn h15⟩
  · xnormt
    first
      | exact ConLecheX86.Prove.Store.unit_val hfld (by lia)
      | (rw [hbx]; exact ConLecheX86.Prove.Store.unit_val hfld (by lia))
      | (rw [idx_add4 hbx he32 (d := 12) (q := 3) (by lia) rfl]; exact ConLecheX86.Prove.Store.unit_val hfld (by lia))
      | (simp only [hbx]; exact ConLecheX86.Prove.Store.unit_val hfld (by lia))
  · first | (xnormt; rfl) | xn hdf

end ConLecheX86.F2.Prove.F7.IotaB.LeafMarkProof
