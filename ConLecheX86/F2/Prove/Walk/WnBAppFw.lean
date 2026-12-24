import ConLecheX86.F2.Prove.Walk.WnGAppFw
import ConLecheX86.F2.Prove.Walk.WnBBase
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoN.B
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NInvQ Bnd FitsQ OldOK NumCells numW keyN slotN nPut nKey nRes wnWords wnSlots oWn)
open ConLecheX86.F2.Prove.Walk.GoM (any_absorb bvar_noLP cut_of_jbe enter_bvar_arg frame3 nocut_of_jbe node_at node_span stack_kid stage_word tag_of_eq view_tag1 wpS_open2')
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM

variable [XHost]

set_option maxHeartbeats 8000000 in
theorem r_appFw {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.WnBCode.code_inst_rev_go_b k) {V : Tables2}
    {dm dd : Nat} (ih : GoBBelow V dm dd) (x : GoMArgs V) (R : SepProp) (ra : Int64)
    (t : MachineData) (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem)
    (hstk : StackOK dd t) (hdd : dd < 2 ^ 64)
    (hcr : ClassRoom dm dd t.regs.rsp.toBitVec.toNat x.img.us t.regs.rdi.toBitVec.toNat) (hfr : 48 + dm ≤ dd ∧ 48 + dm ≤ t.regs.rsp.toBitVec.toNat) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (f a : Nat) (c : St V)
    (f' : Nat) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.appFw f a c f') := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hg, hbx, hax, hv, hen, hc⟩ := hpre
  obtain ⟨hsa, hva, hwW, hrA, -⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hsi1, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, -⟩ :=
    id hargs
  simp only at hdi32 hdec hsi1 hcut hrsp hsa hva
  have hdd48 : 48 + dm ≤ dd := by have := hfr.1; lia
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hfh, hah, ⟨ef, hef⟩, ⟨ea, hea⟩⟩ := ConLecheX86.F2.Prove.Walk.GoM.kids_app hdec hv
  obtain ⟨-, -, -, ⟨Ef', hEf'⟩⟩ := enter_spec' (args_size x ▸ Nat.le_refl _) hkn hsi1 hok.wf hAD hef hen
  have hf'32 : f' < 2 ^ 32 := handle_lt32 hc.ok.wf hEf'
  have hea' : c.st.decodeE a = some ea := decodeE_ext hc.ext hea
  have ha32 : a < 2 ^ 32 := handle_lt32 hok.wf hea
  have hU : c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 a := by
    rw [hbx, stage_word hok hc.grow hv (j := 2) (by simp [Node.units, Node.small])]
    obtain ⟨v', hv', -, hfl, -⟩ := node_at hok hdec
    rw [hv] at hv'; cases hv'
    exact hfl.2
  have hUn : (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32).toNat = a := by
    rw [hU, BitVec.toNat_ofNat]; lia
  have hspan := node_span hok hv
  have hglen := hc.grow.len
  have hsa' := hsa.of_grow hc.grow
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa'.state
  have hB : RdOK s.regs.r15.toBitVec (4 * c.img.us.length) := by rw [h15]; exact hsa'.arena
  have hrb : s.regs.rbx.toBitVec.toNat + 3 ≤ c.img.us.length := by
    rw [hbx, hglen]; simp only [Node.units, Node.small, ite_true] at hspan; lia
  have hlo : (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = a :=
    GoP.kid_val hU ha32
  have haw : a < c.img.us.length := (MkApp.kid_facts2 hc.ok (by rw [hea']; rfl)).2.1 |> fun h => by lia
  have hfw : (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat <
      c.img.us.length := by rw [hlo]; lia
  have hfw1 : (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32).toNat < c.img.us.length := by
    rw [hUn]; exact haw
  have hfw2 : (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32).toNat % 2 ^ 64 < c.img.us.length := by
    simp only [BitVec.toNat_setWidth] at hfw; exact hfw
  have hsi' : s.regs.rbp.toBitVec.toNat < satLbr := by rw [hbp]; exact hsi1
  have hdf' : (c.st.decodeE f').isSome := by rw [hEf']; rfl
  have hda : (c.st.decodeE a).isSome := by rw [hea']; rfl
  simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [← h14, ← h15, ← hsp]
  have hcap : c.img.us.length ≤ 2 ^ 32 := by rw [hc.ok.arena.len]; exact hc.ok.wf2.cap_le
  xrun hk
  ·
    have hj : (BitVec.setWidth 16 s.regs.rbp.toBitVec).ult (BitVec.setWidth 16
        (c.img.us.getD (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat 0#32
          >>> 16)) = true := by assumption
    have ht1 : BitVec.setWidth 8 (c.img.us.getD (BitVec.setWidth 64
        (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat 0#32) = 1#8 := by assumption
    rw [hlo] at hj ht1
    have hna := nocut_of_jbe hc.ok hea' hsi' rfl hj
    rw [hbp] at hna
    obtain ⟨i, hvi⟩ := af_tag1 hc.ok hea' ht1
    xcut (.appAv a c f')
    · refine ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hg, ?_, ?_, ⟨_, hv⟩, ⟨hna, ⟨i, hvi⟩, hda⟩, ?_, hdf', hc⟩
      · first | rfl | assumption | lia | (simp only [BitVec.toNat_setWidth]; lia)
      · first | rfl | assumption | lia | (simp only [BitVec.toNat_setWidth]; lia)
      · intro a' st2 r st3 h2 hmk
        exact go_app_run hv hfh hah hen h2 hmk
    · rw [hsp, h14, h15] at hm
      simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xsep hm
  ·
    have hj : (BitVec.setWidth 16 s.regs.rbp.toBitVec).ult (BitVec.setWidth 16
        (c.img.us.getD (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat 0#32
          >>> 16)) = false := by assumption
    rw [hlo] at hj
    have hca := cut_of_jbe hc.ok hea' hsi' rfl hj
    rw [hbp] at hca
    xcut (.appA c f' a)
    · refine ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hg, ?_, ?_, ?_, hdf', hda, hc⟩
      · first | rfl | assumption | lia | (simp only [BitVec.toNat_setWidth]; lia)
      · first | rfl | assumption | lia | (simp only [BitVec.toNat_setWidth]; lia)
      · intro r st3 hmk
        exact go_app_run hv hfh hah hen (enter_cut hca) hmk
    · rw [hsp, h14, h15] at hm
      simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xsep hm
  ·
    have hj : (BitVec.setWidth 16 s.regs.rbp.toBitVec).ult (BitVec.setWidth 16
        (c.img.us.getD (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat 0#32
          >>> 16)) = true := by assumption
    rw [hlo] at hj
    have hna := nocut_of_jbe hc.ok hea' hsi' rfl hj
    refine kid_call3 (x := x) (c := c) (E := ea)
      (F := t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t ∗
        (t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t ∗ s.regs.rsp.toBitVec ↦₆₄ t.regs.rbx.toBitVec ∗ R)
      ih (by xtgt) (by lia) hdd (by
        refine ClassRoom.at (hcr.app_a hok hc.grow hv (by lia) ?_) hlo
        show t.regs.rsp.toBitVec.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat + 48
        rw [hsp]
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
      ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xent
    · show s.regs.rsp.toBitVec.toNat % 16 = 0
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · refine kid_args hargs hc (hc.noLP hargs hv (Or.inr rfl) hea hea') (by first | rfl | exact hbp | exact hbpB | (simp only [callEntry, MachineData.noMem]; exact hbp)) ?_ ?_ ?_ ?_ ?_
      · show (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat < 2 ^ 32
        rw [hlo]; exact ha32
      · show c.st.decodeE (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = some ea
        rw [hlo]; exact hea'
      · exact hsi'
      · show lbrCut c.st (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat
          s.regs.rbp.toBitVec.toNat = false
        rw [hlo]; exact hna
      · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat →
          (s.regs.rsp.toBitVec - 8).toNat + 48 + dm ≤ dd - 32 + x.lim.toNat
        have := hrsp; have := hfr
        rw [hsp]
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · exact kid_acc hacc hc h14 h15
    · exact stack_kid hstk (j := 32) (by lia) hdd (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    · intro ra' a' s' h1 h2 h3 h4 h5 hm'
      subst h1
      exact Runs.done (Or.inl (go_exh (h2.trans h14) (h3.trans h15) h4 (ConLecheX86.F2.Prove.Walk.GoM.Kept.trans' hkept h5)
        (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
    ·
      intro s' c' hpc h1 h2 h3 hc' hl hm'
      refine Runs.done (Or.inl (go_back3 (c := c') (key := keyOf x t) (sa := slotAddr x t) (bx := t.regs.rbx.toBitVec) (by lia) hdd hpc
        (h1.trans h14) (h2.trans h15) h3 (hc.of_kid (E := ea) (by rw [← h14]; exact hc')) ?_ ?_))
      · show Left _ _ _ _ _ _ _
        refine left_app2 (args_size x ▸ Nat.le_refl _) hkn hok.wf hAD hv hfh hah hef hen (by rw [← hbp]; exact hna) hea' ?_
        rw [← hlo, ← hbp]; exact hl
      · rw [hsp, h14, h15] at hm'
        simp only [frame3]
        xsep hm'
    · intro s2 st' img' vi' gen' ws' hrun hok' hvok' hva' hgr hwl' hm' hsl'
      try simp only [] at hrun
      rw [hlo] at hrun
      obtain ⟨hc1, hen2, ⟨E', hE'⟩, hx2⟩ := hc.kid hkn hsi' hna hea' hrun hok' hvok' (by rw [← h14]; exact hva')
        hgr hwl' hm' hsl'
      xrun hk
      xcut (.appA ⟨st', img', vi', gen', ws'⟩ f' s2.regs.rax.toBitVec.toNat)
      · refine ⟨⟨hsp, hbp, h12, h13, h14, h15, rfl, hkept⟩, hg, ?_, ?_, ?_, ?_, by rw [hE']; rfl, hc1⟩
        · first | rfl | assumption | lia | (simp only [BitVec.toNat_setWidth]; lia)
        · first | rfl | assumption | lia | (simp only [BitVec.toNat_setWidth]; lia)
        · intro r st3 hmk
          rw [hbp] at hen2
          exact go_app_run hv hfh hah hen hen2 hmk
        · show (st'.decodeE f').isSome
          rw [decodeE_ext hx2 hEf']; rfl
      · rw [hsp, h14, h15] at hm
        simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
        xsep hm

end ConLecheX86.F2.Prove.Walk.GoN.B
