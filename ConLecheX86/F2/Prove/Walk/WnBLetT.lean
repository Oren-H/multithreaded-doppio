import ConLecheX86.F2.Prove.Walk.WnGLetT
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
open ConLecheX86.F2.Prove.Walk.GoM (addr_sub any_absorb any_frame cut_of_jbe cut_of_ne eq_of_range frame2 frame5 kd48_dec kd48_inc nocut_of_eq nocut_of_jbe node_at range_of_eq stack_kid)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM

variable [XHost]

set_option maxHeartbeats 8000000 in
theorem r_letT {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.WnBCode.code_inst_rev_go_b k) {V : Tables2}
    {dm dd : Nat}
    (ih : GoBBelow V dm dd) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64)
    (hcr : ClassRoom dm dd t.regs.rsp.toBitVec.toNat x.img.us t.regs.rdi.toBitVec.toNat) (hfr : 48 + dm ≤ dd ∧ 48 + dm ≤ t.regs.rsp.toBitVec.toNat) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (ty w b : Nat) (c : St V) (ty' : Nat) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.letT ty w b c ty') := by
  xenter hk
  obtain ⟨⟨hsp, h13, h14, h15, hdf, hkept⟩, hg, hbx, hbp, hdi', hv, hen, hc⟩ := hpre
  obtain ⟨hsa, hva, hwW, hrA, -⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hsi1, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, -⟩ :=
    id hargs
  simp only at hdi32 hdec hsi1 hcut hrsp hsa hva
  have hdd48 : 48 + dm ≤ dd := by have := hfr.1; lia
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hty, hwv, hbb, ⟨et, het⟩, ⟨ev, hev⟩, ⟨eb, heb⟩⟩ := ConLecheX86.F2.Prove.Walk.GoM.kids_letE hdec hv
  have ht32 : ty < 2 ^ 32 := handle_lt32 hok.wf het
  have hw32 : w < 2 ^ 32 := handle_lt32 hok.wf hev
  obtain ⟨-, -, -, et', het'⟩ := enter_spec' (args_size x ▸ Nat.le_refl _) hkn hsi1 hok.wf hAD het hen
  have hty'32 : ty' < 2 ^ 32 := handle_lt32 hc.ok.wf het'
  have hdecw : c.st.decodeE w = some ev := decodeE_ext hc.ext hev
  have hdecc := decodeE_ext hc.ext hdec
  obtain ⟨vv, hvv, -, hfl, hspan⟩ := node_at hc.ok hdecc
  rw [hc.ext.viewE? hv] at hvv
  cases hvv
  rw [show (Node.e (.letE ty w b)).units = 8 from rfl] at hspan
  obtain ⟨-, hu3⟩ := GoP.pack_units hfl.1 ht32 hw32
  have hu3' : c.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32 = BitVec.ofNat 32 w := by rw [hbx]; exact hu3
  have hhi : (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat = w :=
    GoP.kid_val hu3' hw32
  have hww : w + 3 ≤ c.img.us.length := (MkApp.kid_facts2 hc.ok (by rw [hdecw]; rfl)).2.1
  have hw3 : s.regs.rbx.toBitVec.toNat + 3 < c.img.us.length := by rw [hbx]; lia
  have hfw : (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat <
      c.img.us.length := by rw [hhi]; lia
  have hdecw' : c.st.decodeE (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat =
      some ev := by rw [hhi]; exact hdecw
  have hsac := hsa.of_grow hc.grow
  have hwS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsac.1
  have hwB : RdOK s.regs.r15.toBitVec (4 * c.img.us.length) := by rw [h15]; exact hsac.2.1
  have hrp : s.regs.rbp.toBitVec.toNat = t.regs.rbp.toBitVec.toNat := by rw [hbp]
  have hsiP : s.regs.rbp.toBitVec.toNat < satLbr := by rw [hrp]; exact hsi1
  have hr12 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = ty' := by
    simp only [BitVec.toNat_setWidth]; lia
  simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_open]
  rw [← h14, ← h15]
  have hcap : c.img.us.length ≤ 2 ^ 32 := by rw [hc.ok.arena.len]; exact hc.ok.wf2.cap_le
  xrun hk
  ·
    have hj : (BitVec.setWidth 16 s.regs.rbp.toBitVec).ult ((c.img.us.getD (BitVec.setWidth 64
        (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat 0#32 >>> 16).setWidth 16) = false := by
      assumption
    have hct := cut_of_jbe hc.ok hdecw' hsiP rfl hj
    rw [hhi, hrp] at hct
    xcut (.letV b c ty' w)
    · refine ⟨⟨hsp, h13, h14, h15, hdf, hkept⟩, hg, hbx, hbp, hr12, hhi, ⟨ty, w, hv⟩, ?_, by rw [het']; rfl,
        by rw [hdecw]; rfl,
        fun stp hcb h => left_let3 (args_size x ▸ Nat.le_refl _) hkn hok.wf hAD hv hty hwv hbb hsi1 het hen hdecw (enter_cut hct) hcb (decodeE_ext hc.ext heb) h, hc⟩
      intro b' st3 r st4 h3 hmk
      exact go_letE_runE hv hty hwv hbb hsi1 hen (enter_cut hct) h3 hmk
    · rw [h14, h15] at hm
      simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_open]
      xsep hm
  ·
    have hj : (BitVec.setWidth 16 s.regs.rbp.toBitVec).ult ((c.img.us.getD (BitVec.setWidth 64
        (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat 0#32 >>> 16).setWidth 16) = true := by
      assumption
    have hnc := nocut_of_jbe hc.ok hdecw' hsiP rfl hj
    rw [hhi] at hnc
    refine kid_call (x := x) (c := c) (E := ev)
      (F := (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t) ∗
        ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t) ∗ ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        R)
      ih (by xtgt) (by lia) hdd (by
        refine ClassRoom.at (hcr.let_v hok hc.grow hv (by lia) ?_) hhi
        show t.regs.rsp.toBitVec.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat + 48
        rw [hsp]
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
      ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_open]
      rw [hsp]
      xent
    · show s.regs.rsp.toBitVec.toNat % 16 = 0
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · refine kid_args hargs hc (hc.noLP hargs hv (Or.inr (Or.inl rfl)) hev hdecw) (by first | rfl | exact hbp | exact hbpB | (simp only [callEntry, MachineData.noMem]; exact hbp)) ?_ ?_ ?_ ?_ ?_
      · show (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat < 2 ^ 32
        rw [hhi]; exact hw32
      · exact hdecw'
      · exact hsiP
      · show lbrCut c.st (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat
          s.regs.rbp.toBitVec.toNat = false
        rw [hhi]; exact hnc
      · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat →
          (s.regs.rsp.toBitVec - 8).toNat + 48 + dm ≤ dd - 48 + x.lim.toNat
        have := hrsp; have := hfr
        rw [hsp]
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · exact kid_acc hacc hc h14 h15
    · exact stack_kid hstk (j := 48) (by lia) hdd (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    · intro ra' a' s' h1 h2 h3 h4 h5 hm'
      subst h1
      exact Runs.done (Or.inl (go_exh (h2.trans h14) (h3.trans h15) h4 (ConLecheX86.F2.Prove.Walk.GoM.Kept.trans' hkept h5)
        (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))))
    ·
      intro s' c' hpc h1 h2 h3 hc' hl hm'
      refine Runs.done (Or.inl (go_back5 (c := c') (key := keyOf x t) (sa := slotAddr x t) (bx := t.regs.rbx.toBitVec) (bp := t.regs.rbp.toBitVec) (r12 := t.regs.r12.toBitVec) (by lia) hdd hpc
        (h1.trans h14) (h2.trans h15) h3 (hc.of_kid (E := ev) (by rw [← h14]; exact hc')) ?_ ?_))
      · show Left _ _ _ _ _ _ _
        refine left_let2 (args_size x ▸ Nat.le_refl _) hkn hok.wf hAD hv hty hwv hbb hsi1 het hen (by rw [← hrp]; exact hnc) hdecw ?_
        rw [← hhi, ← hrp]; exact hl
      · rw [hsp, h14, h15] at hm'
        simp only [frame5]
        xsep hm'
    · intro s2 st' img' vi' gen' ws' hrun hok' hvok' hva' hgr hwl' hm' hsl'
      rw [hhi] at hrun
      obtain ⟨hc1, hen2, ⟨E', hE'⟩, hx2⟩ := hc.kid hkn hsiP hnc hdecw hrun hok' hvok' (by rw [← h14]; exact hva')
        hgr hwl' hm' hsl'
      rw [hrp] at hen2
      have hr32 : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := handle_lt32 hok'.wf hE'
      xrun hk
      xcut (.letV b ⟨st', img', vi', gen', ws'⟩ ty' s2.regs.rax.toBitVec.toNat)
      · refine ⟨⟨hsp, h13, h14, h15, rfl, hkept⟩, hg, hbx, hbp, hr12, ?_, ⟨ty, w, hv⟩, ?_,
          by rw [decodeE_ext hx2 het']; rfl, by rw [hE']; rfl,
          fun stp hcb h => left_let3 (args_size x ▸ Nat.le_refl _) hkn hok.wf hAD hv hty hwv hbb hsi1 het hen hdecw hen2 hcb (decodeE_ext hc1.ext heb) h, hc1⟩
        · simp only [BitVec.toNat_setWidth]; lia
        · intro b' st3 r st4 h3 hmk
          exact go_letE_runE hv hty hwv hbb hsi1 hen hen2 h3 hmk
      · rw [hsp, h14, h15] at hm
        simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_open] at hm ⊢
        xsep hm

end ConLecheX86.F2.Prove.Walk.GoN.B
