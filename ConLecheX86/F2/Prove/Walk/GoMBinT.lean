import ConLecheX86.F2.Prove.Walk.GoMBinBase

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM

variable [XHost]

set_option maxHeartbeats 8000000 in
theorem r_binT {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.GoCode.code_inst_rev_go_m k) {V : Tables2}
    {dm dd : Nat} (ih : GoBelow V dm dd)
    (he : GoEBelow V dm dd) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (lam : Bool) (ty b : Nat) (c : St V)
    (ty' : Nat) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.binT lam ty b c ty') := by
  xenter hk
  obtain ⟨⟨hsp, h13, h14, h15, hdf, hkept⟩, hg, hbx, hbp, hdi, hv, hen, hc⟩ := hpre
  obtain ⟨hsa, hva, hwW, hrA⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hbpL, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, -⟩ :=
    id hargs
  simp only [MachineData.noMem] at hdi32 hdec hbpL hcut hrsp hsa hva
  have hdd48 : 48 + dm ≤ dd := by have := hrsp hg; lia
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hth, hbh, ⟨et, het⟩, ⟨eb, heb⟩⟩ := kids_bin hdec hv
  obtain ⟨-, -, -, ⟨Et', hEt'⟩⟩ := enter_spec' (args_size x ▸ Nat.le_refl _) hkn hbpL hok.wf hAD het hen
  have ht'32 : ty' < 2 ^ 32 := handle_lt32 hc.ok.wf hEt'
  have heb' : c.st.decodeE b = some eb := decodeE_ext hc.ext heb
  have hb32 : b < 2 ^ 32 := handle_lt32 hok.wf heb
  have hdecc := decodeE_ext hc.ext hdec
  obtain ⟨v, hvc, -, hfl, hspan⟩ := node_at hc.ok hdecc
  rw [hc.ext.viewE? hv] at hvc
  cases hvc
  obtain ⟨-, hu2, hu3⟩ := rbin_units hfl hspan
  have hw2 : c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0 = BitVec.ofNat 32 b := by rw [hbx]; exact hu2
  have hhi : (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = b :=
    GoP.kid_val hw2 hb32
  have hw3 : s.regs.rbx.toBitVec.toNat + 2 < c.img.us.length := by rw [hbx]; lia
  have hbw : (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat <
      c.img.us.length := by
    rw [hhi]; lia
  have hdecb : c.st.decodeE (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat =
      some eb := by rw [hhi]; exact heb'
  have hsac := StoreAcc2.of_grow hsa hc.grow
  rw [← h14, ← h15] at hsac
  have hS := hsac.state
  have hB := hsac.arena
  have hbpB : s.regs.rbp.toBitVec = t.regs.rbp.toBitVec := by rw [hbp]
  have hrp1 : (s.regs.rbp.toBitVec + 1#64).toNat = t.regs.rbp.toBitVec.toNat + 1 := by
    have : t.regs.rbp.toBitVec.toNat < 2 ^ 64 - 1 := by unfold satLbr at hbpL; lia
    rw [BitVec.toNat_add, hbp]; simp only [BitVec.toNat_ofNat]; lia
  simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [← h14, ← h15, ← hsp]
  xstep 5
  rotate_left
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp 
    (rbin_rd32 (B := s.regs.r15.toBitVec) (us := c.img.us) 8 2 (by xent) hw3 rfl)
    (rbin_acc 8 2 4 hB hw3 (by decide)))) WrM.reg32 ?_
  xnorm
  refine wpS_cmp (RdM.mem AddrEq.base_idx_disp (rbin_rd16 (B := s.regs.r15.toBitVec) (us := c.img.us) (by xent) hbw)
    (rbin_acc 2 0 2 hB hbw (by decide))) (OpRdM.of_rm RdM.reg16) ?_
  xnorm
  xstep 1
  ·
    have hj : ((s.regs.rbp.toBitVec + 1#64).setWidth 16).ult ((c.img.us.getD (BitVec.setWidth 64
        (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat 0#32 >>> 16).setWidth 16) = false := by
      assumption
    have hg1 : (s.regs.rbp.toBitVec + 1#64).ult 65535#64 = true := by assumption
    have hd1 : t.regs.rbp.toBitVec.toNat + 1 < satLbr := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, hrp1] at hg1; unfold satLbr; lia
    have hcb := cut_of_jbe hc.ok hdecb (by rw [hrp1]; exact hd1) rfl hj
    rw [hhi, hrp1] at hcb
    xcut (.binB lam c ty' b)
    · refine ⟨⟨by rw [hsp], h13, h14, h15, hdf, hkept⟩, hg, hbx, ?_, hhi, ⟨ty, b, hv⟩, ?_, by rw [hEt']; rfl,
        by rw [heb']; rfl, hc⟩
      · simp only [BitVec.toNat_setWidth]; lia
      · intro r st3 hmk
        cases lam
        · exact go_forallE_runE hv hth hbh hbpL hen (enter_cut hcb) hmk
        · exact go_lam_runE hv hth hbh hbpL hen (enter_cut hcb) hmk
    · rw [hsp, h14, h15] at hm
      simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xsep hm
  refine wpS_cmp (RdM.mem AddrEq.base_idx_disp (rbin_rd8 (B := s.regs.r15.toBitVec) (us := c.img.us) (by xent) hbw)
    (rbin_acc 0 0 1 hB hbw (by decide))) OpRdM.imm ?_
  xnorm
  xstep 1
  ·
    have hj : ((s.regs.rbp.toBitVec + 1#64).setWidth 16).ult ((c.img.us.getD (BitVec.setWidth 64
        (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat 0#32 >>> 16).setWidth 16) = true := by
      assumption
    have hg1 : (s.regs.rbp.toBitVec + 1#64).ult 65535#64 = true := by assumption
    have hd1 : t.regs.rbp.toBitVec.toNat + 1 < satLbr := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, hrp1] at hg1; unfold satLbr; lia
    have hd1' : (s.regs.rbp.toBitVec + 1#64).toNat < satLbr := by rw [hrp1]; exact hd1
    have hnb := nocut_of_jbe hc.ok hdecb hd1' rfl hj
    rw [hhi, hrp1] at hnb
    have h1 : (c.img.us.getD (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat
        0#32).setWidth 8 = 1#8 := by
      first
      | assumption
      | (simp only [beq_iff_eq] at *; assumption)
    rw [hhi] at h1
    have hbk : BvKid c.st b (t.regs.rbp.toBitVec.toNat + 1) :=
      ⟨hnb, rbin_bv_of_tag hc.ok heb' h1, by rw [heb']; rfl⟩
    xcut (.binBv lam b c ty')
    · refine ⟨⟨by rw [hsp], h13, h14, h15, hdf, hkept⟩, hg, hbx, hrp1, hd1, ?_, hhi, ⟨ty, hv⟩, hbk, ?_,
        by rw [hEt']; rfl, hc⟩
      · simp only [BitVec.toNat_setWidth]; lia
      · intro b' st2 r st3 hen2 hmk
        cases lam
        · exact go_forallE_runE hv hth hbh hbpL hen hen2 hmk
        · exact go_lam_runE hv hth hbh hbpL hen hen2 hmk
    · rw [hsp, h14, h15] at hm
      simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xsep hm
  ·
    xrun hk
    have hj : ((s.regs.rbp.toBitVec + 1#64).setWidth 16).ult ((c.img.us.getD (BitVec.setWidth 64
        (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat 0#32 >>> 16).setWidth 16) = true := by
      assumption
    have hg1 : (s.regs.rbp.toBitVec + 1#64).ult 65535#64 = true := by assumption
    have hd1 : t.regs.rbp.toBitVec.toNat + 1 < satLbr := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, hrp1] at hg1; unfold satLbr; lia
    have hd1' : (s.regs.rbp.toBitVec + 1#64).toNat < satLbr := by rw [hrp1]; exact hd1
    have hnb := nocut_of_jbe hc.ok hdecb hd1' rfl hj
    rw [hhi] at hnb
    have hc48v : x.c48 = kd48 x.k t.regs.rbp.toBitVec.toNat := hc48 rfl
    have hd16 : t.regs.rbp.toBitVec.toNat + 1 < 2 ^ 16 := by have := hd1; unfold satLbr at this; lia
    have e1 : putW x.c48 4 Width.W32 (BitVec.setWidth 32 (x.c48 >>> 32) + 1#32) = kd48 x.k (s.regs.rbp.toBitVec + 1#64).toNat := by
      rw [hrp1, hc48v]; exact kd48_inc hd16
    rw [e1]
    refine kid_callB (x := x) (c := c) (E := eb) (cw := kd48 x.k (s.regs.rbp.toBitVec + 1#64).toNat)
      (F := t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t ∗
        (t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t ∗ (t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec ∗
        (t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.rbp.toBitVec ∗ s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec ∗ R)
      ih (by xtgt) (by lia) hdd ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
    · simp only [cellsAtW, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xent
    · show s.regs.rsp.toBitVec.toNat % 16 = 0
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · refine kid_argsBe hargs hc (hc.noLP hargs hv (kid_binR lam ty b) heb heb') (by first | rfl | simp only [callEntry, MachineData.noMem]) ?_ ?_ ?_ ?_ ?_
      · show (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat < 2 ^ 32
        rw [hhi]; exact hb32
      · exact hdecb
      · exact hd1'
      · show lbrCut c.st (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat
          (s.regs.rbp.toBitVec + 1#64).toNat = false
        rw [hhi]; exact hnb
      · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat →
          (s.regs.rsp.toBitVec - 8).toNat + 48 + dm ≤ dd - 48 + x.lim.toNat
        have := hrsp hg
        rw [hsp]
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · exact kid_accW hacc hc h14 h15
    · exact stack_kid hstk (j := 48) (by lia) hdd (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    · intro ra' a' s' h1 h2 h3 h4 h5 hm'
      subst h1
      exact Runs.done (Or.inl (go_exh (h2.trans h14) (h3.trans h15) h4 (Kept.trans' hkept h5)
        (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))))
    · intro s2 st' img' vi' gen' ws' hrun hok' hvok' hva' hgr hwl' hm' hsl'
      have hrun' : instRevGoF2 memoNever x.args x.vs.length x.k b (s.regs.rbp.toBitVec + 1#64).toNat
          { st := c.st } = some (s2.regs.rax.toBitVec.toNat, { st := st' }) := by
        rw [← hhi]; exact hrun
      obtain ⟨hc1, hen2, ⟨E', hE'⟩, hx2⟩ := hc.kid hkn hd1' hnb heb' hrun' hok' hvok'
        (by rw [← h14]; exact hva') hgr hwl' hm' hsl'
      rw [hrp1] at hen2
      have hr32 : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := handle_lt32 hok'.wf hE'
      simp only [cellsAtW, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xrun hk
      have e2 : putW (kd48 x.k (s.regs.rbp.toBitVec + 1#64).toNat) 4 Width.W32 (BitVec.setWidth 32 (kd48 x.k (s.regs.rbp.toBitVec + 1#64).toNat >>> 32) - 1#32) =
          x.c48 := by
        rw [hrp1, hc48v]; exact kd48_dec hd16
      xcut (.binB lam ⟨st', img', vi', gen', ws'⟩ ty' s2.regs.rax.toBitVec.toNat)
      · refine ⟨⟨by rw [hsp], h13, h14, h15, rfl, hkept⟩, hg, hbx, ?_, ?_, ⟨ty, b, hv⟩, ?_, ?_, by rw [hE']; rfl,
          hc1⟩
        · simp only [BitVec.toNat_setWidth]; lia
        · simp only [BitVec.toNat_setWidth]; lia
        · intro r st3 hmk
          cases lam
          · exact go_forallE_runE hv hth hbh hbpL hen hen2 hmk
          · exact go_lam_runE hv hth hbh hbpL hen hen2 hmk
        · show (st'.decodeE ty').isSome
          rw [decodeE_ext hx2 hEt']; rfl
      rw [e2] at hm
      · rw [hsp, h14, h15] at hm
        simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
          at hm ⊢
        xsep hm
  obtain ⟨ke, hke⟩ := rbin_at_e hk
  refine exit_goto_at hke (label_head hke rfl) rfl ?_
  xstep 1
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp 
    (rbin_rd32 (B := s.regs.r15.toBitVec) (us := c.img.us) 8 2 (by xent) hw3 rfl)
    (rbin_acc 8 2 4 hB hw3 (by decide)))) WrM.reg32 ?_
  xnorm
  refine wpS_movzx (RdM.mem AddrEq.base_idx_disp (rbin_rd16 (B := s.regs.r15.toBitVec) (us := c.img.us) (by xent) hbw)
    (rbin_acc 2 0 2 hB hbw (by decide))) WrM.reg32 ?_
  xnorm
  xrun hk
  ·
    have hg1 : (s.regs.rbp.toBitVec + 1#64).ult 65535#64 = false := by assumption
    have hsat : t.regs.rbp.toBitVec.toNat + 1 = satLbr := by
      simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat, hrp1] at hg1
      unfold satLbr at hbpL ⊢; lia
    have hcb : lbrCut c.st b satLbr = true := by
      refine cut_of_ne hc.ok heb' (fun h => ?_)
      rw [← hhi] at h
      exact absurd (eq_of_range h) (beq_eq_false_iff_ne.mp (by assumption))
    have hen2 : Enter x b (t.regs.rbp.toBitVec.toNat + 1) c.st b c.st := by rw [hsat]; exact enter_cut hcb
    xcut (.binB lam c ty' b)
    · refine ⟨⟨by rw [hsp], h13, h14, h15, hdf, hkept⟩, hg, hbx, ?_, hhi, ⟨ty, b, hv⟩, ?_, by rw [hEt']; rfl,
        by rw [heb']; rfl, hc⟩
      · simp only [BitVec.toNat_setWidth]; lia
      · intro r st3 hmk
        cases lam
        · exact go_forallE_runE hv hth hbh hbpL hen hen2 hmk
        · exact go_lam_runE hv hth hbh hbpL hen hen2 hmk
    · rw [hsp, h14, h15] at hm
      simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xsep hm
  ·
    have hg1 : (s.regs.rbp.toBitVec + 1#64).ult 65535#64 = false := by assumption
    have hsat : t.regs.rbp.toBitVec.toNat + 1 = satLbr := by
      simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat, hrp1] at hg1
      unfold satLbr at hbpL ⊢; lia
    have hsat' : (s.regs.rbp.toBitVec + 1#64).toNat = satLbr := by rw [hrp1]; exact hsat
    have hnb : lbrCut c.st b satLbr = false := by
      refine nocut_of_eq hc.ok heb' ?_
      rw [← hhi]
      exact range_of_eq (by assumption)
    have hc48v : x.c48 = kd48 x.k t.regs.rbp.toBitVec.toNat := hc48 rfl
    have hd16 : t.regs.rbp.toBitVec.toNat + 1 < 2 ^ 16 := by rw [hsat]; decide
    have e1 : putW x.c48 4 Width.W32 (BitVec.setWidth 32 (x.c48 >>> 32) + 1#32) = kd48 x.k satLbr := by
      rw [← hsat, hc48v]; exact kd48_inc hd16
    rw [e1]
    refine kid_callE (x := x) (c := c) (E := eb) (cw := kd48 x.k satLbr)
      (F := t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t ∗
        (t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t ∗ (t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec ∗
        (t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.rbp.toBitVec ∗ s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec ∗ R)
      he (by xtgt) (by lia) hdd ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
    · simp only [cellsAtW, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xent
    · show s.regs.rsp.toBitVec.toNat % 16 = 0
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · refine kid_argsE hargs hc (hc.noLP hargs hv (kid_binR lam ty b) heb heb') ?_ ?_ ?_ ?_ ?_
      · show (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat < 2 ^ 32
        rw [hhi]; exact hb32
      · exact hdecb
      · exact hsat'
      · show lbrCut c.st (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat satLbr = false
        rw [hhi]; exact hnb
      · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat →
          (s.regs.rsp.toBitVec - 8).toNat + 48 + dm ≤ dd - 48 + x.lim.toNat
        have := hrsp hg
        rw [hsp]
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · exact kid_accE hacc hc h14 h15
    · exact stack_kid hstk (j := 48) (by lia) hdd (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    · intro ra' a' s' h1 h2 h3 h4 h5 hm'
      subst h1
      exact Runs.done (Or.inl (go_exh (h2.trans h14) (h3.trans h15) h4 (Kept.trans' hkept h5)
        (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))))
    · intro s2 st' img' vi' gen' ws' hrun hok' hvok' hva' hgr hwl' hm' hsl'
      have hrun' : instRevGoF2 memoNever x.args x.vs.length x.k b satLbr
          { st := c.st } = some (s2.regs.rax.toBitVec.toNat, { st := st' }) := by
        rw [← hhi, ← hsat']; exact hrun
      obtain ⟨hc1, hen2, ⟨E', hE'⟩, hx2⟩ := hc.kidE hkn hnb heb' hrun' hok' hvok'
        (by rw [← h14]; exact hva') hgr hwl' hm' hsl'
      rw [← hsat] at hen2
      have hr32 : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := handle_lt32 hok'.wf hE'
      simp only [cellsAtW, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xrun hk
      have e2 : putW (kd48 x.k satLbr) 4 Width.W32 (BitVec.setWidth 32 (kd48 x.k satLbr >>> 32) - 1#32) = x.c48 := by
        rw [← hsat, hc48v]; exact kd48_dec hd16
      xcut (.binB lam ⟨st', img', vi', gen', ws'⟩ ty' s2.regs.rax.toBitVec.toNat)
      · refine ⟨⟨by rw [hsp], h13, h14, h15, rfl, hkept⟩, hg, hbx, ?_, ?_, ⟨ty, b, hv⟩, ?_, ?_, by rw [hE']; rfl,
          hc1⟩
        · simp only [BitVec.toNat_setWidth]; lia
        · simp only [BitVec.toNat_setWidth]; lia
        · intro r st3 hmk
          cases lam
          · exact go_forallE_runE hv hth hbh hbpL hen hen2 hmk
          · exact go_lam_runE hv hth hbh hbpL hen hen2 hmk
        · show (st'.decodeE ty').isSome
          rw [decodeE_ext hx2 hEt']; rfl
      rw [e2] at hm
      · rw [hsp, h14, h15] at hm
        simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
          at hm ⊢
        xsep hm

end ConLecheX86.F2.Prove.Walk.GoM
