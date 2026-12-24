import ConLecheX86.F2.Prove.Walk.WnGBinT
import ConLecheX86.F2.Prove.Walk.WnBBase
import ConLecheX86.F2.Prove.Store.WordRd
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoN.B
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NInvQ Bnd FitsQ OldOK NumCells numW keyN slotN nPut nKey nRes wnWords wnSlots oWn)
open ConLecheX86.F2.Prove.Walk.GoM (BvKid any_absorb binNode bvar_noLP cut_of_jbe cut_of_ne enter_bvar_arg eq_of_range frame2 frame5 hot_call kid_binL kid_binR nocut_of_eq nocut_of_jbe node_at node_span range_of_eq stack_kid stage_tag tag_of_eq units_pos' view_tag1)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM

variable [XHost]

set_option maxHeartbeats 8000000 in
theorem r_binT {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.WnBCode.code_inst_rev_go_b k) {V : Tables2}
    {dm dd : Nat} (ih : GoBBelow V dm dd)
    (old : Older V dm) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64)
    (hcr : ClassRoom dm dd t.regs.rsp.toBitVec.toNat x.img.us t.regs.rdi.toBitVec.toNat) (hfr : 48 + dm ≤ dd ∧ 48 + dm ≤ t.regs.rsp.toBitVec.toNat) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (lam : Bool) (ty b : Nat) (c : St V)
    (ty' : Nat) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.binT lam ty b c ty') := by
  xenter hk
  obtain ⟨⟨hsp, h13, h14, h15, hdf, hkept⟩, hg, hbx, hbp, hdi, hv, hen, hc⟩ := hpre
  obtain ⟨hsa, hva, hwW, hrA, -⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hbpL, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, -⟩ :=
    id hargs
  simp only [MachineData.noMem] at hdi32 hdec hbpL hcut hrsp hsa hva
  have hdd48 : 48 + dm ≤ dd := by have := hfr.1; lia
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hth, hbh, ⟨et, het⟩, ⟨eb, heb⟩⟩ := ConLecheX86.F2.Prove.Walk.GoM.kids_bin hdec hv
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
  simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_open]
  rw [← h14, ← h15, ← hsp]
  have hcap : c.img.us.length ≤ 2 ^ 32 := by rw [hc.ok.arena.len]; exact hc.ok.wf2.cap_le
  have a2 : RdOK (s.regs.r15.toBitVec + s.regs.rbx.toBitVec * 4#64 + 8#64) 4 :=
    ConLecheX86.F2.Prove.Store.FixRun.rd_unit (n := 4) (c := 8) hB (by lia) (by decide)
  have aR : RdOK (s.regs.r15.toBitVec + (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)) * 4#64 + 2#64) 2 :=
    ConLecheX86.F2.Prove.Store.FixRun.rd_unit (n := 2) (c := 2) hB (by lia) (by decide)
  have aT : RdOK (s.regs.r15.toBitVec + (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)) * 4#64) 1 := ConLecheX86.F2.Prove.Store.FixRun.rd_unit0 (n := 1) hB (by lia)
  xnorm
  refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.WordRd.rd_u32 (a := s.regs.r15.toBitVec) (idx := s.regs.rbx.toBitVec) (us := c.img.us) (c := 8)
    (j := s.regs.rbx.toBitVec.toNat + 2) (by xent) rfl rfl hw3) (fun rd2 => ?_)
  refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.WordRd.rd_u16hi (a := s.regs.r15.toBitVec) (idx := (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32))) (us := c.img.us)
    (by xent) hbw) (fun rdR => ?_)
  refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.FixRun.rd_tagU (a := s.regs.r15.toBitVec) (idx := (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32))) (us := c.img.us)
    (by xent) hbw) (fun rdT => ?_)
  xrun hk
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
      simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_open]
      xsep hm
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
      simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_open]
      xsep hm
  ·
    have hj : ((s.regs.rbp.toBitVec + 1#64).setWidth 16).ult ((c.img.us.getD (BitVec.setWidth 64
        (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat 0#32 >>> 16).setWidth 16) = true := by
      assumption
    have hg1 : (s.regs.rbp.toBitVec + 1#64).ult 65535#64 = true := by assumption
    have hd1 : t.regs.rbp.toBitVec.toNat + 1 < satLbr := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, hrp1] at hg1; unfold satLbr; lia
    have hd1' : (s.regs.rbp.toBitVec + 1#64).toNat < satLbr := by rw [hrp1]; exact hd1
    have hnb := nocut_of_jbe hc.ok hdecb hd1' rfl hj
    rw [hhi] at hnb
    refine kid_callB (x := x) (c := c) (E := eb) (cw := kd48 x.k (s.regs.rbp.toBitVec + 1#64).toNat)
      (F := t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t ∗
        (t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t ∗ (t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec ∗
        (t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.rbp.toBitVec ∗ s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec ∗ R)
      ih (by xtgt) (by lia) hdd (by
        refine ClassRoom.at (hcr.bin_b hok hc.grow hv (by lia) ?_) hhi
        show t.regs.rsp.toBitVec.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat + 48
        rw [hsp]
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
      ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [afterCall, cellsAtW, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_open]
      xent
    · show s.regs.rsp.toBitVec.toNat % 16 = 0
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · refine kid_argsB hargs hc (by have h := hc.noLPb hargs hv (kid_binR lam ty b) heb heb'; exact (congrArg (fun n => Bnd x.r (n + x.b) eb) hrp1).mpr h) ?_ ?_ ?_ ?_ ?_ (key13B hargs (a := s.regs.r13.toBitVec) (by rw [h13]) hrp1 hd1')
      · show (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat < 2 ^ 32
        rw [hhi]; exact hb32
      · exact hdecb
      · exact hd1'
      · show lbrCut c.st (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat
          (s.regs.rbp.toBitVec + 1#64).toNat = false
        rw [hhi]; exact hnb
      · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat →
          (s.regs.rsp.toBitVec - 8).toNat + 48 + dm ≤ dd - 48 + x.lim.toNat
        have := hrsp; have := hfr
        rw [hsp]
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · exact kid_accW hacc hc h14 h15
    · exact stack_kid hstk (j := 48) (by lia) hdd (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    · intro ra' a' s' h1 h2 h3 h4 h5 hm'
      subst h1
      exact Runs.done (Or.inl (go_exh (h2.trans h14) (h3.trans h15) h4 (ConLecheX86.F2.Prove.Walk.GoM.Kept.trans' hkept h5)
        (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))))
    ·
      intro s' c' hpc h1 h2 h3 hc' hl hm'
      refine Runs.done (Or.inl (go_back5 (c := c') (key := keyOf x t) (sa := slotAddr x t) (bx := t.regs.rbx.toBitVec) (bp := t.regs.rbp.toBitVec) (r12 := t.regs.r12.toBitVec) (by lia) hdd hpc
        (h1.trans h14) (h2.trans h15) h3 (hc.of_kid (E := eb) (by rw [← h14]; exact hc')) ?_ ?_))
      · show Left _ _ _ _ _ _ _
        refine left_bin2 (args_size x ▸ Nat.le_refl _) hkn hok.wf hAD hv hth hbh hbpL het hen (by rw [← hrp1]; exact hnb) heb' ?_
        rw [← hhi, ← hrp1]; exact hl
      · simp only [cellsAtW] at hm'
        rw [hsp, h14, h15] at hm'
        simp only [frame5]
        xsep hm'
    · intro s2 st' img' vi' gen' ws' hrun hok' hvok' hva' hgr hwl' hm' hsl'
      have hrun' : instRevGoF2 memoNever x.args x.vs.length x.k b (s.regs.rbp.toBitVec + 1#64).toNat
          { st := c.st } = some (s2.regs.rax.toBitVec.toNat, { st := st' }) := by
        rw [← hhi]; exact hrun
      obtain ⟨hc1, hen2, ⟨E', hE'⟩, hx2⟩ := hc.kid hkn hd1' hnb heb' hrun' hok' hvok'
        (by rw [← h14]; exact hva') hgr hwl' hm' hsl'
      rw [hrp1] at hen2
      have hr32 : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := handle_lt32 hok'.wf hE'
      simp only [afterCall, cellsAtW, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_open]
      xrun hk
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
      · rw [hsp, h14, h15] at hm
        simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_open]
          at hm ⊢
        xsep hm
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
      simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_open]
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
    have hkN : (BitVec.ofNat 64 x.k).toNat = x.k := by have := x.top.isLt; rw [BitVec.toNat_ofNat]; lia
    have hdm := old.dm16
    refine way_call (dd := dd) (dd' := dd - 48) (D := dd - 40) (x := x) (t := t.noMem) (c := c) (j := x.k) (E := eb)
      (F := t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t ∗
        (t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t ∗ (t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec ∗
        (t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.rbp.toBitVec ∗ s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec ∗ R)
      old.old (old.goE (dd - 48)) rfl rfl rfl rfl (by xtgt) (fun _ => by xtgt) (by lia) (by lia) (by lia) ?_ ?_ hdf hargs hacc h14 h15 hc hkN
      (by show (s.regs.rbp.toBitVec + 1#64).toNat < 2 ^ 16; rw [hsat']; decide) hkn ?_ ?_ ?_ ?_ ?_
    · simp only [cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_open]
      xent
    · show s.regs.rsp.toBitVec.toNat % 16 = 0
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · exact hdecb
    · intro r gen ws e1 e2 e3 h13' hl' hsl' hm'
      refine oldG_argsE (s := _) hargs hc ?_ ?_ ?_ ?_ ?_ e1 e2 e3 h13' hl' hsl' hm'
      · show (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat < 2 ^ 32
        rw [hhi]; exact hb32
      · exact hdecb
      · exact hsat'
      · show lbrCut c.st (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat satLbr = false
        rw [hhi]; exact hnb
      · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat →
          (s.regs.rsp.toBitVec - 8).toNat + 48 + dm ≤ dd - 48 + x.lim.toNat
        have := hrsp; have := hfr
        rw [hsp]
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · show StackAt (dd - 40 - 8) (s.regs.rsp.toBitVec - 8)
      exact stack_kid hstk (j := 48) (by lia) hdd (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    · intro a' s' h1 h2 h3 h4 hm'
      subst h1
      exact Runs.done (Or.inl (go_exh (h2.trans h14) (h3.trans h15) h4 Kept.intro
        (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))))
    · intro s2 r13 st' img' vi' ws' hrun hc1 ⟨E', hE'⟩ hx2
      have hrun' : instRevGoF2 memoNever x.args x.vs.length x.k b satLbr
          { st := c.st } = some (s2.regs.rax.toBitVec.toNat, { st := st' }) := by
        rw [← hhi, ← hsat']; exact hrun
      have hen2 : Enter x b (t.regs.rbp.toBitVec.toNat + 1) c.st s2.regs.rax.toBitVec.toNat st' := by
        rw [hsat, Enter, enter_go hnb]; exact hrun'
      have hr32 : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := handle_lt32 hc1.ok.wf hE'
      have hr13 := r13_edge (rbp := s.regs.rbp.toBitVec + 1#64) hc1 (d := t.regs.rbp.toBitVec.toNat) (by unfold satLbr at hbpL; lia) hrp1 (by rw [hrp1, hsat]; exact Nat.le_refl _)
      have hrt := key13 hargs (a := t.regs.r13) (b := t.regs.rbp) rfl rfl
      simp only [afterWay, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_open]
      xrun hk
      xcut (.binB lam ⟨st', img', vi', x.gen, ws'⟩ ty' s2.regs.rax.toBitVec.toNat)
      · refine ⟨⟨by rw [hsp], UInt64.toBitVec_inj.mp (hr13.trans hrt.symm), h14, h15, rfl, hkept⟩, hg, hbx, ?_, ?_, ⟨ty, b, hv⟩, ?_, ?_, by rw [hE']; rfl,
          hc1⟩
        · simp only [BitVec.toNat_setWidth]; lia
        · simp only [BitVec.toNat_setWidth]; lia
        · intro r st3 hmk
          cases lam
          · exact go_forallE_runE hv hth hbh hbpL hen hen2 hmk
          · exact go_lam_runE hv hth hbh hbpL hen hen2 hmk
        · show (st'.decodeE ty').isSome
          rw [decodeE_ext hx2 hEt']; rfl
      · rw [hsp, h14, h15] at hm
        simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_open]
          at hm ⊢
        xsep hm

end ConLecheX86.F2.Prove.Walk.GoN.B
