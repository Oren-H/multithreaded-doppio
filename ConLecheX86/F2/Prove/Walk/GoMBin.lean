import ConLecheX86.F2.Prove.Walk.GoMBinBase
import ConLecheX86.F2.Prove.Walk.GoMBinTv
import ConLecheX86.F2.Prove.Walk.GoMBinT
import ConLecheX86.F2.Prove.Walk.GoMBinBv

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
theorem r_bin {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.GoCode.code_inst_rev_go_m k) {V : Tables2}
    {dm dd : Nat} (ih : GoBelow V dm dd) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (lam : Bool) (ty b : Nat) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.bin lam ty b) := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, -, hg, hv⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hsa, hva, hwW, hrA⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hbpL, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, -⟩ :=
    id hargs
  simp only [MachineData.noMem] at hdi32 hdec hbpL hcut hrsp hsa hva
  have hc0 : StOK x t.regs.r14.toBitVec (St.init x) := StOK.init hargs hva
  have hdd48 : 48 + dm ≤ dd := by have := hrsp hg; lia
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hth, hbh, ⟨et, het⟩, ⟨eb, heb⟩⟩ := kids_bin hdec hv
  have ht32 : ty < 2 ^ 32 := handle_lt32 hok.wf het
  have hb32 : b < 2 ^ 32 := handle_lt32 hok.wf heb
  obtain ⟨v, hv', -, hfl, hspan⟩ := node_at hok hdec
  rw [hv] at hv'
  cases hv'
  obtain ⟨hu1, -, hu3⟩ := rbin_units hfl hspan
  have hdiB : s.regs.rdi.toBitVec = t.regs.rdi.toBitVec := by rw [hdi]
  have hbpB : s.regs.rbp.toBitVec = t.regs.rbp.toBitVec := by rw [hbp]
  have hw1 : x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0 = BitVec.ofNat 32 ty := by rw [hdiB]; exact hu1
  have hw3 : s.regs.rdi.toBitVec.toNat + 1 < x.img.us.length := by rw [hdiB]; lia
  have hlo : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat = ty :=
    GoP.kid_val hw1 ht32
  have hfw : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat <
      x.img.us.length := by
    rw [hlo]; lia
  have hdect : x.st.decodeE (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat =
      some et := by rw [hlo]; exact het
  have hbpL' : s.regs.rbp.toBitVec.toNat < satLbr := by rw [hbpB]; exact hbpL
  have hsa' := hsa
  rw [← h14, ← h15] at hsa'
  have hS := hsa'.state
  have hB := hsa'.arena
  have e8 : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - 24#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e16 : s.regs.rsp.toBitVec - 16#64 = t.regs.rsp.toBitVec - 32#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e24 : s.regs.rsp.toBitVec - 24#64 = t.regs.rsp.toBitVec - 40#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsw : WrOK (s.regs.rsp.toBitVec - 24#64) 24 := by
    refine hstk.2.within ?_
    rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [frame2, cellsAt, St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [← h14, ← h15, ← hsp]
  xstep 5
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp 
    (rbin_rd32 (B := s.regs.r15.toBitVec) (us := x.img.us) 4 1 (by xent) hw3 rfl)
    (rbin_acc 4 1 4 hB hw3 (by decide)))) WrM.reg32 ?_
  xnorm
  refine wpS_cmp (RdM.mem AddrEq.base_idx_disp (rbin_rd16 (B := s.regs.r15.toBitVec) (us := x.img.us) (by xent) hfw)
    (rbin_acc 2 0 2 hB hfw (by decide))) (OpRdM.of_rm RdM.reg16) ?_
  xnorm
  xstep 1
  ·
    have hj : (s.regs.rbp.toBitVec.setWidth 16).ult ((x.img.us.getD (BitVec.setWidth 64
        (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32 >>> 16).setWidth 16) = false := by
      assumption
    have hct := cut_of_jbe hok hdect hbpL' rfl hj
    rw [hlo, hbpB] at hct
    xcut (.binT lam ty b (St.init x) ty)
    · refine ⟨⟨by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), h13, h14, h15, hdf, hkept⟩, hg, hdi, hbp, hlo, hv, enter_cut hct, hc0⟩
    · rw [e8, e16, e24, hsp, hbx, hbp, h12, h14, h15] at hm
      rw [show dd - 16 - 8 - 8 - 8 = dd - 40 by lia] at hm
      simp only [frame5, cellsAt, St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xsep hm
  refine wpS_cmp (RdM.mem AddrEq.base_idx_disp (rbin_rd8 (B := s.regs.r15.toBitVec) (us := x.img.us) (by xent) hfw)
    (rbin_acc 0 0 1 hB hfw (by decide))) OpRdM.imm ?_
  xnorm
  xstep 1
  ·
    have hj : (s.regs.rbp.toBitVec.setWidth 16).ult ((x.img.us.getD (BitVec.setWidth 64
        (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32 >>> 16).setWidth 16) = true := by
      assumption
    have hnt := nocut_of_jbe hok hdect hbpL' rfl hj
    rw [hlo, hbpB] at hnt
    have h1 : (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat
        0#32).setWidth 8 = 1#8 := by
      first
      | assumption
      | (simp only [beq_iff_eq] at *; assumption)
    rw [hlo] at h1
    have hbk : BvKid x.st ty t.regs.rbp.toBitVec.toNat := ⟨hnt, rbin_bv_of_tag hok het h1, by rw [het]; rfl⟩
    xcut (.binTv lam ty b)
    · exact ⟨⟨by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), h13, h14, h15, hdf, hkept⟩, hg, hdi, hbp, hlo, hv, hbk⟩
    · rw [e8, e16, e24, hsp, hbx, hbp, h12, h14, h15] at hm
      rw [show dd - 16 - 8 - 8 - 8 = dd - 40 by lia] at hm
      simp only [frame5, cellsAt, St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xsep hm
  ·
    have hj : (s.regs.rbp.toBitVec.setWidth 16).ult ((x.img.us.getD (BitVec.setWidth 64
        (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32 >>> 16).setWidth 16) = true := by
      assumption
    have hnt := nocut_of_jbe hok hdect hbpL' rfl hj
    rw [hlo] at hnt
    refine kid_call (x := x) (c := St.init x) (E := et)
      (F := (s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec ∗
        (s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec ∗
        (s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec ∗ s.regs.rsp.toBitVec ↦₆₄ slotAddr x t ∗
        (t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t ∗ t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ R)
      ih (by xtgt) (by lia) hdd ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
    · simp only [cellsAt, St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      rw [show dd - 16 - 8 - 8 - 8 = dd - 40 by lia]
      xent
    · show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · refine kid_args hargs hc0 (hc0.noLP hargs hv (kid_binL lam ty b) het het) (by kd_rbp) ?_ ?_ ?_ ?_ ?_
      · show (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat < 2 ^ 32
        rw [hlo]; exact ht32
      · exact hdect
      · exact hbpL'
      · show lbrCut x.st (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat
          s.regs.rbp.toBitVec.toNat = false
        rw [hlo]; exact hnt
      · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 24#64 - 8).toNat →
          (s.regs.rsp.toBitVec - 24#64 - 8).toNat + 48 + dm ≤ dd - 48 + x.lim.toNat
        have := hrsp hg
        rw [hsp]
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · exact kid_acc hacc hc0 h14 h15
    · exact stack_kid hstk (j := 48) (by lia) hdd (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    · intro ra' a' s' h1 h2 h3 h4 h5 hm'
      subst h1
      exact Runs.done (Or.inl (go_exh (h2.trans h14) (h3.trans h15) h4 (Kept.trans' hkept h5)
        (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))))
    · intro s2 st' img' vi' gen' ws' hrun hok' hvok' hva' hgr hwl' hm' hsl'
      have hrun' : instRevGoF2 memoNever x.args x.vs.length x.k ty s.regs.rbp.toBitVec.toNat { st := x.st } =
          some (s2.regs.rax.toBitVec.toNat, { st := st' }) := by
        rw [← hlo]; exact hrun
      obtain ⟨hc1, hen, ⟨E', hE'⟩, -⟩ := hc0.kid hkn hbpL' hnt het hrun' hok' hvok'
        (by rw [← h14]; exact hva') hgr hwl' hm' hsl'
      have hr32 : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := handle_lt32 hok'.wf hE'
      xrun hk
      xcut (.binT lam ty b ⟨st', img', vi', gen', ws'⟩ s2.regs.rax.toBitVec.toNat)
      · refine ⟨⟨by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), h13, h14, h15, rfl, hkept⟩, hg, hdi, hbp, ?_, hv,
          by rw [← hbpB]; exact hen, hc1⟩
        simp only [BitVec.toNat_setWidth]; lia
      · rw [e8, e16, e24, hsp, hbx, hbp, h12, h14, h15] at hm
        simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
          at hm ⊢
        xsep hm

set_option maxHeartbeats 8000000 in
theorem r_binB {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.GoCode.code_inst_rev_go_m k) {V : Tables2}
    {dm dd : Nat} (cal : CalleesM V dm) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (lam : Bool) (c : St V) (ty' b' : Nat) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.binB lam c ty' b') := by
  xenter hk
  obtain ⟨⟨hsp, h13, h14, h15, hdf, hkept⟩, hg, hbx, h12, hdi, ⟨ty, b, hv⟩, hcont, hty', hb', hc⟩ := hpre
  obtain ⟨hsa, hva, hwW, hrA⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hbpL, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, -⟩ :=
    id hargs
  simp only [MachineData.noMem] at hdi32 hdec hbpL hcut hrsp hsa hva
  have hdd48 : 48 + dm ≤ dd := by have := hrsp hg; lia
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨et, het⟩ := Option.isSome_iff_exists.mp hty'
  obtain ⟨eb, heb⟩ := Option.isSome_iff_exists.mp hb'
  have ht32 : ty' < 2 ^ 32 := handle_lt32 hc.ok.wf het
  have hb32 : b' < 2 ^ 32 := handle_lt32 hc.ok.wf heb
  have htag : (c.img.us.getD s.regs.rbx.toBitVec.toNat 0#32).setWidth 8 =
      BitVec.ofNat 8 (tagOf (.e (binNode lam ty b))) := by
    rw [hbx, ← rbin_sw8]; exact stage_tag hok hc.grow hdec hv
  have hspan := node_span hok hv
  have hglen := hc.grow.len
  have hrb : s.regs.rbx.toBitVec.toNat < c.img.us.length := by
    have := units_pos' (binNode lam ty b)
    rw [hbx]; lia
  have hsac : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec c.img := by
    rw [h14, h15]; exact hsa.of_grow hc.grow
  have hS := hsac.state
  have hB := hsac.arena
  have hstk0 : StackAt 0 (s.regs.rsp.toBitVec - 8) :=
    (stack_kid hstk (j := 48) (by lia) hdd (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))).mono (by lia) (by lia)
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hr12 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r12.toBitVec)).toNat = ty' := by
    simp only [BitVec.toNat_setWidth]; lia
  have hrdi : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = b' := by
    simp only [BitVec.toNat_setWidth]; lia
  simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [← h14, ← h15, ← hsp]
  cases lam
  ·
    simp only [binNode, Bool.false_eq_true, ite_false] at htag
    xstep 3
    refine wpS_cmp (RdM.mem AddrEq.base_idx_disp (rbin_rd8 (B := s.regs.r15.toBitVec) (us := c.img.us) (by xent) hrb)
      (rbin_acc 0 0 1 hB hrb (by decide))) OpRdM.imm ?_
    xnorm
    xrun hk
    ·
      exfalso
      have h6 : (c.img.us.getD s.regs.rbx.toBitVec.toNat 0#32).setWidth 8 = 6#8 := by assumption
      rw [htag] at h6
      simp [tagOf] at h6
    refine hot_call (mk := Store.mkForallE2) (st := c.st) (img := c.img) (f := ty') (a := b')
      (F := t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t ∗
        (t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t ∗ (t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec ∗
        (t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.rbp.toBitVec ∗ s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec ∗
        V.cells s.regs.r14.toBitVec c.vi ∗ WalkCellsM s.regs.r14.toBitVec x.toGoArgs x.gen c.ws x.c48 ∗ R)
      cal.pi (by xtgt) (by lia) hdd ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
    · simp only [StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xent
    · exact hal0
    · exact ⟨hc.ok, hty', hb', hr12, hrdi⟩
    · exact hsac
    · exact hstk0
    · intro ra' a2 s' h1 h2 h3 h4 h5 hm'
      subst h1
      exact Runs.done (Or.inl (go_exh (h2.trans h14) (h3.trans h15) h4 (Kept.trans' hkept h5)
        (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb
          hm'))))))))))
    · intro s2 st' img' hrun hok' hgr
      obtain ⟨-, hxt, -⟩ := mkForallE2_spec hc.ok.wf het heb hrun
      have hc1 : StOK x t.regs.r14.toBitVec ⟨st', img', c.vi, c.gen, c.ws⟩ :=
        hc.maker hok' (cal.keep.pi hrun hc.ok hok' hgr hc.vok) hc.vacc hgr hxt
      xrun hk
      xcut (.out3 ⟨st', img', c.vi, c.gen, c.ws⟩ s2.regs.rax.toBitVec.toNat)
      · exact ⟨⟨by rw [hsp], h13, h14, h15, rfl, hkept⟩, hg, rfl, hcont _ _ hrun, hc1⟩
      · rw [hsp, h14, h15] at hm
        simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
          at hm ⊢
        xsep hm
  ·
    simp only [binNode, ite_true] at htag
    xstep 3
    refine wpS_cmp (RdM.mem AddrEq.base_idx_disp (rbin_rd8 (B := s.regs.r15.toBitVec) (us := c.img.us) (by xent) hrb)
      (rbin_acc 0 0 1 hB hrb (by decide))) OpRdM.imm ?_
    xnorm
    xrun hk
    refine hot_call (mk := Store.mkLam2) (st := c.st) (img := c.img) (f := ty') (a := b')
      (F := t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t ∗
        (t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t ∗ (t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec ∗
        (t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.rbp.toBitVec ∗ s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec ∗
        V.cells s.regs.r14.toBitVec c.vi ∗ WalkCellsM s.regs.r14.toBitVec x.toGoArgs x.gen c.ws x.c48 ∗ R)
      cal.lam (by xtgt) (by lia) hdd ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
    · simp only [StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xent
    · exact hal0
    · exact ⟨hc.ok, hty', hb', hr12, hrdi⟩
    · exact hsac
    · exact hstk0
    · intro ra' a2 s' h1 h2 h3 h4 h5 hm'
      subst h1
      exact Runs.done (Or.inl (go_exh (h2.trans h14) (h3.trans h15) h4 (Kept.trans' hkept h5)
        (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb
          hm'))))))))))
    · intro s2 st' img' hrun hok' hgr
      obtain ⟨-, hxt, -⟩ := mkLam2_spec hc.ok.wf het heb hrun
      have hc1 : StOK x t.regs.r14.toBitVec ⟨st', img', c.vi, c.gen, c.ws⟩ :=
        hc.maker hok' (cal.keep.lam hrun hc.ok hok' hgr hc.vok) hc.vacc hgr hxt
      xrun hk
      xcut (.out3 ⟨st', img', c.vi, c.gen, c.ws⟩ s2.regs.rax.toBitVec.toNat)
      · exact ⟨⟨by rw [hsp], h13, h14, h15, rfl, hkept⟩, hg, rfl, hcont _ _ hrun, hc1⟩
      · rw [hsp, h14, h15] at hm
        simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
          at hm ⊢
        xsep hm

end ConLecheX86.F2.Prove.Walk.GoM
