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
theorem r_binBv {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.GoCode.code_inst_rev_go_m k) {V : Tables2}
    {dm dd : Nat} (ih : GoBelow V dm dd) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (lam : Bool) (b : Nat) (c : St V)
    (ty' : Nat) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.binBv lam b c ty') := by
  xenter hk
  obtain ⟨⟨hsp, h13, h14, h15, hdf, hkept⟩, hg, hbx, hrbp, hd1, hr12, hdi, ⟨ty, hv⟩, ⟨hcutB, ⟨i, hvi⟩, hdecB⟩,
    hcont, hty', hc⟩ := hpre
  obtain ⟨hsa, hva, hwW, hrA⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hbpL, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, -⟩ :=
    id hargs
  simp only [MachineData.noMem] at hdi32 hdec hbpL hcut hrsp hsa hva
  have hdd48 : 48 + dm ≤ dd := by have := hrsp hg; lia
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨eb, heb⟩ := Option.isSome_iff_exists.mp hdecB
  obtain ⟨et, het⟩ := Option.isSome_iff_exists.mp hty'
  have hb32 : b < 2 ^ 32 := handle_lt32 hc.ok.wf heb
  have ht32 : ty' < 2 ^ 32 := handle_lt32 hc.ok.wf het
  obtain ⟨vb, hvb, -, hflb, hspanb⟩ := node_at hc.ok heb
  rw [hvi] at hvb
  cases hvb
  have hd1' : s.regs.rbp.toBitVec.toNat < satLbr := by rw [hrbp]; exact hd1
  have hnb : lbrCut c.st b s.regs.rbp.toBitVec.toNat = false := by rw [hrbp]; exact hcutB
  obtain ⟨hdi', hi16⟩ := bvar_facts hc.ok.wf hvi hnb hd1'
  have hfl' : u64At c.img.us (s.regs.rdi.toBitVec.toNat + 2) = BitVec.ofNat 64 i := by rw [hdi]; exact hflb.1
  have hw2 : s.regs.rdi.toBitVec.toNat + 6 ≤ c.img.us.length := by
    have := hspanb; simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ↓reduceIte] at this; lia
  have hw3 : s.regs.rdi.toBitVec.toNat + 2 + 1 < c.img.us.length := by lia
  have hrA' : RdOK (x.top - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length) := hrA
  have hsac := StoreAcc2.of_grow hsa hc.grow
  rw [← h14, ← h15] at hsac
  have hS := hsac.state
  have hB := hsac.arena
  have hrc : (BitVec.ofNat 64 i - s.regs.rbp.toBitVec).toNat = i - s.regs.rbp.toBitVec.toNat := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hkN : (BitVec.ofNat 64 x.k).toNat = x.k := by rw [BitVec.toNat_ofNat]; lia
  simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [← h14, ← h15, ← hsp]
  xstep 1
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp 
    (rbin_rd64 (B := s.regs.r15.toBitVec) (us := c.img.us) 8 2 (by xent) hw3 rfl)
    (rbin_acc 8 3 8 hB hw3 (by decide)))) WrM.reg64 ?_
  xnorm
  xstep 5
  rotate_left
  ·
    rename_i hj
    rw [hfl'] at hj ⊢
    have hj' : i - s.regs.rbp.toBitVec.toNat < x.k := by
      simp only [BitVec.ult, decide_eq_true_eq, hrc, hkN] at hj; exact hj
    have hjv : i - s.regs.rbp.toBitVec.toNat < x.vs.length := by lia
    have hjn : x.vs.length - 1 - (i - s.regs.rbp.toBitVec.toNat) < x.vs.length := by lia
    have hag := rbin_args_get x hjn
    obtain ⟨Ew, hEw⟩ : ∃ Ew, c.st.decodeE (x.vs.getD (x.vs.length - 1 - (i - s.regs.rbp.toBitVec.toNat)) 0#32).toNat =
        some Ew := rbin_arg_dec hc.args hag
    have hwk := MkApp.kid_facts2 hc.ok (by rw [hEw]; rfl)
    refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp 
      (rbin_rdarg (A := x.top) (b := BitVec.ofNat 64 i - s.regs.rbp.toBitVec) (vs := x.vs) _ (by xent) hrc hjv htop)
      (rbin_accarg _ hrA' hrc hjv htop))) WrM.reg32 ?_
    xnorm
    xstep 1
    rotate_left
    ·
      rename_i hne
      obtain ⟨vw, hvw⟩ : ∃ vw, x.vs.getD (x.vs.length - 1 - (i - s.regs.rbp.toBitVec.toNat)) 0#32 = vw := ⟨_, rfl⟩
      rw [hvw] at hEw hwk hag ⊢
      have hsw : (BitVec.setWidth 64 vw).toNat = vw.toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by lia)]
      have hvwL : (BitVec.setWidth 64 vw).toNat < c.img.us.length := by lia
      have hK : BitVec.ofNat 64 i - s.regs.rbp.toBitVec = BitVec.ofNat 64 (i - s.regs.rbp.toBitVec.toNat) :=
        BitVec.eq_of_toNat_eq (by rw [hrc, BitVec.toNat_ofNat]; lia)
      have h0 : i - s.regs.rbp.toBitVec.toNat ≠ 0 := by
        intro h; rw [hK, h] at hne; simp at hne
      refine wpS_cmp (RdM.mem AddrEq.base_idx_disp (rbin_rd16 (B := s.regs.r15.toBitVec) (us := c.img.us) (by xent) hvwL)
        (rbin_acc 2 0 2 hB hvwL (by decide))) (OpRdM.of_rm RdM.reg16) ?_
      xnorm
      xrun hk
      ·
        have hjbe : (BitVec.setWidth 16 s.regs.rbp.toBitVec).ult
            (BitVec.setWidth 16 (c.img.us.getD (BitVec.setWidth 64 vw).toNat 0#32 >>> 16)) = false := by assumption
        rw [hsw] at hjbe
        have hcut1 : lbrCut c.st vw.toNat s.regs.rbp.toBitVec.toNat = true := cut_of_jbe hc.ok hEw hd1' rfl hjbe
        have hen : Enter x b (t.regs.rbp.toBitVec.toNat + 1) c.st vw.toNat c.st :=
          enter_bvar_arg hcutB hvi (by rw [← hrbp]; exact hj') hkn (args_size x ▸ Nat.le_refl _)
            (by rw [← hrbp]; exact hag) (Or.inr (by rw [← hrbp]; exact hcut1)) (by rw [← hrbp]; exact hdi')
        xcut (.binB lam c ty' vw.toNat)
        · refine ⟨⟨by rw [hsp], h13, h14, h15, hdf, hkept⟩, hg, hbx, hr12, ?_, ⟨ty, b, hv⟩,
            fun r st3 hmk => hcont _ _ _ _ hen hmk, hty', by rw [hEw]; rfl, hc⟩
          simp only [BitVec.toNat_setWidth]; lia
        · rw [hsp, h14, h15] at hm
          simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
          xsep hm
      ·
        have hc48v : x.c48 = kd48 x.k t.regs.rbp.toBitVec.toNat := hc48 rfl
        have hd16 : t.regs.rbp.toBitVec.toNat + 1 < 2 ^ 16 := by have := hd1; unfold satLbr at this; lia
        have e1 : putW x.c48 4 Width.W32 (BitVec.setWidth 32 (x.c48 >>> 32) + 1#32) = kd48 x.k s.regs.rbp.toBitVec.toNat := by
          rw [hrbp, hc48v]; exact kd48_inc hd16
        rw [e1]
        refine kid_callB (x := x) (c := c) (E := eb) (cw := kd48 x.k s.regs.rbp.toBitVec.toNat)
          (F := t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t ∗
            (t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t ∗ (t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec ∗
            (t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.rbp.toBitVec ∗ s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec ∗ R)
          ih (by xtgt) (by lia) hdd ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
        · simp only [cellsAtW, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
          xent
        · show s.regs.rsp.toBitVec.toNat % 16 = 0
          rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        · refine kid_argsBe hargs hc (fun _ => bvar_noLP heb hvi) (by first | rfl | simp only [callEntry, MachineData.noMem]) ?_ ?_ ?_ ?_ ?_
          · show s.regs.rdi.toBitVec.toNat < 2 ^ 32
            rw [hdi]; exact hb32
          · show c.st.decodeE s.regs.rdi.toBitVec.toNat = some eb
            rw [hdi]; exact heb
          · exact hd1'
          · show lbrCut c.st s.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat = false
            rw [hdi]; exact hnb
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
          have hrun' : instRevGoF2 memoNever x.args x.vs.length x.k b s.regs.rbp.toBitVec.toNat
              { st := c.st } = some (s2.regs.rax.toBitVec.toNat, { st := st' }) := by
            rw [← hdi]; exact hrun
          obtain ⟨hc1, hen2, ⟨E', hE'⟩, hx2⟩ := hc.kid hkn hd1' hnb heb hrun' hok' hvok'
            (by rw [← h14]; exact hva') hgr hwl' hm' hsl'
          rw [hrbp] at hen2
          have hr32 : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := handle_lt32 hok'.wf hE'
          simp only [cellsAtW, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
          xrun hk
          have e2 : putW (kd48 x.k s.regs.rbp.toBitVec.toNat) 4 Width.W32 (BitVec.setWidth 32 (kd48 x.k s.regs.rbp.toBitVec.toNat >>> 32) - 1#32) =
              x.c48 := by
            rw [hrbp, hc48v]; exact kd48_dec hd16
          xcut (.binB lam ⟨st', img', vi', gen', ws'⟩ ty' s2.regs.rax.toBitVec.toNat)
          · refine ⟨⟨by rw [hsp], h13, h14, h15, rfl, hkept⟩, hg, hbx, hr12, ?_, ⟨ty, b, hv⟩,
              fun r st3 hmk => hcont _ _ _ _ hen2 hmk, ?_, by rw [hE']; rfl, hc1⟩
            · simp only [BitVec.toNat_setWidth]; lia
            · show (st'.decodeE ty').isSome
              rw [decodeE_ext hx2 het]; rfl
          rw [e2] at hm
          · rw [hsp, h14, h15] at hm
            simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
              at hm ⊢
            xsep hm
    ·
      rename_i h0
      xrun hk
      have h0' : i - s.regs.rbp.toBitVec.toNat = 0 := by
        have h00 : (-(BitVec.ofNat 64 i - s.regs.rbp.toBitVec)).toNat = 0 := by rw [h0]; try rfl
        rw [BitVec.toNat_neg, hrc] at h00
        lia
      obtain ⟨vw, hvw⟩ : ∃ vw, x.vs.getD (x.vs.length - 1 - (i - s.regs.rbp.toBitVec.toNat)) 0#32 = vw := ⟨_, rfl⟩
      rw [hvw] at hEw hwk hag ⊢
      have hen : Enter x b (t.regs.rbp.toBitVec.toNat + 1) c.st vw.toNat c.st :=
        enter_bvar_arg hcutB hvi (by rw [← hrbp]; exact hj') hkn (args_size x ▸ Nat.le_refl _)
          (by rw [← hrbp]; exact hag) (Or.inl (by rw [← hrbp]; exact h0')) (by rw [← hrbp]; exact hdi')
      xcut (.binB lam c ty' vw.toNat)
      · refine ⟨⟨by rw [hsp], h13, h14, h15, hdf, hkept⟩, hg, hbx, hr12, ?_, ⟨ty, b, hv⟩,
          fun r st3 hmk => hcont _ _ _ _ hen hmk, hty', by rw [hEw]; rfl, hc⟩
        simp only [BitVec.toNat_setWidth]; lia
      · rw [hsp, h14, h15] at hm
        simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
        xsep hm
  ·
    xrun hk
    have hc48v : x.c48 = kd48 x.k t.regs.rbp.toBitVec.toNat := hc48 rfl
    have hd16 : t.regs.rbp.toBitVec.toNat + 1 < 2 ^ 16 := by have := hd1; unfold satLbr at this; lia
    have e1 : putW x.c48 4 Width.W32 (BitVec.setWidth 32 (x.c48 >>> 32) + 1#32) = kd48 x.k s.regs.rbp.toBitVec.toNat := by
      rw [hrbp, hc48v]; exact kd48_inc hd16
    rw [e1]
    refine kid_callB (x := x) (c := c) (E := eb) (cw := kd48 x.k s.regs.rbp.toBitVec.toNat)
      (F := t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t ∗
        (t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t ∗ (t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec ∗
        (t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.rbp.toBitVec ∗ s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec ∗ R)
      ih (by xtgt) (by lia) hdd ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
    · simp only [cellsAtW, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xent
    · show s.regs.rsp.toBitVec.toNat % 16 = 0
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · refine kid_argsBe hargs hc (fun _ => bvar_noLP heb hvi) (by first | rfl | simp only [callEntry, MachineData.noMem]) ?_ ?_ ?_ ?_ ?_
      · show s.regs.rdi.toBitVec.toNat < 2 ^ 32
        rw [hdi]; exact hb32
      · show c.st.decodeE s.regs.rdi.toBitVec.toNat = some eb
        rw [hdi]; exact heb
      · exact hd1'
      · show lbrCut c.st s.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat = false
        rw [hdi]; exact hnb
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
      have hrun' : instRevGoF2 memoNever x.args x.vs.length x.k b s.regs.rbp.toBitVec.toNat
          { st := c.st } = some (s2.regs.rax.toBitVec.toNat, { st := st' }) := by
        rw [← hdi]; exact hrun
      obtain ⟨hc1, hen2, ⟨E', hE'⟩, hx2⟩ := hc.kid hkn hd1' hnb heb hrun' hok' hvok'
        (by rw [← h14]; exact hva') hgr hwl' hm' hsl'
      rw [hrbp] at hen2
      have hr32 : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := handle_lt32 hok'.wf hE'
      simp only [cellsAtW, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xrun hk
      have e2 : putW (kd48 x.k s.regs.rbp.toBitVec.toNat) 4 Width.W32 (BitVec.setWidth 32 (kd48 x.k s.regs.rbp.toBitVec.toNat >>> 32) - 1#32) =
          x.c48 := by
        rw [hrbp, hc48v]; exact kd48_dec hd16
      xcut (.binB lam ⟨st', img', vi', gen', ws'⟩ ty' s2.regs.rax.toBitVec.toNat)
      · refine ⟨⟨by rw [hsp], h13, h14, h15, rfl, hkept⟩, hg, hbx, hr12, ?_, ⟨ty, b, hv⟩,
          fun r st3 hmk => hcont _ _ _ _ hen2 hmk, ?_, by rw [hE']; rfl, hc1⟩
        · simp only [BitVec.toNat_setWidth]; lia
        · show (st'.decodeE ty').isSome
          rw [decodeE_ext hx2 het]; rfl
      rw [e2] at hm
      · rw [hsp, h14, h15] at hm
        simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
          at hm ⊢
        xsep hm

end ConLecheX86.F2.Prove.Walk.GoM
