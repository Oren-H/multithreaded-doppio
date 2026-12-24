import ConLecheX86.F2.Prove.Walk.GoMAppLem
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

/-! ## `appAv`: the second child a bound variable past the cutoff -/

set_option maxHeartbeats 8000000 in
theorem r_appAv {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.GoCode.code_inst_rev_go_m k) {V : Tables2}
    {dm dd : Nat} (ih : GoBelow V dm dd) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (a : Nat) (c : St V) (f' : Nat) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.appAv a c f') := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hg, hbx, hdi, ⟨hcutA, ⟨i, hvA⟩, hdA⟩, hcont, hf', hc⟩ :=
    hpre
  obtain ⟨hsa, hva, hwW, hrA⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hsi1, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, -⟩ :=
    id hargs
  simp only at hdi32 hdec hsi1 hcut hrsp hsa hva
  have hdd48 : 48 + dm ≤ dd := by have := hrsp hg; lia
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨Ea, hEa⟩ := Option.isSome_iff_exists.mp hdA
  obtain ⟨v, hv, -, hfl, hspan⟩ := node_at hc.ok hEa
  rw [hvA] at hv; cases hv
  obtain ⟨hdi', hi16⟩ := bvar_facts hc.ok.wf hvA hcutA hsi1
  subst hdi
  rw [← hbp] at hsi1 hdi' hcutA hcont
  obtain ⟨ef, hEf'⟩ := Option.isSome_iff_exists.mp hf'
  have hsa' := hsa.of_grow hc.grow
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa'.state
  have hB : RdOK s.regs.r15.toBitVec (4 * c.img.us.length) := by rw [h15]; exact hsa'.arena
  have hw2 : s.regs.rdi.toBitVec.toNat + 6 ≤ c.img.us.length := by
    have := hspan; simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ↓reduceIte] at this; lia
  have hw3 : s.regs.rdi.toBitVec.toNat + 2 + 1 < c.img.us.length := by lia
  have hfl' : u64At c.img.us (s.regs.rdi.toBitVec.toNat + 2) = BitVec.ofNat 64 i := hfl.1
  have hrA' : RdOK (x.top - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length) := hrA
  have hrc : (BitVec.ofNat 64 i - s.regs.rbp.toBitVec).toNat = i - s.regs.rbp.toBitVec.toNat := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hkN : (BitVec.ofNat 64 x.k).toNat = x.k := by rw [BitVec.toNat_ofNat]; lia
  simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [← h14, ← h15, ← hsp]
  have hcap : c.img.us.length ≤ 2 ^ 32 := by rw [hc.ok.arena.len]; exact hc.ok.wf2.cap_le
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
    have hag := app_args_get x hjn
    obtain ⟨Ew, hEw⟩ : ∃ Ew, c.st.decodeE (x.vs.getD (x.vs.length - 1 - (i - s.regs.rbp.toBitVec.toNat)) 0#32).toNat =
        some Ew := app_arg_dec hc.args hag
    have hwk := MkApp.kid_facts2 hc.ok (by rw [hEw]; rfl)
    clear hfl hfl' hj
    refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp
      (rbin_rdarg (A := x.top) (b := BitVec.ofNat 64 i - s.regs.rbp.toBitVec) (vs := x.vs) _ (by xent) hrc hjv htop)
      (rbin_accarg _ hrA' hrc hjv htop))) WrM.reg32 ?_
    xnorm
    xstep 1
    ·
      rename_i h0
      have h0' : i - s.regs.rbp.toBitVec.toNat = 0 := app_neg_zero hrc h0
      clear h0
      xcut (.appA c f' (x.vs.getD (x.vs.length - 1 - (i - s.regs.rbp.toBitVec.toNat)) 0#32).toNat)
      · refine ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hg, hbx, MkApp.zext_toNat _, ?_, hf', by rw [hEw]; rfl,
          hc⟩
        intro r st3 hm
        exact hcont _ _ r st3 (enter_bvar_arg hcutA hvA hj' hkn (args_size x ▸ Nat.le_refl _) hag (Or.inl h0')) hm
      · rw [hsp, h14, h15] at hm
        simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
        xsep hm
    ·
      rename_i hne
      have h0 : i - s.regs.rbp.toBitVec.toNat ≠ 0 := app_neg_ne_zero hrc hne
      clear hne
      obtain ⟨vw, hvw⟩ : ∃ vw, x.vs.getD (x.vs.length - 1 - (i - s.regs.rbp.toBitVec.toNat)) 0#32 = vw := ⟨_, rfl⟩
      rw [hvw] at hEw hwk hag ⊢
      have hsw : (BitVec.setWidth 64 vw).toNat = vw.toNat := MkApp.zext_toNat vw
      have hvwL : (BitVec.setWidth 64 vw).toNat < c.img.us.length := by lia
      refine wpS_cmp (RdM.mem AddrEq.base_idx_disp (rbin_rd16 (B := s.regs.r15.toBitVec) (us := c.img.us) (by xent) hvwL)
        (rbin_acc 2 0 2 hB hvwL (by decide))) (OpRdM.of_rm RdM.reg16) ?_
      xnorm
      xrun hk
      ·
        have hjbe : (BitVec.setWidth 16 s.regs.rbp.toBitVec).ult
            (BitVec.setWidth 16 (c.img.us.getD (BitVec.setWidth 64 vw).toNat 0#32 >>> 16)) = false := by assumption
        rw [hsw] at hjbe
        have hcut1 : lbrCut c.st vw.toNat s.regs.rbp.toBitVec.toNat = true := cut_of_jbe hc.ok hEw hsi1 rfl hjbe
        xcut (.appA c f' vw.toNat)
        · refine ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hg, hbx, hsw, ?_, hf', by rw [hEw]; rfl, hc⟩
          intro r st3 hm
          exact hcont _ _ r st3 (enter_bvar_arg hcutA hvA hj' hkn (args_size x ▸ Nat.le_refl _) hag (Or.inr hcut1)) hm
        · rw [hsp, h14, h15] at hm
          simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
          xsep hm
      ·
        refine kid_call3 (x := x) (c := c) (E := Ea)
            (F := t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t ∗
              (t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t ∗ s.regs.rsp.toBitVec ↦₆₄ t.regs.rbx.toBitVec ∗ R)
            ih (by xtgt) (by lia) hdd ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
        · simp only [cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
          xent
        · show s.regs.rsp.toBitVec.toNat % 16 = 0
          rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        · refine kid_args hargs hc (fun _ => bvar_noLP hEa hvA) (by kd_rbp) ?_ ?_ ?_ ?_ ?_
          · exact handle_lt32 hc.ok.wf hEa
          · exact hEa
          · exact hsi1
          · exact hcutA
          · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat →
              (s.regs.rsp.toBitVec - 8).toNat + 48 + dm ≤ dd - 32 + x.lim.toNat
            have := hrsp hg
            rw [hsp]
            ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        · exact kid_acc hacc hc h14 h15
        · exact stack_kid hstk (j := 32) (by lia) hdd (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
        · intro ra' a2 s' h1 h2 h3 h4 h5 hm'
          subst h1
          exact Runs.done (Or.inl (go_exh (h2.trans h14) (h3.trans h15) h4 (Kept.trans' hkept h5)
            (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
        · intro s2 st' img' vi' gen' ws' hrun hok' hvok' hva' hgr hwl' hm' hsl'
          obtain ⟨hc1, hen2, ⟨E', hE'⟩, hx2⟩ := hc.kid hkn hsi1 hcutA hEa hrun hok' hvok'
            (by rw [← h14]; exact hva') hgr hwl' hm' hsl'
          xrun hk
          xcut (.appA ⟨st', img', vi', gen', ws'⟩ f' s2.regs.rax.toBitVec.toNat)
          · refine ⟨⟨hsp, hbp, h12, h13, h14, h15, rfl, hkept⟩, hg, hbx, rfl, ?_, ?_, by rw [hE']; rfl, hc1⟩
            · intro r st3 hm
              exact hcont _ _ r st3 hen2 hm
            · show (st'.decodeE f').isSome
              rw [decodeE_ext hx2 hEf']; rfl
          · rw [hsp, h14, h15] at hm
            simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
            xsep hm
  ·
    xrun hk
    refine kid_call3 (x := x) (c := c) (E := Ea)
        (F := t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t ∗
          (t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t ∗ s.regs.rsp.toBitVec ↦₆₄ t.regs.rbx.toBitVec ∗ R)
        ih (by xtgt) (by lia) hdd ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
    · simp only [cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xent
    · show s.regs.rsp.toBitVec.toNat % 16 = 0
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · refine kid_args hargs hc (fun _ => bvar_noLP hEa hvA) (by kd_rbp) ?_ ?_ ?_ ?_ ?_
      · exact handle_lt32 hc.ok.wf hEa
      · exact hEa
      · exact hsi1
      · exact hcutA
      · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat →
          (s.regs.rsp.toBitVec - 8).toNat + 48 + dm ≤ dd - 32 + x.lim.toNat
        have := hrsp hg
        rw [hsp]
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · exact kid_acc hacc hc h14 h15
    · exact stack_kid hstk (j := 32) (by lia) hdd (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    · intro ra' a2 s' h1 h2 h3 h4 h5 hm'
      subst h1
      exact Runs.done (Or.inl (go_exh (h2.trans h14) (h3.trans h15) h4 (Kept.trans' hkept h5)
        (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
    · intro s2 st' img' vi' gen' ws' hrun hok' hvok' hva' hgr hwl' hm' hsl'
      obtain ⟨hc1, hen2, ⟨E', hE'⟩, hx2⟩ := hc.kid hkn hsi1 hcutA hEa hrun hok' hvok'
        (by rw [← h14]; exact hva') hgr hwl' hm' hsl'
      xrun hk
      xcut (.appA ⟨st', img', vi', gen', ws'⟩ f' s2.regs.rax.toBitVec.toNat)
      · refine ⟨⟨hsp, hbp, h12, h13, h14, h15, rfl, hkept⟩, hg, hbx, rfl, ?_, ?_, by rw [hE']; rfl, hc1⟩
        · intro r st3 hm
          exact hcont _ _ r st3 hen2 hm
        · show (st'.decodeE f').isSome
          rw [decodeE_ext hx2 hEf']; rfl
      · rw [hsp, h14, h15] at hm
        simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
        xsep hm

end ConLecheX86.F2.Prove.Walk.GoM
