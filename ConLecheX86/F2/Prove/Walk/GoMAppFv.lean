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

/-! ## `appFv`: the first child a bound variable past the cutoff, read inline -/

set_option maxHeartbeats 8000000 in
theorem r_appFv {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.GoCode.code_inst_rev_go_m k) {V : Tables2}
    {dm dd : Nat} (ih : GoBelow V dm dd) (x : GoMArgs V) (R : SepProp) (ra : Int64)
    (t : MachineData) (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem)
    (hstk : StackOK dd t) (hdd : dd < 2 ^ 64) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (f a : Nat) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.appFv f a) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hg, hbx, hdi, hv, hcutf, ⟨i, hvf⟩, hdff⟩ := hpre
  obtain ⟨hsa, hva, hwW, hrA⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hsi1, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, -⟩ :=
    id hargs
  simp only at hdi32 hdec hsi1 hcut hrsp hsa hva
  have hdd48 : 48 + dm ≤ dd := by have := hrsp hg; lia
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hk16' : KOK x.vs.length x.k := hk16 rfl
  have hc0 : StOK x t.regs.r14.toBitVec (St.init x) := StOK.init hargs hva
  obtain ⟨hfh, hah, ⟨ef, hef⟩, ⟨ea, hea⟩⟩ := kids_app hdec hv
  have hf32 : f < 2 ^ 32 := handle_lt32 hok.wf hef
  obtain ⟨v, hv1, -, hfl, hspan⟩ := node_at hok hef
  rw [hvf] at hv1; cases hv1
  obtain ⟨hdi', hi16⟩ := bvar_facts hok.wf hvf hcutf hsi1
  subst hdi
  rw [← hbp] at hsi1 hdi' hcutf
  have hwS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.state
  have hwB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15]; exact hsa.arena
  have hw2 : s.regs.rdi.toBitVec.toNat + 6 ≤ x.img.us.length := by
    have := hspan; simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ↓reduceIte] at this; lia
  have hw3 : s.regs.rdi.toBitVec.toNat + 2 + 1 < x.img.us.length := by lia
  have hfl' : u64At x.img.us (s.regs.rdi.toBitVec.toNat + 2) = BitVec.ofNat 64 i := hfl.1
  have hrA' : RdOK (x.top - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length) := hrA
  simp only [frame3, cellsAt, St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [← h14, ← h15, ← hsp]
  have hrc : (BitVec.ofNat 64 i - s.regs.rbp.toBitVec).toNat = i - s.regs.rbp.toBitVec.toNat := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hkN : (BitVec.ofNat 64 x.k).toNat = x.k := by rw [BitVec.toNat_ofNat]; lia
  have hcap : x.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf2.cap_le
  xstep 1
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp
    (rbin_rd64 (B := s.regs.r15.toBitVec) (us := x.img.us) 8 2 (by xent) hw3 rfl)
    (rbin_acc 8 3 8 hwB hw3 (by decide)))) WrM.reg64 ?_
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
    have hag := af_args_get x hjn
    obtain ⟨Ew, hEw⟩ : ∃ Ew, x.st.decodeE (x.vs.getD (x.vs.length - 1 - (i - s.regs.rbp.toBitVec.toNat)) 0#32).toNat =
        some Ew := af_arg_dec hAD hag
    have hwk := MkApp.kid_facts2 hok (by rw [hEw]; rfl)
    refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp
      (rbin_rdarg (A := x.top) (b := BitVec.ofNat 64 i - s.regs.rbp.toBitVec) (vs := x.vs) _ (by xent) hrc hjv htop)
      (rbin_accarg _ hrA' hrc hjv htop))) WrM.reg32 ?_
    xnorm
    xstep 1
    ·
      rename_i h0
      have h0' : i - s.regs.rbp.toBitVec.toNat = 0 := af_neg0 hrc (by simpa using h0)
      xcut (.appFw (s.regs.rdi.toBitVec.toNat) a (St.init x)
        (x.vs.getD (x.vs.length - 1 - (i - s.regs.rbp.toBitVec.toNat)) 0#32).toNat)
      · refine ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hg, hbx, ?_, hv, ?_, hc0⟩
        · first | rfl | assumption | lia | (simp only [BitVec.toNat_setWidth]; lia)
        · rw [← hbp]
          exact enter_bvar_arg hcutf hvf hj' hkn (args_size x ▸ Nat.le_refl _) hag (Or.inl h0')
      · rw [hsp, h14, h15] at hm
        simp only [frame3, cellsAt, St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells,
          StateCells]
        xsep hm
    ·
      obtain ⟨vw, hvw⟩ : ∃ vw, x.vs.getD (x.vs.length - 1 - (i - s.regs.rbp.toBitVec.toNat)) 0#32 = vw := ⟨_, rfl⟩
      rw [hvw] at hEw hwk hag ⊢
      have hsw : (BitVec.setWidth 64 vw).toNat = vw.toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by lia)]
      have hvwL : (BitVec.setWidth 64 vw).toNat < x.img.us.length := by lia
      refine wpS_cmp (RdM.mem AddrEq.base_idx_disp (rbin_rd16 (B := s.regs.r15.toBitVec) (us := x.img.us) (by xent) hvwL)
        (rbin_acc 2 0 2 hwB hvwL (by decide))) (OpRdM.of_rm RdM.reg16) ?_
      xnorm
      xrun hk
      ·
        have hjbe : (BitVec.setWidth 16 s.regs.rbp.toBitVec).ult
            (BitVec.setWidth 16 (x.img.us.getD (BitVec.setWidth 64 vw).toNat 0#32 >>> 16)) = false := by assumption
        rw [hsw] at hjbe
        have hcut1 : lbrCut x.st vw.toNat s.regs.rbp.toBitVec.toNat = true := cut_of_jbe hok hEw hsi1 rfl hjbe
        xcut (.appFw (s.regs.rdi.toBitVec.toNat) a (St.init x) vw.toNat)
        · refine ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hg, hbx, ?_, hv, ?_, hc0⟩
          · first | rfl | assumption | lia | (simp only [BitVec.toNat_setWidth]; lia)
          · rw [← hbp]
            exact enter_bvar_arg hcutf hvf hj' hkn (args_size x ▸ Nat.le_refl _) hag (Or.inr hcut1)
        · rw [hsp, h14, h15] at hm
          simp only [frame3, cellsAt, St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells,
            StateCells]
          xsep hm
      ·
        refine kid_call3 (x := x) (c := St.init x) (E := ef)
          (F := t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t ∗
            (t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t ∗ s.regs.rsp.toBitVec ↦₆₄ t.regs.rbx.toBitVec ∗ R)
          ih (by xtgt) (by lia) hdd ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
        · simp only [cellsAt, St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
          xent
        · show s.regs.rsp.toBitVec.toNat % 16 = 0
          rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        · refine kid_args hargs hc0 (hc0.noLP hargs hv (Or.inl rfl) hef hef) (by kd_rbp) ?_ ?_ ?_ ?_ ?_
          · show s.regs.rdi.toBitVec.toNat < 2 ^ 32
            exact hf32
          · show x.st.decodeE s.regs.rdi.toBitVec.toNat = some ef
            exact hef
          · exact hsi1
          · exact hcutf
          · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat →
              (s.regs.rsp.toBitVec - 8).toNat + 48 + dm ≤ dd - 32 + x.lim.toNat
            have := hrsp hg
            rw [hsp]
            ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        · exact kid_acc hacc hc0 h14 h15
        · exact stack_kid hstk (j := 32) (by lia) hdd (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
        · intro ra' a' s' h1 h2 h3 h4 h5 hm'
          subst h1
          exact Runs.done (Or.inl (go_exh (h2.trans h14) (h3.trans h15) h4 (Kept.trans' hkept h5)
            (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
        · intro s2 st' img' vi' gen' ws' hrun hok' hvok' hva' hgr hwl' hm' hsl'
          try simp only [] at hrun
          obtain ⟨hc1, hen2, -, -⟩ := hc0.kid hkn hsi1 hcutf hef hrun hok' hvok' (by rw [← h14]; exact hva')
            hgr hwl' hm' hsl'
          xrun hk
          xcut (.appFw (s.regs.rdi.toBitVec.toNat) a ⟨st', img', vi', gen', ws'⟩ s2.regs.rax.toBitVec.toNat)
          · refine ⟨⟨hsp, hbp, h12, h13, h14, h15, rfl, hkept⟩, hg, hbx, ?_, hv, ?_, hc1⟩
            · first | rfl | assumption | lia | (simp only [BitVec.toNat_setWidth]; lia)
            · rw [← hbp]; exact hen2
          · rw [hsp, h14, h15] at hm
            simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
              at hm ⊢
            xsep hm
  ·
    xrun hk
    refine kid_call3 (x := x) (c := St.init x) (E := ef)
      (F := t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t ∗
        (t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t ∗ s.regs.rsp.toBitVec ↦₆₄ t.regs.rbx.toBitVec ∗ R)
      ih (by xtgt) (by lia) hdd ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
    · simp only [cellsAt, St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xent
    · show s.regs.rsp.toBitVec.toNat % 16 = 0
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · refine kid_args hargs hc0 (hc0.noLP hargs hv (Or.inl rfl) hef hef) (by kd_rbp) ?_ ?_ ?_ ?_ ?_
      · show s.regs.rdi.toBitVec.toNat < 2 ^ 32
        exact hf32
      · show x.st.decodeE s.regs.rdi.toBitVec.toNat = some ef
        exact hef
      · exact hsi1
      · exact hcutf
      · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat →
          (s.regs.rsp.toBitVec - 8).toNat + 48 + dm ≤ dd - 32 + x.lim.toNat
        have := hrsp hg
        rw [hsp]
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · exact kid_acc hacc hc0 h14 h15
    · exact stack_kid hstk (j := 32) (by lia) hdd (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    · intro ra' a' s' h1 h2 h3 h4 h5 hm'
      subst h1
      exact Runs.done (Or.inl (go_exh (h2.trans h14) (h3.trans h15) h4 (Kept.trans' hkept h5)
        (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
    · intro s2 st' img' vi' gen' ws' hrun hok' hvok' hva' hgr hwl' hm' hsl'
      try simp only [] at hrun
      obtain ⟨hc1, hen2, -, -⟩ := hc0.kid hkn hsi1 hcutf hef hrun hok' hvok' (by rw [← h14]; exact hva')
        hgr hwl' hm' hsl'
      xrun hk
      xcut (.appFw (s.regs.rdi.toBitVec.toNat) a ⟨st', img', vi', gen', ws'⟩ s2.regs.rax.toBitVec.toNat)
      · refine ⟨⟨hsp, hbp, h12, h13, h14, h15, rfl, hkept⟩, hg, hbx, ?_, hv, ?_, hc1⟩
        · first | rfl | assumption | lia | (simp only [BitVec.toNat_setWidth]; lia)
        · rw [← hbp]; exact hen2
      · rw [hsp, h14, h15] at hm
        simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
        xsep hm

end ConLecheX86.F2.Prove.Walk.GoM
