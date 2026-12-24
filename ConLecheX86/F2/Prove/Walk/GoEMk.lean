import ConLecheX86.F2.Prove.Walk.GoEBin

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoE
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM
open_if_ns ConLecheX86.F2.Prove.Walk.GoM

/-- The tag byte of a unit through the zero-extension. -/
theorem sw8 (u : BitVec 32) : (BitVec.setWidth 64 u).setWidth 8 = BitVec.setWidth 8 u := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := u.isLt
  rw [Nat.mod_eq_of_lt (by lia : u.toNat < 2 ^ 64)]

variable [XHost]

set_option maxHeartbeats 8000000 in
theorem r_appA {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.GoCode.code_inst_rev_go_e k) {V : Tables2}
    {dm dd : Nat} (cal : CalleesM V dm) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goEC V dm dd).args x t.noMem) (hacc : (goEC V dm dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (c : GoM.St V) (f' a' : Nat) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.appA c f' a') := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept⟩, hg, hbx, hbp⟩, h12, hdi, hcont, hf', ha', hc⟩ := hpre
  obtain ⟨hsa, hva, hwW, hrA⟩ := id hacc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlim, hrsp, -⟩ := id hargs
  simp only [MachineData.noMem] at hrsp hsa hva
  have hdd48 : 48 + dm ≤ dd := by have := hrsp hg; lia
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨ef, hef⟩ := Option.isSome_iff_exists.mp hf'
  obtain ⟨ea, hea⟩ := Option.isSome_iff_exists.mp ha'
  have hf32 : f' < 2 ^ 32 := handle_lt32 hc.ok.wf hef
  have ha32 : a' < 2 ^ 32 := handle_lt32 hc.ok.wf hea
  have hsac : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec c.img := by
    rw [h14, h15]; exact hsa.of_grow hc.grow
  have hS := hsac.state
  have hB := hsac.arena
  have hstk0 : StackAt 0 (s.regs.rsp.toBitVec - 8) :=
    (GoM.stack_kid hstk (j := 48) (by lia) hdd (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))).mono (by lia) (by lia)
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hr12 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r12.toBitVec)).toNat = f' := by
    simp only [BitVec.toNat_setWidth]; lia
  have hrdi : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = a' := by
    simp only [BitVec.toNat_setWidth]; lia
  simp only [GoM.frame5, GoM.cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [← h14, ← h15, ← hsp]
  xrun hk
  refine GoM.hot_call (mk := Store.mkApp2) (st := c.st) (img := c.img) (f := f') (a := a')
    (F := t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (t.regs.rsp.toBitVec - 8#64) ↦₆₄ GoM.keyOf x t ∗
      (t.regs.rsp.toBitVec - 16#64) ↦₆₄ GoM.slotAddr x t ∗ (t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec ∗
      (t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.rbp.toBitVec ∗ s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec ∗
      V.cells s.regs.r14.toBitVec c.vi ∗ WalkCellsM s.regs.r14.toBitVec x.toGoArgs x.gen c.ws x.c48 ∗ R)
    cal.app (by xtgt) (by lia) hdd ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
  · simp only [StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
    xent
  · exact hal0
  · exact ⟨hc.ok, hf', ha', hr12, hrdi⟩
  · exact hsac
  · exact hstk0
  · intro ra' a2 s' h1 h2 h3 h4 h5 hm'
    subst h1
    exact Runs.done (Or.inl (GoM.go_exh (dm := dm) (h2.trans h14) (h3.trans h15) h4 (GoM.Kept.trans' hkept h5)
      (GoM.any_absorb (GoM.any_absorb (GoM.any_absorb (GoM.any_absorb (GoM.any_absorb (GoM.any_absorb
        (GoM.any_absorb (GoM.any_absorb hm'))))))))))
  · intro s2 st' img' hrun hok' hgr
    obtain ⟨-, hxt, -⟩ := mkApp2_spec hc.ok.wf hef hea hrun
    have hc1 : GoM.StOK x t.regs.r14.toBitVec ⟨st', img', c.vi, c.gen, c.ws⟩ :=
      hc.maker hok' (cal.keep.app hrun hc.ok hok' hgr hc.vok) hc.vacc hgr hxt
    xrun hk
    xcut (.out ⟨st', img', c.vi, c.gen, c.ws⟩ s2.regs.rax.toBitVec.toNat)
    · exact ⟨⟨by rw [hsp], h13, h14, h15, rfl, hkept⟩, hg, rfl, hcont _ _ hrun, hc1⟩
    · rw [hsp, h14, h15] at hm
      simp only [GoM.frame5, GoM.cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
        at hm ⊢
      xsep hm

set_option maxHeartbeats 8000000 in
theorem r_binT {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.GoCode.code_inst_rev_go_e k) {V : Tables2}
    {dm dd : Nat} (cal : CalleesM V dm) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goEC V dm dd).args x t.noMem) (hacc : (goEC V dm dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (lam : Bool) (b : Nat) (c : GoM.St V) (ty' : Nat) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.binT lam b c ty') := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept⟩, hg, hbx, hbp⟩, hdi, ⟨ty, hv⟩, hcont, hty', hb', hc⟩ := hpre
  obtain ⟨hsa, hva, hwW, hrA⟩ := id hacc
  obtain ⟨hok, -, -, -, -, -, -, hdi32, hdec, -, -, -, -, -, -, -, hlim, hrsp, -⟩ := id hargs
  simp only [MachineData.noMem] at hdi32 hdec hrsp hsa hva
  have hdd48 : 48 + dm ≤ dd := by have := hrsp hg; lia
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨et, het⟩ := Option.isSome_iff_exists.mp hty'
  obtain ⟨eb, heb⟩ := Option.isSome_iff_exists.mp hb'
  have hb32 : b < 2 ^ 32 := handle_lt32 hc.ok.wf heb
  obtain ⟨v, hv', -, hfl, -⟩ := GoM.node_at hok hdec
  rw [hv] at hv'
  cases hv'
  obtain ⟨hkv, hkl⟩ := kid_unit hok hc (j := 2) hv (by rw [bin_three]; lia) (bin_units hfl).2 hb32
  have hbxB : s.regs.rbx.toBitVec = t.regs.rdi.toBitVec := by rw [hbx]
  rw [← hbxB] at hkv hkl
  have htag : (c.img.us.getD s.regs.rbx.toBitVec.toNat 0#32).setWidth 8 =
      BitVec.ofNat 8 (tagOf (.e (GoM.binNode lam ty b))) := by
    rw [hbxB, ← sw8]; exact GoM.stage_tag hok hc.grow hdec hv
  have hrb : s.regs.rbx.toBitVec.toNat < c.img.us.length := by lia
  have hsac : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec c.img := by
    rw [h14, h15]; exact hsa.of_grow hc.grow
  have hS := hsac.state
  have hB := hsac.arena
  have hstk0 : StackAt 0 (s.regs.rsp.toBitVec - 8) :=
    (GoM.stack_kid hstk (j := 48) (by lia) hdd (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))).mono (by lia) (by lia)
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [GoM.frame5, GoM.cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [← h14, ← h15, ← hsp]
  cases lam
  ·
    simp only [GoM.binNode, Bool.false_eq_true, ite_false] at htag
    xrun hk
    ·
      exfalso
      have h6 : (c.img.us.getD s.regs.rbx.toBitVec.toNat 0#32).setWidth 8 = 6#8 := by assumption
      rw [htag] at h6
      simp [tagOf] at h6
    refine GoM.hot_call (mk := Store.mkForallE2) (st := c.st) (img := c.img) (f := ty') (a := b)
      (F := t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (t.regs.rsp.toBitVec - 8#64) ↦₆₄ GoM.keyOf x t ∗
        (t.regs.rsp.toBitVec - 16#64) ↦₆₄ GoM.slotAddr x t ∗ (t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec ∗
        (t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.rbp.toBitVec ∗ s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec ∗
        V.cells s.regs.r14.toBitVec c.vi ∗ WalkCellsM s.regs.r14.toBitVec x.toGoArgs x.gen c.ws x.c48 ∗ R)
      cal.pi (by xtgt) (by lia) hdd ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
    · simp only [StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xent
    · exact hal0
    · exact ⟨hc.ok, hty', hb', hdi, hkv⟩
    · exact hsac
    · exact hstk0
    · intro ra' a2 s' h1 h2 h3 h4 h5 hm'
      subst h1
      exact Runs.done (Or.inl (GoM.go_exh (dm := dm) (h2.trans h14) (h3.trans h15) h4 (GoM.Kept.trans' hkept h5)
        (GoM.any_absorb (GoM.any_absorb (GoM.any_absorb (GoM.any_absorb (GoM.any_absorb (GoM.any_absorb
          (GoM.any_absorb (GoM.any_absorb hm'))))))))))
    · intro s2 st' img' hrun hok' hgr
      obtain ⟨-, hxt, -⟩ := mkForallE2_spec hc.ok.wf het heb hrun
      have hc1 : GoM.StOK x t.regs.r14.toBitVec ⟨st', img', c.vi, c.gen, c.ws⟩ :=
        hc.maker hok' (cal.keep.pi hrun hc.ok hok' hgr hc.vok) hc.vacc hgr hxt
      xrun hk
      xcut (.out ⟨st', img', c.vi, c.gen, c.ws⟩ s2.regs.rax.toBitVec.toNat)
      · exact ⟨⟨by rw [hsp], h13, h14, h15, rfl, hkept⟩, hg, rfl, hcont _ _ hrun, hc1⟩
      · rw [hsp, h14, h15] at hm
        simp only [GoM.frame5, GoM.cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
          at hm ⊢
        xsep hm
  ·
    simp only [GoM.binNode, ite_true] at htag
    xrun hk
    refine GoM.hot_call (mk := Store.mkLam2) (st := c.st) (img := c.img) (f := ty') (a := b)
      (F := t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (t.regs.rsp.toBitVec - 8#64) ↦₆₄ GoM.keyOf x t ∗
        (t.regs.rsp.toBitVec - 16#64) ↦₆₄ GoM.slotAddr x t ∗ (t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec ∗
        (t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.rbp.toBitVec ∗ s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec ∗
        V.cells s.regs.r14.toBitVec c.vi ∗ WalkCellsM s.regs.r14.toBitVec x.toGoArgs x.gen c.ws x.c48 ∗ R)
      cal.lam (by xtgt) (by lia) hdd ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
    · simp only [StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xent
    · exact hal0
    · exact ⟨hc.ok, hty', hb', hdi, hkv⟩
    · exact hsac
    · exact hstk0
    · intro ra' a2 s' h1 h2 h3 h4 h5 hm'
      subst h1
      exact Runs.done (Or.inl (GoM.go_exh (dm := dm) (h2.trans h14) (h3.trans h15) h4 (GoM.Kept.trans' hkept h5)
        (GoM.any_absorb (GoM.any_absorb (GoM.any_absorb (GoM.any_absorb (GoM.any_absorb (GoM.any_absorb
          (GoM.any_absorb (GoM.any_absorb hm'))))))))))
    · intro s2 st' img' hrun hok' hgr
      obtain ⟨-, hxt, -⟩ := mkLam2_spec hc.ok.wf het heb hrun
      have hc1 : GoM.StOK x t.regs.r14.toBitVec ⟨st', img', c.vi, c.gen, c.ws⟩ :=
        hc.maker hok' (cal.keep.lam hrun hc.ok hok' hgr hc.vok) hc.vacc hgr hxt
      xrun hk
      xcut (.out ⟨st', img', c.vi, c.gen, c.ws⟩ s2.regs.rax.toBitVec.toNat)
      · exact ⟨⟨by rw [hsp], h13, h14, h15, rfl, hkept⟩, hg, rfl, hcont _ _ hrun, hc1⟩
      · rw [hsp, h14, h15] at hm
        simp only [GoM.frame5, GoM.cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
          at hm ⊢
        xsep hm

end ConLecheX86.F2.Prove.Walk.GoE
