import ConLecheX86.F2.Prove.Walk.WnGBinB
import ConLecheX86.F2.Prove.Walk.WasBBase
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoN.Was.B
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NInvQ Bnd FitsQ OldOK NumCells numW keyN slotN nPut nKey nRes wnWords wnSlots oWn)
open ConLecheX86.F2.Prove.Walk.GoM (BvKid any_absorb binNode bvar_noLP cut_of_jbe cut_of_ne enter_bvar_arg eq_of_range frame2 frame5 hot_call kid_binL kid_binR nocut_of_eq nocut_of_jbe node_at node_span range_of_eq stack_kid stage_tag tag_of_eq units_pos' view_tag1)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM

variable [XHost]

set_option maxHeartbeats 8000000 in
theorem r_binB {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.WnBWasCode.code_inst_rev_was_b k) {V : Tables2}
    {dm dd : Nat} (cal : CalleesM V dm) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64)
    (hcr : ClassRoom dm dd t.regs.rsp.toBitVec.toNat x.img.us t.regs.rdi.toBitVec.toNat) (hfr : 48 + dm ≤ dd ∧ 48 + dm ≤ t.regs.rsp.toBitVec.toNat) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (lam : Bool) (c : St V) (ty' b' : Nat) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.binB lam c ty' b') := by
  xenter hk
  obtain ⟨⟨hsp, h13, h14, h15, hdf, hkept⟩, hg, hbx, h12, hdi, ⟨ty, b, hv⟩, hcont, hty', hb', hc⟩ := hpre
  obtain ⟨hsa, hva, hwW, hrA, -⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hbpL, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, -⟩ :=
    id hargs
  simp only [MachineData.noMem] at hdi32 hdec hbpL hcut hrsp hsa hva
  have hdd48 : 48 + dm ≤ dd := by have := hfr.1; lia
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
  simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_open]
  rw [← h14, ← h15, ← hsp]
  cases lam
  ·
    simp only [binNode, Bool.false_eq_true, ite_false] at htag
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
        V.cells s.regs.r14.toBitVec c.vi ∗ WalkCellsM s.regs.r14.toBitVec x x.gen c.ws ∗ R)
      cal.pi (by xtgt) (by lia) hdd ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
    · simp only [StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_open]
      xent
    · exact hal0
    · exact ⟨hc.ok, hty', hb', hr12, hrdi⟩
    · exact hsac
    · exact hstk0
    · intro ra' a2 s' h1 h2 h3 h4 h5 hm'
      subst h1
      exact Runs.done (Or.inl (go_exh (h2.trans h14) (h3.trans h15) h4 (ConLecheX86.F2.Prove.Walk.GoM.Kept.trans' hkept h5)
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
        simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_open]
          at hm ⊢
        xsep hm
  ·
    simp only [binNode, ite_true] at htag
    xrun hk
    refine hot_call (mk := Store.mkLam2) (st := c.st) (img := c.img) (f := ty') (a := b')
      (F := t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t ∗
        (t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t ∗ (t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec ∗
        (t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.rbp.toBitVec ∗ s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec ∗
        V.cells s.regs.r14.toBitVec c.vi ∗ WalkCellsM s.regs.r14.toBitVec x x.gen c.ws ∗ R)
      cal.lam (by xtgt) (by lia) hdd ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
    · simp only [StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_open]
      xent
    · exact hal0
    · exact ⟨hc.ok, hty', hb', hr12, hrdi⟩
    · exact hsac
    · exact hstk0
    · intro ra' a2 s' h1 h2 h3 h4 h5 hm'
      subst h1
      exact Runs.done (Or.inl (go_exh (h2.trans h14) (h3.trans h15) h4 (ConLecheX86.F2.Prove.Walk.GoM.Kept.trans' hkept h5)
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
        simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_open]
          at hm ⊢
        xsep hm

end ConLecheX86.F2.Prove.Walk.GoN.Was.B
