import ConLecheX86.F2.Prove.Walk.LrBMkBin
import ConLecheX86.F2.Prove.Walk.LrWasMkBin
import ConLecheX86.F2.Prove.Walk.LrWasBKid

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store

open_if_ns ConLecheX86.F2.Prove.Store

open ConLecheX86.Prove.Walk

open_if_ns ConLecheX86.F2.Prove.Walk

open ConLecheX86.F2.Prove.Walk.GoM (node_at three_le_unitsM frame5 binNode mkB hot_call stack_kid any_absorb)

open ConLecheX86.F2.Prove.Walk.Wn (keyN slotN)

namespace ConLecheX86.F2.Prove.Walk.Lr.Was.B

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

open_if_ns ConLecheX86.F2.Prove.Walk

variable {V : Tables2} {Λ : LvSide}

variable [XHost]

set_option maxHeartbeats 16000000 in
/-- **Behind a binder's body**: the binder is made from the two answers. -/
theorem r_kwb {k : Nat} (hk : XInfixAt LrBWasCode.code_inst_lr_was_b k) {dm dd : Nat} (cal : CalleesL V Λ dm) (x : LrArgs V Λ)
    (R : SepProp) (ra : Int64) (t : MachineData) (G : Given V Λ dm dd x t) (κ : Kd) (st : Store) (c : LSt V Λ) (b' : Nat) :
    (cuts V Λ dd x R ra t).Region (PostL V Λ dm dd x R ra t) (.kw .b κ st c b') := by
  xenter hk
  obtain ⟨hin, hax, hdone, hA⟩ := hpre
  obtain ⟨hP, hdi32, hdecT, -, hsi1, hcut, -, hlim, hrsp⟩ := id G.args
  obtain ⟨hsa, hva, hwW, hrA, hwT, hla⟩ := id G.acc
  have hdd := G.dd64
  have hal := G.al
  have hstk := G.stk
  simp only at hdi32 hdecT hsi1 hcut hrsp hsa hva hla
  obtain ⟨hsp0, hbx0, hbp, h12, h13, h14, h15, hdf, hg⟩ := id hin
  have hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 := hsp0
  have hc := hA.ok
  obtain ⟨hrb, hκd, hd1⟩ : κ.rb = t.regs.rdi.toBitVec ∧ κ.d = dOf t + 1 ∧ dOf t + 1 < satLbr := by
    obtain ⟨_, _, _, _, h1, h2, h3, _⟩ := hdone; exact ⟨h1, h2, h3⟩
  obtain ⟨lam, ty, hv, hty', hcont⟩ := bin_done hdecT hdone hA
  have hb' : (c.st.decodeE b').isSome := hA.dec
  obtain ⟨ty', hty'e⟩ : ∃ ty', ty' = (κ.w0.setWidth 32).toNat := ⟨_, rfl⟩
  rw [← hty'e] at hty' hcont
  have hdd48 : 48 + (dm - 672) ≤ dd := G.dd48
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by have := G.r48; lia
  obtain ⟨et, het⟩ := Option.isSome_iff_exists.mp hty'
  obtain ⟨eb, heb⟩ := Option.isSome_iff_exists.mp hb'
  have ht32 : ty' < 2 ^ 32 := handle_lt32 hc.ok.wf het
  have hb32 : b' < 2 ^ 32 := handle_lt32 hc.ok.wf heb
  have hvc : c.st.viewE? (hOf t) = some (binNode lam ty κ.c) := hc.ext.viewE? hv
  have hdecC := decodeE_ext hc.ext hdecT
  obtain ⟨v0, hv1, htg, hfl, hspan⟩ := node_at hc.ok hdecC
  rw [hvc] at hv1; cases hv1
  have hbxN : s.regs.rbx.toBitVec.toNat = hOf t := by rw [hbx0, hrb]
  have hwu : s.regs.rbx.toBitVec.toNat < c.img.us.length := by
    rw [hbxN]; show t.regs.rdi.toBitVec.toNat < _
    have := three_le_unitsM (binNode lam ty κ.c); lia
  have htag : (c.img.us.getD s.regs.rbx.toBitVec.toNat 0#32).setWidth 8 = BitVec.ofNat 8 (tagOf (.e (binNode lam ty κ.c))) := by
    rw [hbxN, ← htg]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, hOf]
    lia
  have hsa2 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec c.img := by rw [h14, h15]; exact hsa.of_grow hc.grow
  have hS := hsa2.state
  have hB := hsa2.arena
  have hwP : WrOK s.regs.rsp.toBitVec 8 := by
    have := StackOK.wr hstk hdd (j := 40) (n := 8) (by lia) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 40 = s.regs.rsp.toBitVec from hsp.symm] at this
  have hstk0 : StackAt 0 (s.regs.rsp.toBitVec - 8) :=
    (stack_kid hstk (j := 48) (by lia) hdd (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))).mono (by lia) (by lia)
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hd16 : dOf t + 1 < 2 ^ 16 := by have : satLbr = 65535 := rfl; lia
  have hbp1 : (s.regs.rbp.toBitVec - 1#64).toNat = dOf t := by
    rw [hκd] at hbp; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [frameL, Site.depth, show ¬ (40 = 24) by decide, ite_false, frame5, lrCells, StoreCells2, HotCellsApp2, HotCells, GoN.Was.WalkCellsM, GoN.Was.WalkCells, GoN.StateCells, GoN.OldPart, Wn.NumCells]
  rw [← h14, ← h15, ← hsp]
  xstep 5
  have hrdi : (BitVec.setWidth 64 (BitVec.setWidth 32 κ.w0)).toNat = ty' := by
    rw [hty'e]; simp only [BitVec.toNat_setWidth]; lia
  have hrsi : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat = b' := by
    simp only [BitVec.toNat_setWidth]; lia
  have h13' : s.regs.r13.toBitVec - ConLecheX86.Hand.Kept.wnStep = keyN 0 (dOf t) x.gen.toNat := by rw [h13, hκd]; exact Wn.keyN_back hd1 hc.memo.2.2.1 (hc.memo.2.1 ▸ hc.memo.1.num)
  generalize s.regs.rbp.toBitVec - 1#64 = B at hbp1 ⊢
  cases lam
  ·
    simp only [binNode, Bool.false_eq_true, ite_false] at htag
    xrun hk
    · exfalso
      have h6 : (c.img.us.getD s.regs.rbx.toBitVec.toNat 0#32).setWidth 8 = 6#8 := by assumption
      rw [htag] at h6
      simp [tagOf] at h6
    refine hot_call (mk := Store.mkForallE2) (st := c.st) (img := c.img) (f := ty') (a := b')
      (F := t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyL x t ∗
        (t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotL x t ∗ (t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec ∗
        (t.regs.rsp.toBitVec - 32#64) ↦₆₄ κ.w1 ∗ s.regs.rsp.toBitVec ↦₆₄ κ.w0 ∗
        V.cells s.regs.r14.toBitVec c.vi ∗ GoN.Was.WalkCellsM s.regs.r14.toBitVec x.toGoMArgs x.gen c.ws ∗
        Λ.cells s.regs.r15.toBitVec s.regs.r14.toBitVec c.li ∗ R)
      cal.pi (by xtgt) (by lia) hdd ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
    · simp only [StoreCells2, HotCellsApp2, HotCells, GoN.Was.WalkCellsM, GoN.Was.WalkCells, GoN.StateCells, GoN.OldPart, Wn.NumCells]
      xent
    · exact hal0
    · exact ⟨hc.ok, hty', hb', hrdi, hrsi⟩
    · exact hsa2
    · exact hstk0
    · intro ra' a2 s' h1 h2 h3 h4 h5 hm'
      subst h1
      exact Runs.done (Or.inl (lr_exh ConLecheX86.Prove.Exit.GiveUp.exhausted (h2.trans h14) (h3.trans h15) h4
        (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb
          hm')))))))))))
    · intro s2 st' img' hrun hok' hgr
      obtain ⟨-, hxt, hdr⟩ := mkForallE2_spec hc.ok.wf het heb hrun
      have hc1 : LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec ⟨st', img', c.vi, c.ws, c.li⟩ :=
        hc.step hok' (cal.keep.pi hrun hc.ok hok' hgr hc.vok) hc.vacc hgr hxt
      have hdn := hcont hrun hok'.wf2 hxt
      xrun hk
      xcut (.out ⟨st', img', c.vi, c.ws, c.li⟩ s2.regs.rax.toBitVec.toNat)
      · exact ⟨⟨by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), rfl, hbp1, h12, h13', h14, h15, rfl, hg⟩, rfl, hdn.1, hdn.2, by rw [hdr]; rfl, hc1⟩
      · rw [hsp, h14, h15] at hm
        simp only [frameL, ite_true]
        refine Satisfies.mono (sepConj_mono_left (frame_back _ _ _ _ _ κ.w1 κ.w0 (by lia) hdd)) ?_
        simp only [frame5, lrCells, StoreCells2, HotCellsApp2, HotCells, GoN.Was.WalkCellsM, GoN.Was.WalkCells, GoN.StateCells, GoN.OldPart, Wn.NumCells] at hm ⊢
        xsep hm
  ·
    simp only [binNode, ite_true] at htag
    xrun hk
    refine hot_call (mk := Store.mkLam2) (st := c.st) (img := c.img) (f := ty') (a := b')
      (F := t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyL x t ∗
        (t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotL x t ∗ (t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec ∗
        (t.regs.rsp.toBitVec - 32#64) ↦₆₄ κ.w1 ∗ s.regs.rsp.toBitVec ↦₆₄ κ.w0 ∗
        V.cells s.regs.r14.toBitVec c.vi ∗ GoN.Was.WalkCellsM s.regs.r14.toBitVec x.toGoMArgs x.gen c.ws ∗
        Λ.cells s.regs.r15.toBitVec s.regs.r14.toBitVec c.li ∗ R)
      cal.lam (by xtgt) (by lia) hdd ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
    · simp only [StoreCells2, HotCellsApp2, HotCells, GoN.Was.WalkCellsM, GoN.Was.WalkCells, GoN.StateCells, GoN.OldPart, Wn.NumCells]
      xent
    · exact hal0
    · exact ⟨hc.ok, hty', hb', hrdi, hrsi⟩
    · exact hsa2
    · exact hstk0
    · intro ra' a2 s' h1 h2 h3 h4 h5 hm'
      subst h1
      exact Runs.done (Or.inl (lr_exh ConLecheX86.Prove.Exit.GiveUp.exhausted (h2.trans h14) (h3.trans h15) h4
        (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb
          hm')))))))))))
    · intro s2 st' img' hrun hok' hgr
      obtain ⟨-, hxt, hdr⟩ := mkLam2_spec hc.ok.wf het heb hrun
      have hc1 : LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec ⟨st', img', c.vi, c.ws, c.li⟩ :=
        hc.step hok' (cal.keep.lam hrun hc.ok hok' hgr hc.vok) hc.vacc hgr hxt
      have hdn := hcont hrun hok'.wf2 hxt
      xrun hk
      xcut (.out ⟨st', img', c.vi, c.ws, c.li⟩ s2.regs.rax.toBitVec.toNat)
      · exact ⟨⟨by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), rfl, hbp1, h12, h13', h14, h15, rfl, hg⟩, rfl, hdn.1, hdn.2, by rw [hdr]; rfl, hc1⟩
      · rw [hsp, h14, h15] at hm
        simp only [frameL, ite_true]
        refine Satisfies.mono (sepConj_mono_left (frame_back _ _ _ _ _ κ.w1 κ.w0 (by lia) hdd)) ?_
        simp only [frame5, lrCells, StoreCells2, HotCellsApp2, HotCells, GoN.Was.WalkCellsM, GoN.Was.WalkCells, GoN.StateCells, GoN.OldPart, Wn.NumCells] at hm ⊢
        xsep hm

end ConLecheX86.F2.Prove.Walk.Lr.Was.B
