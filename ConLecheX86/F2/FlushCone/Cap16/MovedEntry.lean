import ConLecheX86.F2.FlushCone.Cap16.PromoteGoEntry2

open Kraken.X64

set_option linter.unusedVariables false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F5c (StackFit)

namespace ConLecheX86.F2.Prove.Cap16.GoEntry
open_if_ns ConLecheX86.Prove.Cap16.GoEntry ConLecheX86.Prove.Cap16 ConLecheX86.Prove

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.GoCuts ConLecheX86.F2.Prove.Cap16.GoTable

variable [XHost]

omit [XHost] in
theorem moved_byte (u : BitVec 32) : BitVec.setWidth 8 u = 30#8 ↔ Moved.IsMoved u := by
  unfold Moved.IsMoved Moved.movedTag
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simpa only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] using this
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    exact h

set_option maxHeartbeats 1000000 in
theorem r_entry (V : Tables2) (n nw : Nat) (L : LoopCuts V) {k : Nat} (hk : XInfixAt GoTable.code k)
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V n nw L x R ra t).Region ((goBelow V n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hrdi, hsaved, hdf, hkept, hal, hargs, hacc, hrR⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hsa, hva, harea, hsca⟩ := id hacc
  obtain ⟨⟨hio, hvok, hwf, hsb, hlit, hsok, hsag, hlimsb, hdi32, hsbdi, hditop, hnode, hfit, hpads, hma0⟩, hdin⟩ :=
    id hargs
  have hRS : RdOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact RdOK.of_wr hsa.1
  have hll : x.img.us.length = x.img.limit := len_limit hio
  have hLE : x.img.limit ≤ t.regs.rdi.toBitVec.toNat := Nat.le_trans hlimsb hsbdi
  have hRB : RdOK s.regs.r15.toBitVec (4 * (x.img.us ++ x.sus).length) := by rw [h15]; exact joinAcc hio hsa hsca
  have hcap : (x.img.us ++ x.sus).length = x.src.cap := Moved.joined_len hsok hma0
  have hspan : t.regs.rdi.toBitVec.toNat + 3 ≤ x.src.cap := by
    obtain ⟨v, hv⟩ : ∃ v, x.src.node? t.regs.rdi.toBitVec.toNat = some v := Option.isSome_iff_exists.mp hnode
    have h3 := Moved.three_le_units v
    unfold Store.node? at hv
    obtain ⟨ent, he, rfl⟩ := Option.map_eq_some_iff.mp hv
    have h1 := (hsok.1.span _ ent he).2
    have h2 := hsok.1.top_le
    simp only [Handle] at *
    lia
  have hrN : s.regs.rdi.toBitVec.toNat = t.regs.rdi.toBitVec.toNat := by rw [hrdi]
  have hix : s.regs.rdi.toBitVec.toNat + 1 < (x.img.us ++ x.sus).length := by rw [hcap, hrN]; lia
  have hix0 : s.regs.rdi.toBitVec.toNat < (x.img.us ++ x.sus).length := by lia
  have hu0 : (x.img.us ++ x.sus).getD s.regs.rdi.toBitVec.toNat 0 = Moved.suAt x.img.limit x.sus t.regs.rdi.toBitVec.toNat := by
    rw [hrN]; exact Moved.suAt_join hll hLE
  have hu1 : (x.img.us ++ x.sus).getD (s.regs.rdi.toBitVec.toNat + 1) 0 = Moved.suAt x.img.limit x.sus (t.regs.rdi.toBitVec.toNat + 1) := by
    rw [hrN]; exact Moved.suAt_join hll (Nat.le_succ_of_le hLE)
  simp only [EntMem, goBelow, goC]
  rw [cells_join x _ _ _ _ _ hll]
  simp only [StoreRest, ConLecheX86.Prove.F7.LimitCell, LitCell, O_SCR_BASE]
  rw [← h14, ← h15, ← hsp]
  xrun hk
  ·
    xend
    exact go_exh (n := n) h14 h15 hdf hkept (any_of (by xent) hm)
  ·
    rename_i hgf hqf
    have hg : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by simpa only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] using hgf
    have hnm : ¬ Moved.IsMoved (Moved.suAt x.img.limit x.sus t.regs.rdi.toBitVec.toNat) := by
      rw [← hu0]
      intro hq
      have hq' : BitVec.setWidth 8 ((x.img.us ++ x.sus).getD s.regs.rdi.toBitVec.toNat 0#32) = 30#8 := (moved_byte _).mpr hq
      rw [hq'] at hqf
      exact absurd hqf (by decide)
    xcut GoCut.miss
    · exact ⟨⟨hsp, hrdi, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, kept_trans hkept ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hrR⟩, by rw [← hsp]; exact hg, hnm⟩
    · simp only [EntMem, goBelow, goC]
      rw [cells_join x _ _ _ _ _ hll]
      simp only [StoreRest, ConLecheX86.Prove.F7.LimitCell, LitCell, O_SCR_BASE]
      xnormt
      rw [← h14, ← h15, ← hsp]
      exact Satisfies.mono (by xent) hm
    · show nw + 4 < nw + 5
      lia
  ·
    rename_i hq
    have hmv : Moved.IsMoved (Moved.suAt x.img.limit x.sus t.regs.rdi.toBitVec.toNat) := by
      rw [← hu0]; exact (moved_byte _).mp hq
    have hent := hma0.hit hll hsok hlimsb hsbdi hnode hmv
    have hpr : Promoted x.src x.st x.st x.sb t.regs.rdi.toBitVec.toNat
        (BitVec.setWidth 64 ((x.img.us ++ x.sus).getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat := by
      have e : (BitVec.setWidth 64 ((x.img.us ++ x.sus).getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat =
          (Moved.suAt x.img.limit x.sus (t.regs.rdi.toBitVec.toNat + 1)).toNat := by
        rw [← hu1, BitVec.toNat_setWidth]
        exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) (by decide))
      rw [e]
      exact hent.promoted hwf
    have hphi : Promoted x.src x.st x.st x.sb t.regs.rdi.toBitVec.toNat
          (BitVec.setWidth 64 ((x.img.us ++ x.sus).getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat ∧
        StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧ V.acc t.regs.r14.toBitVec x.vi ∧ Grow2 x.img x.img ∧ LitResOK x.st x.lr ∧
        ScratchOK x.src x.img.us x.old ∧ SrcAgree x.src x.st x.sb ∧ x.st.decl = x.st.decl ∧
        (∀ (h : Handle) (v : NodeN), x.st.node? h = some (.n v) → x.st.node? h = none →
          ConLecheX86.F2.Prove.Env.nw x.img.us h = 0) ∧
        ConLecheX86.F2.Flush.Promote.CacheZero2 x.st x.img.us x.st.top ∧
        ConLecheX86.Model.Store.PadsOK2 x.st x.img.us ∧ Moved.Marks x.src x.st x.img.limit x.sb x.old x.sus ∧
        Moved.KeepFrom x.img.limit (t.regs.rdi.toBitVec.toNat + 2) x.sus x.sus :=
      ⟨hpr, hio, hvok, hva, Grow2.refl _, hlit, hsok, hsag, rfl,
        fun _ _ h1 h2 => (by rw [h1] at h2; cases h2), fun _ h1 h2 => absurd h2 (by lia), hpads, hma0, Moved.KeepFrom.refl _ _ _⟩
    xend
    refine Or.inl ⟨rfl, ⟨?_, hdf, ⟨hbx, hbp, h12, h13, h14, h15⟩, ?_⟩, kept_trans hkept ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
    · xnormt
      rw [hsp]
    · refine sysv_ret_mem (d := 0) (by lia) ?_
      have hm' : m ⊨ EntMem n x R ra t s := by
        simp only [EntMem, goBelow, goC]
        rw [cells_join x _ _ _ _ _ hll]
        simp only [StoreRest, ConLecheX86.Prove.F7.LimitCell, LitCell, O_SCR_BASE]
        xnormt
        rw [← h14, ← h15, ← hsp]
        exact Satisfies.mono (by xent) hm
      rw [EntMem, hsp] at hm'
      refine SepProp.Satisfies.mono ?_ hm'
      refine sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right (sepConj_mono_left ?_))
      refine SepProp.entails_trans (SepProp.pure_intro hphi) ?_
      intro h hp
      exact ⟨x.st, x.img, x.vi, x.sus, hp⟩
    · show (BitVec.setWidth 64 ((x.img.us ++ x.sus).getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat < 2 ^ 32
      rw [BitVec.toNat_setWidth]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (BitVec.isLt _)

end ConLecheX86.F2.Prove.Cap16.GoEntry
