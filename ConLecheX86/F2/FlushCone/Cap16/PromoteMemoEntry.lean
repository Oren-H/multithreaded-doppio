import ConLecheX86.F2.FlushCone.Cap16.PromoteMemoSlot
import ConLecheX86.F2.FlushCone.Cap16.PromoteGoEntry2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Exit ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F5c (StackFit)

namespace ConLecheX86.F2.Prove.Cap16.GoEntry
open_if_ns ConLecheX86.Prove.Cap16.GoEntry ConLecheX86.Prove.Cap16 ConLecheX86.Prove

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.GoCuts ConLecheX86.F2.Prove.Cap16.GoTable

variable [XHost]

/-- A handle read from a slot is the slot's 32 bits. -/
theorem toNat_res (r : BitVec 32) : (BitVec.setWidth 64 r).toNat = r.toNat := by
  have := r.isLt
  rw [BitVec.toNat_setWidth]
  omega

/-- The memory at the entry, written out: the cells of `GoArgs.cells` one by one. -/
theorem entMem_eq {V : Tables2} (n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64) (t s : MachineData) :
    EntMem n x R ra t s = ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
        ((t.regs.r14.toBitVec + BitVec.ofNat 64 O_SCR_BASE) ↦₆₄ BitVec.ofNat 64 x.sb) ∗
        LitCell t.regs.r14.toBitVec x.lr ∗ ((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗
        ConLecheX86.F2.Flush.Promote.ScratchCells2 t.regs.r15.toBitVec x.img.limit x.sus) ∗ R)) := rfl

set_option maxHeartbeats 1000000 in
/-- **The entry region over the view with the memo.** -/
theorem r_entry_mem (W : Tables2) (src : Store) (g : BitVec 32) (wb : BitVec 64) (n nw : Nat)
    (L : LoopCuts (memT W src g wb)) {k : Nat} (hk : XInfixAt GoTable.code k)
    (x : GoArgs (memT W src g wb)) (hsrc : x.src = src) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts (memT W src g wb) n nw L x R ra t).Region ((goBelow (memT W src g wb) n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hrdi, hsaved, hdf, hkept, hal, hargs, hacc, hrR⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hsa, hva, harea, hsca⟩ := id hacc
  obtain ⟨⟨hio, hvok, hwf, hsb, hlit, hsok, hsag, hlimsb, hdi32, hsbdi, hditop, hnode, hfit, hpads⟩, hdin⟩ :=
    id hargs
  have hlen : x.vi.2.length = aWords := hvok.2.1
  have hwA : WrOK wb (8 * aWords) := hva.2
  have hRS : RdOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact RdOK.of_wr hsa.1
  obtain ⟨A, hAe⟩ : ∃ A, wb + ((11400714819323198485#64 * s.regs.rdi.toBitVec) >>> 44 &&&
    18446744073709551600#64) + 14680064#64 = A := ⟨_, rfl⟩
  have hX : wb + ((11400714819323198485#64 * s.regs.rdi.toBitVec) >>> 44 &&& 18446744073709551600#64) =
      A - 14680064#64 := by rw [← hAe, BitVec.add_sub_cancel]
  have hA : A = wb + BitVec.ofNat 64 (16 * promoSlot s.regs.rdi.toBitVec) := by rw [← hAe]; exact promoSlot_addr ..
  have hAr : RdOK A 16 := RdOK.of_wr (promoSlot_acc hwA hA)
  have hcells := memT_slot W src g wb s.regs.r14.toBitVec x.vi.1 (ws := x.vi.2) hlen hA
  change (memT W src g wb).cells s.regs.r14.toBitVec x.vi = _ at hcells
  have hhit : wKey x.vi.2 (promoSlot s.regs.rdi.toBitVec) = s.regs.rdi.toBitVec →
      wGen x.vi.2 (promoSlot s.regs.rdi.toBitVec) = g →
      PromoEnt src x.st s.regs.rdi.toBitVec (wRes x.vi.2 (promoSlot s.regs.rdi.toBitVec)) :=
    fun h1 h2 => memT_hit (V := W) (wb := wb) (vi := x.vi.1) hvok h1 h2
  clear hAe
  generalize promoSlot s.regs.rdi.toBitVec = j at hA hcells hhit
  rw [entMem_eq, ← h14, ← h15, ← hsp, hcells]
  xrun hk
  ·
    xend
    exact go_exh (n := n) h14 h15 hdf hkept (any_of (by xent) hm)
  · have hg := ‹s.regs.rsp.toBitVec.ult x.lim = false›
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hg
    have hgT : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by rw [← hsp]; exact hg
    rw [hX]
    xrun hk
    ·
      xcut GoCut.miss
      · exact ⟨⟨hsp, hrdi, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, kept_trans hkept ⟨rfl, rfl, rfl, rfl⟩, hal, hargs,
          hacc, hrR⟩, hgT⟩
      · rw [entMem_eq]
        xnormt
        rw [← h14, ← h15, ← hsp, hcells]
        exact Satisfies.mono (by xent) hm
      · show nw + 4 < nw + 5
        omega
    ·
      xcut GoCut.miss
      · exact ⟨⟨hsp, hrdi, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, kept_trans hkept ⟨rfl, rfl, rfl, rfl⟩, hal, hargs,
          hacc, hrR⟩, hgT⟩
      · rw [entMem_eq]
        xnormt
        rw [← h14, ← h15, ← hsp, hcells]
        exact Satisfies.mono (by xent) hm
      · show nw + 4 < nw + 5
        omega
    ·
      rename_i hkey hgen
      have hpr : Promoted x.src x.st x.st x.sb t.regs.rdi.toBitVec.toNat
          (BitVec.setWidth 64 (wRes x.vi.2 j)).toNat := by
        have h := (hhit hkey hgen).promoted (sb := x.sb) hwf
        rw [hsrc, ← hrdi, toNat_res]
        exact h
      have hphi : Promoted x.src x.st x.st x.sb t.regs.rdi.toBitVec.toNat
            (BitVec.setWidth 64 (wRes x.vi.2 j)).toNat ∧
          StoreImgOK2 x.st x.img ∧ (memT W src g wb).ok x.st x.img x.vi ∧
          (memT W src g wb).acc t.regs.r14.toBitVec x.vi ∧ Grow2 x.img x.img ∧ LitResOK x.st x.lr ∧
          ScratchOK x.src x.img.us x.sus ∧ SrcAgree x.src x.st x.sb ∧ x.st.decl = x.st.decl ∧
          (∀ (h : Handle) (v : NodeN), x.st.node? h = some (.n v) → x.st.node? h = none →
            ConLecheX86.F2.Prove.Env.nw x.img.us h = 0) ∧
          ConLecheX86.F2.Flush.Promote.CacheZero2 x.st x.img.us x.st.top ∧
          ConLecheX86.Model.Store.PadsOK2 x.st x.img.us :=
        ⟨hpr, hio, hvok, hva, Grow2.refl _, hlit, hsok, hsag, rfl,
          fun _ _ h1 h2 => (by rw [h1] at h2; cases h2), fun _ h1 h2 => absurd h2 (by omega), hpads⟩
      xend
      refine Or.inl ⟨rfl, ⟨?_, hdf, ⟨hbx, hbp, h12, h13, h14, h15⟩, ?_⟩, kept_trans hkept ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
      · xnormt
        rw [hsp]
      · refine sysv_ret_mem (d := 0) (by omega) ?_
        have hm' : m ⊨ EntMem n x R ra t s := by
          rw [entMem_eq]
          xnormt
          rw [← h14, ← h15, ← hsp, hcells]
          exact Satisfies.mono (by xent) hm
        rw [EntMem, hsp] at hm'
        refine SepProp.Satisfies.mono ?_ hm'
        refine sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right (sepConj_mono_left ?_))
        refine SepProp.entails_trans (SepProp.pure_intro hphi) ?_
        intro h hp
        exact ⟨x.st, x.img, x.vi, hp⟩
      · show (BitVec.setWidth 64 (wRes x.vi.2 j)).toNat < 2 ^ 32
        rw [toNat_res]
        exact (wRes x.vi.2 j).isLt

/-- **The entry region of `cap_promote_go`**, over every view that keeps the memo of the store the call reads: the tie
`SrcIs V x.src` in the arguments names the view. -/
theorem r_entry (V : Tables2) (n nw : Nat) (L : LoopCuts V) {k : Nat} (hk : XInfixAt GoTable.code k)
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V n nw L x R ra t).Region ((goBelow V n).Outcome 0 x R ra t) .entry := by
  intro s hpre
  have hargs : (goBelow V n).args x t := hpre.2.2.2.2.2.2.1
  obtain ⟨W, src, g, wb, hV, hsrc⟩ := hargs.1.2.2.2.1.2
  subst hV
  exact r_entry_mem W src g wb n nw L hk x hsrc R ra t s hpre

end ConLecheX86.F2.Prove.Cap16.GoEntry
