import ConLecheX86.Hand.Prove.F7.DomMatch.Go0

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Exit

namespace ConLecheX86.Hand.Prove.F7.DomMatch.Go

open ConLecheX86.Hand.Prove.F7.DomMatch.Code0
open ConLecheX86.F2.Prove.F5.HLB (view_of_decodeE kids_of_decodeE)

variable [XHost]

set_option maxHeartbeats 4000000 in
/-- **The region of `dom_match_go0`'s entry.** -/
theorem r0_go {k : Nat} (hk : XInfixAt code0 k) (hc : goC.Meets 0 (Kraken.Labels.label! "dom_match_go"))
    (n : Nat) (x : GoA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts0 n x R ra t).Region ((goBelow n).Outcome 0 x R ra t) .go := by
  xenter hk
  obtain ⟨hAt, hd0⟩ := hpre
  have hAt' := hAt
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hok, hlim, ⟨hbx, hbp, htop, hde, hdt, hd, hcs⟩, hn, hrB, hrS, hrA, hsa,
    hstk, hmod, hp10, hp11⟩ := hAt'
  simp only [AtMem, goBelow, goC, GoCells, MachineData.noMem]
  obtain ⟨h_bx, h_bp, h12, h13, h14, h15⟩ := hsaved
  rw [← h14, ← h15]
  have hr8 : RdOK s.regs.rsp.toBitVec 8 := by
    have := hstk.1; simpa using this
  obtain ⟨v, hv⟩ := view_of_decodeE hde
  obtain ⟨vt, hvt⟩ := view_of_decodeE hdt
  have hc0 := cut0_beq hok hv
  obtain ⟨htag, hfl, h1, h2, h32⟩ := live_facts2 hok hv
  obtain ⟨htagt, hflt, h1t, h2t, h32t⟩ := live_facts2 hok hvt
  have hj : s.regs.rdi.toBitVec.toNat < x.img.us.length := by have := Node.units_pos (Node.e v); omega
  have hjt : s.regs.rsi.toBitVec.toNat < x.img.us.length := by have := Node.units_pos (Node.e vt); omega
  have hsv : Kraken.X64.SysV.SavedRegs t s := ⟨h_bx, h_bp, h12, h13, h14, h15⟩
  have hret : ∀ {st : MachineData}, st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 → st.df = false →
      Kraken.X64.SysV.SavedRegs t st → st.regs.r10 = t.regs.r10 → st.regs.r11 = t.regs.r11 →
      st.regs.rax.toBitVec.toNat = (goModel x s).toNat →
      st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (GoCells x t ∗ R) →
      (goBelow n).Outcome 0 x R ra t ⟨st, ra⟩ := fun a b c p q d e =>
    go_ret a b c Kept.intro p q (by rw [hmod]; exact d) e
  have hmem_at : ∀ {m : DataMem}, m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
        ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.cs.length)) x.cs ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R →
      m ⊨ AtMem n x R ra t s := by
    intro m hm
    simp only [AtMem, goBelow, goC, GoCells, MachineData.noMem]
    rw [memRegion_zero, ← h14, ← h15]
    xsep hm
  have hmem_ret : ∀ {m : DataMem}, m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
        ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.cs.length)) x.cs ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R →
      m ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (GoCells x t ∗ R) := by
    intro m hm
    simp only [GoCells]
    rw [hsp, h14, h15] at hm
    xsep hm
  xstep 2
  xstep 1
  · xend
    exact out_exh (n := n) h14 h15 hdf hkept (any_of (by xent) hm)
  · have hg : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      have h := ‹s.regs.rsp.toBitVec.ult x.lim = false›
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
      exact h
    xrun hk stops ["dom_match_go"]
    all_goals first
      | (
         have hz : BitVec.setWidth 16 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 >>> 16) = 0#16 := by
           first | assumption | (apply beq_iff_eq.mp; assumption)
         have hcut : lbrCut x.st s.regs.rdi.toBitVec.toNat 0 = true := by
           rw [← hc0]; simp only [beq_iff_eq]; exact hz
         xend
         refine hret (by rw [hsp]) hdf hsv hp10 hp11 ?_ (hmem_ret hm)
         rw [sete_eq h32 h32t]
         simp only [goModel]; rw [hd0, dm_cut hcut])
      | (
         have h5tn : (BitVec.setWidth 8 (x.img.us.getD s.regs.rsi.toBitVec.toNat 0#32) == 5#8) = false := by
           assumption
         have hnc : lbrCut x.st s.regs.rdi.toBitVec.toNat 0 = false := by
           rw [← hc0]; assumption
         have h5e : BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = 5#8 := by
           first | assumption | (apply beq_iff_eq.mp; assumption)
         have h5 := tag8_is (c := 5) h5e
         have h5t := tag8_ne (c := 5) h5tn
         rw [htag] at h5
         rw [htagt] at h5t
         have hne : tagOf (.e v) ≠ tagOf (.e vt) := by rw [h5]; exact fun e => h5t e.symm
         xend
         refine hret (by rw [hsp]) hdf hsv hp10 hp11 ?_ (hmem_ret hm)
         simp only [goModel]; rw [hd0, dm_ntag hnc hv hvt hne (by rw [h5]; decide)]; rfl)
      | (
         have h5te : BitVec.setWidth 8 (x.img.us.getD s.regs.rsi.toBitVec.toNat 0#32) = 5#8 := by
           first | assumption | (apply beq_iff_eq.mp; assumption)
         have h5e : BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = 5#8 := by
           first | assumption | (apply beq_iff_eq.mp; assumption)
         have hnc : lbrCut x.st s.regs.rdi.toBitVec.toNat 0 = false := by
           rw [← hc0]; assumption
         have h5 := tag8_is (c := 5) h5e
         have h5t := tag8_is (c := 5) h5te
         rw [htag] at h5
         rw [htagt] at h5t
         obtain ⟨f, a, rfl⟩ : ∃ f a, v = .app f a := by cases v <;> simp_all [tagOf]
         obtain ⟨g, b, rfl⟩ : ∃ g b, vt = .app g b := by cases vt <;> simp_all [tagOf]
         xcut .app
         · exact ⟨hAt, hd0, ⟨hg, by rw [hd0]; exact hnc⟩, f, a, g, b, hv, hvt⟩
         · exact hmem_at hm
         · omega)
      | (
         have h5n : (BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) == 5#8) = false := by
           assumption
         refine tail_go hc ?_ hsp hal hdf hsv hp10 hp11 ⟨hok, hlim, hbx, hbp, htop, hde, hdt, hd, hcs⟩
           ⟨hrB, hrS, hrA, hsa⟩ hstk hmod
         intro m hm
         simp only [GoCells]
         rw [← hsp] at hm
         first | exact hm | xsep hm)

end ConLecheX86.Hand.Prove.F7.DomMatch.Go
