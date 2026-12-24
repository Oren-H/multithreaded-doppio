import ConLecheX86.Hand.Prove.F7.DomMatch.Go0

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Exit

namespace ConLecheX86.Hand.Prove.F7.DomMatch.Go

open ConLecheX86.Hand.Prove.F7.DomMatch.Code0
open ConLecheX86.F2.Prove.F5.HLB (view_of_decodeE kids_of_decodeE)

variable [XHost]

set_option maxHeartbeats 4000000 in
/-- **The region of `dom_match_go0__app_f`.** -/
theorem r0_app_f {k : Nat} (hk : XInfixAt code0 k) (hc : goC.Meets 0 (Kraken.Labels.label! "dom_match_go"))
    (n : Nat) (x : GoA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts0 n x R ra t).Region ((goBelow n).Outcome 0 x R ra t) .app_f := by
  xenter hk
  obtain ⟨hAt, hd0, hft, hc0, f, a, g, b, hv0, hvt0, hgm⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hok, hlim, ⟨hbx, hbp, htop, hde0, hdt0, hd, hcs⟩, hn, hrB, hrS, hrA, hsa,
    hstk, hmod, hp10, hp11⟩ := hAt
  obtain ⟨-, hfl0, -, hu0, -⟩ := live_facts2 hok hv0
  obtain ⟨-, hflt0, -, hut0, -⟩ := live_facts2 hok hvt0
  simp only [Node.units, Node.small, Node.words, ite_true, Bool.false_eq_true, ite_false] at hu0 hut0
  obtain ⟨hf, -, hdf', -⟩ := kids_of_decodeE hde0 hv0
  obtain ⟨-, -, hdg, -⟩ := kids_of_decodeE hdt0 hvt0
  have hf : @LT.lt Nat instLTNat f s.regs.rdi.toBitVec.toNat := hf
  obtain ⟨hw1, -⟩ : x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0 = BitVec.ofNat 32 f ∧
      x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0 = BitVec.ofNat 32 a := hfl0
  obtain ⟨hw1t, -⟩ : x.img.us.getD (s.regs.rsi.toBitVec.toNat + 1) 0 = BitVec.ofNat 32 g ∧
      x.img.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0 = BitVec.ofNat 32 b := hflt0
  have h32a := lt32' hok hde0
  have h32b := lt32' hok hdt0
  have hf32 := (kid_facts2 hok hdf').2.2
  have hg32 := (kid_facts2 hok hdg).2.2
  have hfv := unit_val hw1 hf32
  have hgv := unit_val hw1t hg32
  simp only [AtMem, goBelow, goC, GoCells, MachineData.noMem]
  have hsv := hsaved
  obtain ⟨h_bx, h_bp, h12, h13, h14, h15⟩ := hsaved
  rw [← h14, ← h15]
  have hAt0 : At n x t s := ⟨hsp, hsv, hdf, hkept, hal, hok, hlim, ⟨hbx, hbp, htop, hde0, hdt0, hd, hcs⟩, hn, hrB,
    hrS, hrA, hsa, hstk, hmod, hp10, hp11⟩
  have hr8 : RdOK s.regs.rsp.toBitVec 8 := by have := hstk.1; simpa using this
  have hde : (x.st.decodeE (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat).isSome := by
    rw [hfv]; exact hdf'
  have hdt : (x.st.decodeE (BitVec.setWidth 64 (x.img.us.getD (s.regs.rsi.toBitVec.toNat + 1) 0#32)).toNat).isSome := by
    rw [hgv]; exact hdg
  have hnE : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat < n := by
    rw [hfv]; omega
  have hmE : goModel x s = domMatchGo x.st x.args x.cs.length x.cs.length
      (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat s.regs.rdx.toBitVec.toNat
      (BitVec.setWidth 64 (x.img.us.getD (s.regs.rsi.toBitVec.toNat + 1) 0#32)).toNat := by
    rw [hgm, hfv, hgv, hd0]
  have hftE : Fits x (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0 := by
    rw [hfv]; exact (fits_app hok.wf hde0 hv0 hft).1
  clear hw1 hw1t
  obtain ⟨v, hv⟩ := view_of_decodeE hde
  obtain ⟨vt, hvt⟩ := view_of_decodeE hdt
  have hc0' := cut0_beq hok hv
  obtain ⟨htag, hfl, h1, h2, h32⟩ := live_facts2 hok hv
  obtain ⟨htagt, hflt, h1t, h2t, h32t⟩ := live_facts2 hok hvt
  have hj : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat < x.img.us.length := by
    have := Node.units_pos (Node.e v); omega
  have hjt : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rsi.toBitVec.toNat + 1) 0#32)).toNat < x.img.us.length := by
    have := Node.units_pos (Node.e vt); omega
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
  have hsv : Kraken.X64.SysV.SavedRegs t s := ⟨h_bx, h_bp, h12, h13, h14, h15⟩
  xrun hk stops ["dom_match_go"]
  all_goals first
    | (
       have hz : BitVec.setWidth 16 (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32 >>> 16) = 0#16 := by
         first | assumption | (apply beq_iff_eq.mp; assumption)
       have hcut : lbrCut x.st (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0 = true := by
         rw [← hc0']; simp only [beq_iff_eq]; exact hz
       xend
       refine hret (by rw [hsp]) hdf hsv hp10 hp11 ?_ (hmem_ret hm)
       rw [sete_eq_u]
       rw [hmE, hd0, dm_cut hcut])
    | (
       have h5e : BitVec.setWidth 8 (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32) = 5#8 := by
         first | assumption | (apply beq_iff_eq.mp; assumption)
       have hnc : lbrCut x.st (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0 = false := by
         rw [← hc0']; assumption
       have h5 := tag8_is (c := 5) h5e
       rw [htag] at h5
       xstep 1
       xstep 1
       all_goals first
         | (
            have h5te : BitVec.setWidth 8 (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rsi.toBitVec.toNat + 1) 0#32)).toNat 0#32) = 5#8 := by
              first | assumption | (apply beq_iff_eq.mp; assumption)
            have h5t := tag8_is (c := 5) h5te
            rw [htagt] at h5t
            obtain ⟨f', a', rfl⟩ : ∃ f a, v = .app f a := node_app h5
            obtain ⟨g', b', rfl⟩ : ∃ g b, vt = .app g b := node_app h5t
            first
              | (xcut .app
                 · exact ⟨At.tail hAt0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hde hdt hd hnE (by rw [hmE]; rfl), hd0, hftE,
                     by rw [hd0]; exact hnc, f', a', g', b', hv, hvt⟩
                 · exact hmem_at hm
                 · omega)
              | (xrun hk
                 xcut .app
                 · exact ⟨At.tail hAt0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hde hdt hd hnE (by rw [hmE]; rfl), hd0, hftE,
                     by rw [hd0]; exact hnc, f', a', g', b', hv, hvt⟩
                 · exact hmem_at hm
                 · omega))
         | (
            have h5tn : (BitVec.setWidth 8 (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rsi.toBitVec.toNat + 1) 0#32)).toNat 0#32) == 5#8) = false := by assumption
            have h5t := tag8_ne (c := 5) h5tn
            rw [htagt] at h5t
            have hne : tagOf (.e v) ≠ tagOf (.e vt) := by rw [h5]; exact fun e => h5t e.symm
            first
              | (xrun hk
                 xend
                 refine hret (by rw [hsp]) hdf hsv hp10 hp11 ?_ (hmem_ret hm)
                 rw [hmE, hd0, dm_ntag hnc hv hvt hne (by rw [h5]; decide)]; rfl)
              | (xend
                 refine hret (by rw [hsp]) hdf hsv hp10 hp11 ?_ (hmem_ret hm)
                 rw [hmE, hd0, dm_ntag hnc hv hvt hne (by rw [h5]; decide)]; rfl)))
    | (
       have h5n : (BitVec.setWidth 8 (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32) == 5#8) = false := by assumption
       refine tail_go hc ?_ hsp hal hdf hsv hp10 hp11 ⟨hok, hlim, hbx, hbp, htop, hde, hdt, hd, hcs⟩
         ⟨hrB, hrS, hrA, hsa⟩ hstk (hmod.trans (by rw [hmE]; rfl))
       intro m hm
       simp only [GoCells]
       rw [← hsp] at hm
       first | exact hm | xsep hm)

end ConLecheX86.Hand.Prove.F7.DomMatch.Go
