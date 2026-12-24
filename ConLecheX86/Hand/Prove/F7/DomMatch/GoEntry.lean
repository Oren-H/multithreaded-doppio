import ConLecheX86.Hand.Prove.F7.DomMatch.GoFacts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Exit

namespace ConLecheX86.Hand.Prove.F7.DomMatch.Go

open ConLecheX86.Hand.Prove.F7.DomMatch.Code
open ConLecheX86.F2.Prove.F5.HLB (view_of_decodeE kids_of_decodeE)

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_go {k : Nat} (hk : XInfixAt codeG k) (n : Nat) (x : GoA) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts n x R ra t).Region ((goBelow n).Outcome 0 x R ra t) .go := by
  xenter hk
  have hAt := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hok, hlim, ⟨hbx, hbp, htop, hde, hdt, hd, hcs⟩, hn, hrB, hrS, hrA, hsa,
    hstk, hmod, hp10, hp11⟩ := hpre
  simp only [AtMem, goBelow, goC, GoCells, MachineData.noMem]
  obtain ⟨h_bx, h_bp, h12, h13, h14, h15⟩ := hsaved
  rw [← h14, ← h15]
  have hr8 : RdOK s.regs.rsp.toBitVec 8 := by
    have := hstk.1; simpa using this
  xstep 2
  xstep 1
  · xend
    exact out_exh (n := n) h14 h15 hdf hkept (any_of (by xent) hm)
  · have hg : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      have h := ‹s.regs.rsp.toBitVec.ult x.lim = false›
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
      exact h
    xrun hk
    xcut .top
    · exact ⟨hAt, hg⟩
    · simp only [AtMem, goBelow, goC, GoCells, MachineData.noMem]
      rw [memRegion_zero, ← h14, ← h15]
      xsep hm
    · omega

set_option maxHeartbeats 4000000 in
theorem r_top {k : Nat} (hk : XInfixAt codeG k) (n : Nat) (x : GoA) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts n x R ra t).Region ((goBelow n).Outcome 0 x R ra t) .top := by
  xenter hk
  obtain ⟨hAt, hg⟩ := hpre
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
  have hct := cut_test hok hv s.regs.rdx.toBitVec hd
  obtain ⟨htag, hfl, h1, h2, h32⟩ := live_facts2 hok hv
  obtain ⟨htagt, hflt, h1t, h2t, h32t⟩ := live_facts2 hok hvt
  have hj : s.regs.rdi.toBitVec.toNat < x.img.us.length := by have := Node.units_pos (Node.e v); omega
  have hjt : s.regs.rsi.toBitVec.toNat < x.img.us.length := by have := Node.units_pos (Node.e vt); omega
  have hkid := kids_of_decodeE hde hv
  have htag32 := tag32u x.img.us s.regs.rdi.toBitVec.toNat
  rw [htag] at htag32
  have hret : ∀ {st : MachineData}, st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 → st.df = false →
      Kraken.X64.SysV.SavedRegs t st → st.regs.r10 = t.regs.r10 → st.regs.r11 = t.regs.r11 →
      st.regs.rax.toBitVec.toNat = (goModel x s).toNat →
      st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (GoCells x t ∗ R) →
      (goBelow n).Outcome 0 x R ra t ⟨st, ra⟩ := fun a b c p q d e =>
    go_ret a b c Kept.intro p q (by rw [hmod]; exact d) e
  have hc_of : s.regs.rdx.toBitVec.ult (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16
      (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 >>> 16)))) = true →
      lbrCut x.st s.regs.rdi.toBitVec.toNat s.regs.rdx.toBitVec.toNat = false := by
    intro h; rw [hct] at h; simpa using h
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
  xrun hk
  ·
    have hc := hc_of ‹_›
    have hte := tags_eq htag htagt ‹BitVec.setWidth 8 (x.img.us.getD s.regs.rsi.toBitVec.toNat 0#32) = _›
    have h5 := tag_is htag32 ‹BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = 5#32›
    obtain ⟨f, a, rfl⟩ : ∃ f a, v = .app f a := node_app h5
    obtain ⟨g, b, rfl⟩ : ∃ g b, vt = .app g b := node_app hte
    xcut .app
    · exact ⟨hAt, ⟨hg, hc⟩, f, a, g, b, hv, hvt⟩
    · exact hmem_at hm
    · omega
  ·
    have hcut : lbrCut x.st s.regs.rdi.toBitVec.toNat s.regs.rdx.toBitVec.toNat = true := by
      have h := ‹s.regs.rdx.toBitVec.ult _ = false›; rw [hct] at h; simpa using h
    xend
    refine hret (by rw [hsp]) hdf hsv hp10 hp11 ?_ (hmem_ret hm)
    rw [sete_eq h32 h32t]
    simp only [goModel]; rw [dm_cut hcut]
  ·
    have hc := hc_of ‹_›
    have h1' := tag_is htag32 ‹BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = 1#32›
    obtain ⟨i, rfl⟩ : ∃ i, v = .bvar i := node_bvar h1'
    xcut .bvar
    · exact ⟨hAt, ⟨hg, hc⟩, i, hv⟩
    · exact hmem_at hm
    · omega
  ·
    have hc := hc_of ‹_›
    have hne := tags_ne htag htagt ‹(BitVec.setWidth 8 (x.img.us.getD s.regs.rsi.toBitVec.toNat 0#32) == _) = false›
    have hn1 := tag_ne htag32 ‹(BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) == 1#32) = false›
    xend
    refine hret (by rw [hsp]) hdf hsv hp10 hp11 ?_ (hmem_ret hm)
    simp only [goModel]; rw [dm_ntag hc hv hvt hne hn1]; rfl
  ·
    have hc := hc_of ‹_›
    have h1' := tag_is htag32 ‹BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = 1#32›
    obtain ⟨i, rfl⟩ : ∃ i, v = .bvar i := node_bvar h1'
    xcut .bvar
    · exact ⟨hAt, ⟨hg, hc⟩, i, hv⟩
    · exact hmem_at hm
    · omega
  ·
    have hc := hc_of ‹_›
    have hte := tags_eq htag htagt ‹BitVec.setWidth 8 (x.img.us.getD s.regs.rsi.toBitVec.toNat 0#32) = _›
    have h7 := tag_is htag32 ‹BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = 7#32›
    obtain ⟨ty, b, rfl⟩ : ∃ ty b, v = .forallE ty b := node_pi h7
    obtain ⟨ty', b', rfl⟩ : ∃ ty' b', vt = .forallE ty' b' := node_pi hte
    xcut .bin
    · exact ⟨hAt, ⟨hg, hc⟩, ty, b, ty', b', Or.inr ⟨hv, hvt⟩⟩
    · exact hmem_at hm
    · omega
  ·
    have hc := hc_of ‹_›
    have hte := tags_eq htag htagt ‹BitVec.setWidth 8 (x.img.us.getD s.regs.rsi.toBitVec.toNat 0#32) = _›
    have h6 := tag_is htag32 ‹BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = 6#32›
    obtain ⟨ty, b, rfl⟩ : ∃ ty b, v = .lam ty b := node_lam h6
    obtain ⟨ty', b', rfl⟩ : ∃ ty' b', vt = .lam ty' b' := node_lam hte
    xcut .bin
    · exact ⟨hAt, ⟨hg, hc⟩, ty, b, ty', b', Or.inl ⟨hv, hvt⟩⟩
    · exact hmem_at hm
    · omega
  ·
    have hc := hc_of ‹_›
    have hte := tags_eq htag htagt ‹BitVec.setWidth 8 (x.img.us.getD s.regs.rsi.toBitVec.toNat 0#32) = _›
    have h8 := tag_is htag32 ‹BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = 8#32›
    obtain ⟨ty, w, b, rfl⟩ : ∃ ty w b, v = .letE ty w b := node_let h8
    obtain ⟨ty', w', b', rfl⟩ : ∃ ty' w' b', vt = .letE ty' w' b' := node_let hte
    xcut .lett
    · exact ⟨hAt, ⟨hg, hc⟩, ty, w, b, ty', w', b', hv, hvt⟩
    · exact hmem_at hm
    · omega
  ·
    have hc := hc_of ‹_›
    have hte := tags_eq htag htagt ‹BitVec.setWidth 8 (x.img.us.getD s.regs.rsi.toBitVec.toNat 0#32) = _›
    have h11 := tag_is htag32 ‹BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = 11#32›
    obtain ⟨sn, i, e, rfl⟩ : ∃ sn i e, v = .proj sn i e := node_proj h11
    obtain ⟨sn', i', e', rfl⟩ : ∃ sn' i' e', vt = .proj sn' i' e' := node_proj hte
    xcut .proj
    · exact ⟨hAt, ⟨hg, hc⟩, sn, i, e, sn', i', e', hv, hvt⟩
    · exact hmem_at hm
    · omega
  ·
    have hc := hc_of ‹_›
    have n5 := tag_ne htag32 ‹(BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) == 5#32) = false›
    have n1 := tag_ne htag32 ‹(BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) == 1#32) = false›
    have n7 := tag_ne htag32 ‹(BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) == 7#32) = false›
    have n6 := tag_ne htag32 ‹(BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) == 6#32) = false›
    have n8 := tag_ne htag32 ‹(BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) == 8#32) = false›
    have n11 := tag_ne htag32 ‹(BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) == 11#32) = false›
    xend
    refine hret (by rw [hsp]) hdf hsv hp10 hp11 ?_ (hmem_ret hm)
    rw [sete_eq h32 h32t]
    simp only [goModel]; rw [dm_leaf hc hv n1 n5 n6 n7 n8 n11]

end ConLecheX86.Hand.Prove.F7.DomMatch.Go
