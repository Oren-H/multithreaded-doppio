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

set_option maxHeartbeats 8000000 in
theorem r_app_f {k : Nat} (hk : XInfixAt codeG k) (n : Nat) (x : GoA) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts n x R ra t).Region ((goBelow n).Outcome 0 x R ra t) .app_f := by
  xenter hk
  obtain ⟨hAt, ⟨hg, hc0⟩, f, a, g, b, hv0, hvt0, hgm⟩ := hpre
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
  have hde : (x.st.decodeE (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat).isSome := by rw [hfv]; exact hdf'
  have hdt : (x.st.decodeE (BitVec.setWidth 64 (x.img.us.getD (s.regs.rsi.toBitVec.toNat + 1) 0#32)).toNat).isSome := by rw [hgv]; exact hdg
  have hnE : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat < n := by rw [hfv]; omega
  have hEf : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat < s.regs.rdi.toBitVec.toNat := by rw [hfv]; exact hf
  have hmE : goModel x s = domMatchGo x.st x.args x.cs.length x.cs.length (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat s.regs.rdx.toBitVec.toNat
      (BitVec.setWidth 64 (x.img.us.getD (s.regs.rsi.toBitVec.toNat + 1) 0#32)).toNat := by
    rw [hgm, hfv, hgv]
  clear hw1 hw1t
  xstep 3
  obtain ⟨E, hE⟩ : ∃ E, BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32) = E := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, BitVec.setWidth 64 (x.img.us.getD (s.regs.rsi.toBitVec.toNat + 1) 0#32) = T := ⟨_, rfl⟩
  rw [hE] at hde hnE hEf hmE ⊢
  rw [hT] at hdt hmE ⊢
  clear hE hT hfv hgv
  obtain ⟨v, hv⟩ := view_of_decodeE hde
  obtain ⟨vt, hvt⟩ := view_of_decodeE hdt
  have hct := cut_test hok hv s.regs.rdx.toBitVec hd
  obtain ⟨htag, hfl, h1, h2, h32⟩ := live_facts2 hok hv
  obtain ⟨htagt, hflt, h1t, h2t, h32t⟩ := live_facts2 hok hvt
  have hj : E.toNat < x.img.us.length := by have := Node.units_pos (Node.e v); omega
  have hjt : T.toNat < x.img.us.length := by have := Node.units_pos (Node.e vt); omega
  have hkid := kids_of_decodeE hde hv
  have htag32 := tag32u x.img.us E.toNat
  rw [htag] at htag32
  have hret : ∀ {st : MachineData}, st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 → st.df = false →
      Kraken.X64.SysV.SavedRegs t st → st.regs.r10 = t.regs.r10 → st.regs.r11 = t.regs.r11 →
      st.regs.rax.toBitVec.toNat = (goModel x s).toNat →
      st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (GoCells x t ∗ R) →
      (goBelow n).Outcome 0 x R ra t ⟨st, ra⟩ := fun a b c p q d e =>
    go_ret a b c Kept.intro p q (by rw [hmod]; exact d) e
  have hc_of : s.regs.rdx.toBitVec.ult (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16
      (x.img.us.getD E.toNat 0#32 >>> 16)))) = true →
      lbrCut x.st E.toNat s.regs.rdx.toBitVec.toNat = false := by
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
    have hte := tags_eq htag htagt ‹BitVec.setWidth 8 (x.img.us.getD T.toNat 0#32) = _›
    have h5 := tag_is htag32 ‹BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD E.toNat 0#32)) = 5#32›
    obtain ⟨f, a, rfl⟩ : ∃ f a, v = .app f a := node_app h5
    obtain ⟨g, b, rfl⟩ : ∃ g b, vt = .app g b := node_app hte
    xcut .app
    · exact ⟨At.tail hAt0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hde hdt hd hnE (by rw [hmE]; rfl), ⟨hg, hc⟩, f, a, g, b, hv, hvt⟩
    · exact hmem_at hm
    · omega
  ·
    have hcut : lbrCut x.st E.toNat s.regs.rdx.toBitVec.toNat = true := by
      have h := ‹s.regs.rdx.toBitVec.ult _ = false›; rw [hct] at h; simpa using h
    xend
    refine hret (by rw [hsp]) hdf hsv hp10 hp11 ?_ (hmem_ret hm)
    rw [sete_eq h32 h32t]
    rw [hmE, dm_cut hcut]
  ·
    have hc := hc_of ‹_›
    have h1' := tag_is htag32 ‹BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD E.toNat 0#32)) = 1#32›
    obtain ⟨i, rfl⟩ : ∃ i, v = .bvar i := node_bvar h1'
    xcut .bvar
    · exact ⟨At.tail hAt0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hde hdt hd hnE (by rw [hmE]; rfl), ⟨hg, hc⟩, i, hv⟩
    · exact hmem_at hm
    · omega
  ·
    have hc := hc_of ‹_›
    have hne := tags_ne htag htagt ‹(BitVec.setWidth 8 (x.img.us.getD T.toNat 0#32) == _) = false›
    have hn1 := tag_ne htag32 ‹(BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD E.toNat 0#32)) == 1#32) = false›
    xend
    refine hret (by rw [hsp]) hdf hsv hp10 hp11 ?_ (hmem_ret hm)
    rw [hmE, dm_ntag hc hv hvt hne hn1]; rfl
  ·
    have hc := hc_of ‹_›
    have h1' := tag_is htag32 ‹BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD E.toNat 0#32)) = 1#32›
    obtain ⟨i, rfl⟩ : ∃ i, v = .bvar i := node_bvar h1'
    xcut .bvar
    · exact ⟨At.tail hAt0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hde hdt hd hnE (by rw [hmE]; rfl), ⟨hg, hc⟩, i, hv⟩
    · exact hmem_at hm
    · omega
  ·
    have hc := hc_of ‹_›
    have hte := tags_eq htag htagt ‹BitVec.setWidth 8 (x.img.us.getD T.toNat 0#32) = _›
    have h7 := tag_is htag32 ‹BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD E.toNat 0#32)) = 7#32›
    obtain ⟨ty, b, rfl⟩ : ∃ ty b, v = .forallE ty b := node_pi h7
    obtain ⟨ty', b', rfl⟩ : ∃ ty' b', vt = .forallE ty' b' := node_pi hte
    xcut .bin
    · exact ⟨At.tail hAt0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hde hdt hd hnE (by rw [hmE]; rfl), ⟨hg, hc⟩, ty, b, ty', b', Or.inr ⟨hv, hvt⟩⟩
    · exact hmem_at hm
    · omega
  ·
    have hc := hc_of ‹_›
    have hte := tags_eq htag htagt ‹BitVec.setWidth 8 (x.img.us.getD T.toNat 0#32) = _›
    have h6 := tag_is htag32 ‹BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD E.toNat 0#32)) = 6#32›
    obtain ⟨ty, b, rfl⟩ : ∃ ty b, v = .lam ty b := node_lam h6
    obtain ⟨ty', b', rfl⟩ : ∃ ty' b', vt = .lam ty' b' := node_lam hte
    xcut .bin
    · exact ⟨At.tail hAt0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hde hdt hd hnE (by rw [hmE]; rfl), ⟨hg, hc⟩, ty, b, ty', b', Or.inl ⟨hv, hvt⟩⟩
    · exact hmem_at hm
    · omega
  ·
    have hc := hc_of ‹_›
    have hte := tags_eq htag htagt ‹BitVec.setWidth 8 (x.img.us.getD T.toNat 0#32) = _›
    have h8 := tag_is htag32 ‹BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD E.toNat 0#32)) = 8#32›
    obtain ⟨ty, w, b, rfl⟩ : ∃ ty w b, v = .letE ty w b := node_let h8
    obtain ⟨ty', w', b', rfl⟩ : ∃ ty' w' b', vt = .letE ty' w' b' := node_let hte
    xcut .lett
    · exact ⟨At.tail hAt0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hde hdt hd hnE (by rw [hmE]; rfl), ⟨hg, hc⟩, ty, w, b, ty', w', b', hv, hvt⟩
    · exact hmem_at hm
    · omega
  ·
    have hc := hc_of ‹_›
    have hte := tags_eq htag htagt ‹BitVec.setWidth 8 (x.img.us.getD T.toNat 0#32) = _›
    have h11 := tag_is htag32 ‹BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD E.toNat 0#32)) = 11#32›
    obtain ⟨sn, i, e, rfl⟩ : ∃ sn i e, v = .proj sn i e := node_proj h11
    obtain ⟨sn', i', e', rfl⟩ : ∃ sn' i' e', vt = .proj sn' i' e' := node_proj hte
    xcut .proj
    · exact ⟨At.tail hAt0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hde hdt hd hnE (by rw [hmE]; rfl), ⟨hg, hc⟩, sn, i, e, sn', i', e', hv, hvt⟩
    · exact hmem_at hm
    · omega
  ·
    have hc := hc_of ‹_›
    have n5 := tag_ne htag32 ‹(BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD E.toNat 0#32)) == 5#32) = false›
    have n1 := tag_ne htag32 ‹(BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD E.toNat 0#32)) == 1#32) = false›
    have n7 := tag_ne htag32 ‹(BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD E.toNat 0#32)) == 7#32) = false›
    have n6 := tag_ne htag32 ‹(BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD E.toNat 0#32)) == 6#32) = false›
    have n8 := tag_ne htag32 ‹(BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD E.toNat 0#32)) == 8#32) = false›
    have n11 := tag_ne htag32 ‹(BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD E.toNat 0#32)) == 11#32) = false›
    xend
    refine hret (by rw [hsp]) hdf hsv hp10 hp11 ?_ (hmem_ret hm)
    rw [sete_eq h32 h32t]
    rw [hmE, dm_leaf hc hv n1 n5 n6 n7 n8 n11]

end ConLecheX86.Hand.Prove.F7.DomMatch.Go
