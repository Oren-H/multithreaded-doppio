import ConLecheX86.F2.Prove.F7.DomMatchLv.DomBase

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Link
open ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F5c (LPLists u32Of ULoc)
open ConLecheX86.Hand.Prove.F7.DomMatch.Go (GoA GoCells goC goNeed goModel any_of tag_is tag_ne tags_eq tags_ne)
open ConLecheX86.F2.Prove.Lvl.Subst (and512)
open ConLecheX86.F2.Prove.F5.HLB (view_of_decodeE kids_of_decodeE)

namespace ConLecheX86.F2.Prove.F7.DomMatchLv

open Code

variable [XHost]

omit [XHost] in
/-- The header of a live term for the tests. -/
theorem hdrE {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE} (hv : st.viewE? h = some v) :
    h + 3 ≤ img.us.length ∧ h < 2 ^ 32 ∧ ConLecheX86.Prove.Store.fld (hdrAt img.us h) 0 8 = tagOf (.e v) ∧
      (img.us.getD h 0#32 &&& 512#32 = if st.hasLP h then 512#32 else 0#32) ∧ FieldsOK2 img.us h (.e v) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ConLecheX86.Prove.Store.live_facts2 hok hv
  have h6 := (kid_facts2 hok (decodeE_isSome_of_view hok.wf hv)).2.1
  obtain ⟨ent, hent, -⟩ := node?_eq_some (node?_of_viewE hv)
  have h7 := ConLecheX86.F2.Prove.Lvl.Subst.kidHdr hok (h := h) (by rw [hent]; rfl)
  rw [ConLecheX86.Prove.Store.toNat_hdrAtU] at h7
  exact ⟨h6, h5, h1, by rw [and512, show (img.us.getD h 0#32).toNat.testBit 9 = st.hasLP h from h7], h2⟩

set_option maxHeartbeats 4000000 in
theorem rd_go {k : Nat} (hk : XInfixAt codeM k) (n : Nat) (x : LvA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (dcuts n x R ra t).Region ((dmBelow n).Outcome 0 x R ra t) .go := by
  xenter hk
  have hAt := hpre
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hal, hok, hlim, hLs, ⟨⟨hrB, hrS, hrA, hsa⟩, hLa⟩, hstk, h10, h11⟩, hneed, hn, hmod, hft⟩ := hpre
  simp only [DMem, dmBelow, dmLvC, GoCells, MachineData.noMem]
  obtain ⟨h_bx, h_bp, h12, h13, h14, h15⟩ := hsaved
  rw [← h14, ← h15]
  xstep 2
  xstep 1
  · xend
    exact dm_exh (n := n) h14 h15 hdf hkept (any_of (by xent) hm)
  · have hg : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      have h := ‹s.regs.rsp.toBitVec.ult x.lim = false›
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
      exact h
    xrun hk
    xcut .top
    · exact ⟨hAt, hg⟩
    · simp only [DMem, dmBelow, dmLvC, GoCells, MachineData.noMem]
      rw [memRegion_zero, ← h14, ← h15]
      xsep hm
    · show (s.regs.rdi.toBitVec.toNat + 2) * 2 ^ 80 < (s.regs.rdi.toBitVec.toNat + 3) * 2 ^ 80
      omega

omit [XHost] in
/-- The kind of a node by its tag. -/
theorem of_tag {v : NodeE} : (tagOf (.e v) = 5 → ∃ f a, v = .app f a) ∧ (tagOf (.e v) = 4 → ∃ f a, v = .const f a) ∧ (tagOf (.e v) = 7 → ∃ f a, v = .forallE f a) ∧
    (tagOf (.e v) = 6 → ∃ f a, v = .lam f a) ∧ (tagOf (.e v) = 3 → ∃ u, v = .sort u) := by
  cases v <;> simp [tagOf]

set_option maxHeartbeats 16000000 in
/-- The loop head: the name-free term to `dom_match_go`, then the arm by the tag. -/
theorem rd_top {k : Nat} (hk : XInfixAt codeM k) (hgo : goC.Meets 0 (Kraken.Labels.label! "dom_match_go")) (n : Nat) (x : LvA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (dcuts n x R ra t).Region ((dmBelow n).Outcome 0 x R ra t) .top := by
  obtain ⟨O, hO⟩ : ∃ O, O = (dmBelow n).Outcome 0 x R ra t := ⟨_, rfl⟩
  rw [← hO]
  xenter hk
  obtain ⟨hAt, hg⟩ := hpre
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hal, hok, hlim, hLs, ⟨⟨hrB, hrS, hrA, hsa⟩, hLa⟩, hstk, h10, h11⟩, hneed, hn, hmod, hft⟩ := hAt
  obtain ⟨p10, p11, htop, hde, hdt, hd, hcs⟩ := hneed
  obtain ⟨v, hv⟩ := view_of_decodeE hde
  obtain ⟨vt, hvt⟩ := view_of_decodeE hdt
  obtain ⟨hl1, h32, htag, hbit, -⟩ := hdrE hok hv
  obtain ⟨hl2, h32t, htagt, -, -⟩ := hdrE hok hvt
  have hj : s.regs.rdi.toBitVec.toNat < x.img.us.length := by omega
  have hjt : s.regs.rsi.toBitVec.toNat < x.img.us.length := by omega
  have t8 := (ConLecheX86.Hand.Prove.F7.DomMatch.Go.tag8_toNat x.img.us s.regs.rdi.toBitVec.toNat).trans htag
  have hr8 : RdOK s.regs.rsp.toBitVec 8 := by have := hstk.1; simpa using this
  have hAt : DAt n x t s := ⟨⟨hsp, hsaved, hdf, hkept, hal, hok, hlim, hLs, ⟨⟨hrB, hrS, hrA, hsa⟩, hLa⟩, hstk, h10, h11⟩, ⟨p10, p11, htop, hde, hdt, hd, hcs⟩, hn, hmod, hft⟩
  have hsv := hsaved
  obtain ⟨h_bx, h_bp, h12, h13, h14, h15⟩ := hsaved
  simp only [DMem, dmBelow, dmLvC, GoCells, MachineData.noMem]
  rw [← h14, ← h15]
  have tis : ∀ {c : Nat}, BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = BitVec.ofNat 8 c → c < 256 → tagOf (.e v) = c := by
    intro c h hc; rw [h, BitVec.toNat_ofNat] at t8; omega
  have tne : ∀ {c : Nat}, (BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) == BitVec.ofNat 8 c) = false → tagOf (.e v) ≠ c := by
    intro c h he
    rw [beq_eq_false_iff_ne] at h
    exact h (BitVec.eq_of_toNat_eq (by rw [t8, he, BitVec.toNat_ofNat]; have := (BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)).isLt; omega))
  have hmem_at : ∀ {m : DataMem}, m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗
        ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.cs.length)) x.cs ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ x.L.cells) ∗ R → m ⊨ DMem n x R ra t s := by
    intro m hm
    simp only [DMem, dmBelow, dmLvC, GoCells, MachineData.noMem]
    rw [memRegion_zero, ← h14, ← h15]
    xsep hm
  have hret : ∀ {st : MachineData}, st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 → st.df = false → Kraken.X64.SysV.SavedRegs t st →
      st.regs.r10 = t.regs.r10 → st.regs.r11 = t.regs.r11 → st.regs.rax.toBitVec.toNat = (dmModel x s).toNat →
      st.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗
        ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.cs.length)) x.cs ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ x.L.cells) ∗ R → O ⟨st, ra⟩ := by
    intro st a b c e f g i
    rw [hO]
    refine dm_ret a b c Kept.intro e f (by rw [hmod]; exact g) ?_
    simp only [GoCells]; rw [hsp, h14, h15] at i; xsep i
  have hcutm : ∀ {s' : MachineData}, s'.regs.rsp = s.regs.rsp → s'.regs.rbx = s.regs.rbx → s'.regs.rbp = s.regs.rbp → s'.regs.r12 = s.regs.r12 →
      s'.regs.r13 = s.regs.r13 → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = s.df → s'.regs.r10 = s.regs.r10 → s'.regs.r11 = s.regs.r11 →
      s'.regs.rdi = s.regs.rdi → s'.regs.rsi = s.regs.rsi → s'.regs.rdx = s.regs.rdx → DAt n x t s' :=
    fun a b c d e f g h i j k l m => DAt.tail hAt a b c d e f g h i j (by rw [k]; exact hde) (by rw [l]; exact hdt) (by rw [m]; exact hd) (by rw [k]; exact hn)
      (by simp only [dmModel]; rw [k, l, m]) (by rw [k, m]; exact hft)
  have hmeas : (s.regs.rdi.toBitVec.toNat + 1) * 2 ^ 80 + 9 < (s.regs.rdi.toBitVec.toNat + 2) * 2 ^ 80 := by omega
  have hlp : (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 512#32 == 0#32) = false → x.st.hasLP s.regs.rdi.toBitVec.toNat = true := by
    intro h; rw [hbit] at h; cases h' : x.st.hasLP s.regs.rdi.toBitVec.toNat
    · rw [h'] at h; exact absurd h (by decide)
    · rfl
  have hcap : x.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf2.cap_le
  xrun hk
  ·
    have h9' := ‹x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 512#32 = 0#32›
    have hlp0 : x.st.hasLP s.regs.rdi.toBitVec.toNat = false := by
      rw [hbit] at h9'; cases h' : x.st.hasLP s.regs.rdi.toBitVec.toNat
      · rfl
      · rw [h'] at h9'; exact absurd h9' (by decide)
    refine ConLecheX86.Prove.Env.InstallCv.exit_tail hgo (x := x.toGoA) (R := x.L.cells ∗ R) (ra := ra) (by decide) ?_ hal hdf
      ⟨hok, hlim, p10, p11, htop, hde, hdt, hd, hcs⟩ ⟨hrB, hrS, hrA, hsa⟩ hstk ?_
    · intro m hm
      simp only [goC, GoCells, MachineData.noMem]
      rw [memRegion_zero, hsp]
      rw [hsp] at hm
      xsep hm
    · intro m st _ h
      rw [hO]
      refine Or.inl (dm_tail h hsp hsv Kept.intro (fun _ _ h => h) ?_ ?_ ?_)
      · intro m' hm'
        simp only [goC, GoCells, MachineData.noMem] at hm' ⊢
        rw [h14, h15, hsp] at hm'
        xsep hm'
      · intro m' hm'
        rw [← sepConj_assoc] at hm'
        exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm'
      · rintro ⟨r1, r2, r3⟩
        refine ⟨?_, r2.trans h10, r3.trans h11⟩
        rw [hmod]
        simp only [dmModel, dmM]
        rw [dl_noLP hlp0]
        exact r1
  ·
    have hte := tags_eq htag htagt ‹BitVec.setWidth 8 (x.img.us.getD s.regs.rsi.toBitVec.toNat 0#32) = _›
    have h5 := tis ‹BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = 5#8› (by decide)
    obtain ⟨f, a, rfl⟩ : ∃ f a, v = .app f a := of_tag.1 h5
    obtain ⟨f', a', rfl⟩ : ∃ f' a', vt = .app f' a' := of_tag.1 (hte)
    xcut (.app f a f' a')
    · exact ⟨hcutm rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, ⟨hg, hlp ‹_›⟩, hv, hvt⟩
    · exact hmem_at hm
    · exact hmeas
  ·
    have hte := tags_eq htag htagt ‹BitVec.setWidth 8 (x.img.us.getD s.regs.rsi.toBitVec.toNat 0#32) = _›
    have h5 := tis ‹BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = 4#8› (by decide)
    obtain ⟨f, a, rfl⟩ : ∃ f a, v = .const f a := of_tag.2.1 h5
    obtain ⟨f', a', rfl⟩ : ∃ f' a', vt = .const f' a' := of_tag.2.1 (hte)
    xcut (.const f a f' a')
    · exact ⟨hcutm rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, ⟨hg, hlp ‹_›⟩, hv, hvt⟩
    · exact hmem_at hm
    · exact hmeas
  ·
    have hte := tags_eq htag htagt ‹BitVec.setWidth 8 (x.img.us.getD s.regs.rsi.toBitVec.toNat 0#32) = _›
    have h5 := tis ‹BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = 7#8› (by decide)
    obtain ⟨f, a, rfl⟩ : ∃ f a, v = .forallE f a := of_tag.2.2.1 h5
    obtain ⟨f', a', rfl⟩ : ∃ f' a', vt = .forallE f' a' := of_tag.2.2.1 (hte)
    xcut (.bin f a f' a')
    · exact ⟨hcutm rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, ⟨hg, hlp ‹_›⟩, .inr ⟨hv, hvt⟩⟩
    · exact hmem_at hm
    · exact hmeas
  ·
    have hte := tags_eq htag htagt ‹BitVec.setWidth 8 (x.img.us.getD s.regs.rsi.toBitVec.toNat 0#32) = _›
    have h5 := tis ‹BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = 6#8› (by decide)
    obtain ⟨f, a, rfl⟩ : ∃ f a, v = .lam f a := of_tag.2.2.2.1 h5
    obtain ⟨f', a', rfl⟩ : ∃ f' a', vt = .lam f' a' := of_tag.2.2.2.1 (hte)
    xcut (.bin f a f' a')
    · exact ⟨hcutm rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, ⟨hg, hlp ‹_›⟩, .inl ⟨hv, hvt⟩⟩
    · exact hmem_at hm
    · exact hmeas
  ·
    have hte := tags_eq htag htagt ‹BitVec.setWidth 8 (x.img.us.getD s.regs.rsi.toBitVec.toNat 0#32) = _›
    have h5 := tis ‹BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = 3#8› (by decide)
    obtain ⟨u, rfl⟩ : ∃ u, v = .sort u := of_tag.2.2.2.2 h5
    obtain ⟨u', rfl⟩ : ∃ u', vt = .sort u' := of_tag.2.2.2.2 (hte)
    xcut (.sort u u')
    · exact ⟨hcutm rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, ⟨hg, hlp ‹_›⟩, hv, hvt⟩
    · exact hmem_at hm
    · exact hmeas
  ·
    have hne := tags_ne htag htagt ‹(BitVec.setWidth 8 (x.img.us.getD s.regs.rsi.toBitVec.toNat 0#32) == _) = false›
    have hl := hlp ‹_›
    xend
    exact hret (by rw [hsp]) hdf hsv h10 h11 (by simp only [dmModel, dmM]; rw [dl_ntag hl hv hvt hne]; rfl) hm
  ·
    have n5 := tne ‹(BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) == 5#8) = false›
    have n4 := tne ‹(BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) == 4#8) = false›
    have n7 := tne ‹(BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) == 7#8) = false›
    have n6 := tne ‹(BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) == 6#8) = false›
    have n3 := tne ‹(BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) == 3#8) = false›
    have hl := hlp ‹_›
    xend
    exact hret (by rw [hsp]) hdf hsv h10 h11 (by simp only [dmModel, dmM]; rw [dl_other hl hv n3 n4 n5 n6 n7]; rfl) hm

end ConLecheX86.F2.Prove.F7.DomMatchLv
