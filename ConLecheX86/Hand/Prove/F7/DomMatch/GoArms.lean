import ConLecheX86.Hand.Prove.F7.DomMatch.GoEntry

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Exit

namespace ConLecheX86.Hand.Prove.F7.DomMatch.Go

open ConLecheX86.Hand.Prove.F7.DomMatch.Code
open ConLecheX86.F2.Prove.F5.HLB (view_of_decodeE kids_of_decodeE)

variable [XHost]

/-- `At` at a tail jump to a child pair: the same frame and pins, the new arguments decode, the cursor below the
saturation, the handle below the bound, the same answer. -/
theorem At.tail {n : Nat} {x : GoA} {t s s' : MachineData} (hAt : At n x t s)
    (h10 : s'.regs.r10 = s.regs.r10) (h11 : s'.regs.r11 = s.regs.r11)
    (hrsp : s'.regs.rsp = s.regs.rsp) (hbx : s'.regs.rbx = s.regs.rbx) (hbp : s'.regs.rbp = s.regs.rbp)
    (h12 : s'.regs.r12 = s.regs.r12) (h13 : s'.regs.r13 = s.regs.r13) (h14 : s'.regs.r14 = s.regs.r14)
    (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = s.df)
    (hde : (x.st.decodeE s'.regs.rdi.toBitVec.toNat).isSome) (hdt : (x.st.decodeE s'.regs.rsi.toBitVec.toNat).isSome)
    (hd : s'.regs.rdx.toBitVec.toNat < satLbr) (hn : s'.regs.rdi.toBitVec.toNat < n)
    (hm : goModel x s = goModel x s') : At n x t s' := by
  obtain ⟨hsp, ⟨s_bx, s_bp, s12, s13, s14, s15⟩, hdf0, -, hal, hok, hlim, ⟨hbx0, hbp0, htop, -, -, -, hcs⟩, -, hrB,
    hrS, hrA, hsa, hstk, hmod, hp10, hp11⟩ := hAt
  refine ⟨by rw [hrsp]; exact hsp, ⟨hbx.trans s_bx, hbp.trans s_bp, h12.trans s12, h13.trans s13, h14.trans s14,
    h15.trans s15⟩, by rw [hdf]; exact hdf0, Kept.intro, by rw [hrsp]; exact hal, hok, hlim,
    ⟨by rw [h10]; exact hbx0, by rw [h11]; exact hbp0, htop, hde, hdt, hd, hcs⟩, hn, by rw [h15]; exact hrB,
    by rw [h14]; exact hrS, hrA, by rw [hrsp]; exact hsa, by rw [hrsp]; exact hstk, hmod.trans hm, h10.trans hp10, h11.trans hp11⟩

/-- **A return of `dom_match_go`** from an arm, at the entry's frame: the answer is the call's. -/
theorem arm_ret {n : Nat} {x : GoA} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st)
    (h10 : st.regs.r10 = t.regs.r10) (h11 : st.regs.r11 = t.regs.r11)
    (hres : st.regs.rax.toBitVec.toNat = (goModel x t).toNat)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (GoCells x t ∗ R)) :
    (goBelow n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, sysv_ret_mem (by decide) ?_⟩, Kept.intro, hres, h10, h11⟩
  simp only [goBelow, goC, MachineData.noMem]
  rw [memRegion_zero]
  simp only [GoCells] at hm ⊢
  xsep hm

/-- The memory at a cut, from the cells the region holds (the frame unchanged). -/
theorem arm_mem {n : Nat} {x : GoA} {R : SepProp} {ra : Int64} {t s : MachineData} {m : DataMem}
    (hsp : s.regs.rsp = t.regs.rsp) (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15)
    (hm : m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
          ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.cs.length)) x.cs ∗
          memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) :
    m ⊨ AtMem n x R ra t s := by
  simp only [AtMem, goBelow, goC, GoCells, MachineData.noMem]
  rw [memRegion_zero, ← h14, ← h15]
  xsep hm

/-- The memory at a return, from the cells the region holds. -/
theorem arm_mem_ret {x : GoA} {R : SepProp} {ra : Int64} {t s : MachineData} {m : DataMem}
    (hsp : s.regs.rsp = t.regs.rsp) (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15)
    (hm : m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
          ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.cs.length)) x.cs ∗
          memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) :
    m ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (GoCells x t ∗ R) := by
  simp only [GoCells]
  rw [hsp, h14, h15] at hm
  xsep hm

omit [XHost] in
/-- `xorl %eax, %eax; cmpl %esi, %edi; sete %al` on two handles loaded as 32-bit units: the answer bit of `e == t`. -/
theorem sete_eq_u (X Y : BitVec 32) :
    ((0#64).replaceLow (BitVec.ofNat 8 (X == Y).toNat)).toNat =
      ((BitVec.setWidth 64 X).toNat == (BitVec.setWidth 64 Y).toNat).toNat := by
  have hX : (BitVec.setWidth 64 X).toNat < 2 ^ 32 := by rw [BitVec.toNat_setWidth]; have := X.isLt; omega
  have hY : (BitVec.setWidth 64 Y).toNat < 2 ^ 32 := by rw [BitVec.toNat_setWidth]; have := Y.isLt; omega
  have e := sete_eq hX hY
  have eX : BitVec.setWidth 32 (BitVec.setWidth 64 X) = X :=
    BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_setWidth]; have := X.isLt; omega)
  have eY : BitVec.setWidth 32 (BitVec.setWidth 64 Y) = Y :=
    BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_setWidth]; have := Y.isLt; omega)
  rw [eX, eY] at e
  exact e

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
  obtain ⟨v, hv⟩ := view_of_decodeE hde
  obtain ⟨vt, hvt⟩ := view_of_decodeE hdt
  have hct := cut_test hok hv s.regs.rdx.toBitVec hd
  obtain ⟨htag, hfl, h1, h2, h32⟩ := live_facts2 hok hv
  obtain ⟨htagt, hflt, h1t, h2t, h32t⟩ := live_facts2 hok hvt
  have hj : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat < x.img.us.length := by have := Node.units_pos (Node.e v); omega
  have hjt : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rsi.toBitVec.toNat + 1) 0#32)).toNat < x.img.us.length := by have := Node.units_pos (Node.e vt); omega
  have hkid := kids_of_decodeE hde hv
  have htag32 := tag32u x.img.us (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat
  rw [htag] at htag32
  have hret : ∀ {st : MachineData}, st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 → st.df = false →
      Kraken.X64.SysV.SavedRegs t st → st.regs.r10 = t.regs.r10 → st.regs.r11 = t.regs.r11 →
      st.regs.rax.toBitVec.toNat = (goModel x s).toNat →
      st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (GoCells x t ∗ R) →
      (goBelow n).Outcome 0 x R ra t ⟨st, ra⟩ := fun a b c p q d e =>
    go_ret a b c Kept.intro p q (by rw [hmod]; exact d) e
  have hc_of : s.regs.rdx.toBitVec.ult (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16
      (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32 >>> 16)))) = true →
      lbrCut x.st (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat s.regs.rdx.toBitVec.toNat = false := by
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
    have hte := tags_eq htag htagt ‹BitVec.setWidth 8 (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rsi.toBitVec.toNat + 1) 0#32)).toNat 0#32) = _›
    have h5 := tag_is htag32 ‹BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32)) = 5#32›
    obtain ⟨f, a, rfl⟩ : ∃ f a, v = .app f a := by cases v <;> simp_all [tagOf]
    obtain ⟨g, b, rfl⟩ : ∃ g b, vt = .app g b := by cases vt <;> simp_all [tagOf]
    xcut .app
    · exact ⟨At.tail hAt0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hde hdt hd hnE (by rw [hmE]; rfl), ⟨hg, hc⟩, f, a, g, b, hv, hvt⟩
    · exact hmem_at hm
    · omega
  ·
    have hcut : lbrCut x.st (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat s.regs.rdx.toBitVec.toNat = true := by
      have h := ‹s.regs.rdx.toBitVec.ult _ = false›; rw [hct] at h; simpa using h
    xend
    refine hret (by rw [hsp]) hdf hsv hp10 hp11 ?_ (hmem_ret hm)
    rw [sete_eq_u]
    rw [hmE, dm_cut hcut]
  ·
    have hc := hc_of ‹_›
    have h1' := tag_is htag32 ‹BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32)) = 1#32›
    obtain ⟨i, rfl⟩ : ∃ i, v = .bvar i := by cases v <;> simp_all [tagOf]
    xcut .bvar
    · exact ⟨At.tail hAt0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hde hdt hd hnE (by rw [hmE]; rfl), ⟨hg, hc⟩, i, hv⟩
    · exact hmem_at hm
    · omega
  ·
    have hc := hc_of ‹_›
    have hne := tags_ne htag htagt ‹(BitVec.setWidth 8 (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rsi.toBitVec.toNat + 1) 0#32)).toNat 0#32) == _) = false›
    have hn1 := tag_ne htag32 ‹(BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32)) == 1#32) = false›
    xend
    refine hret (by rw [hsp]) hdf hsv hp10 hp11 ?_ (hmem_ret hm)
    rw [hmE, dm_ntag hc hv hvt hne hn1]; rfl
  ·
    have hc := hc_of ‹_›
    have h1' := tag_is htag32 ‹BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32)) = 1#32›
    obtain ⟨i, rfl⟩ : ∃ i, v = .bvar i := by cases v <;> simp_all [tagOf]
    xcut .bvar
    · exact ⟨At.tail hAt0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hde hdt hd hnE (by rw [hmE]; rfl), ⟨hg, hc⟩, i, hv⟩
    · exact hmem_at hm
    · omega
  ·
    have hc := hc_of ‹_›
    have hte := tags_eq htag htagt ‹BitVec.setWidth 8 (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rsi.toBitVec.toNat + 1) 0#32)).toNat 0#32) = _›
    have h7 := tag_is htag32 ‹BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32)) = 7#32›
    obtain ⟨ty, b, rfl⟩ : ∃ ty b, v = .forallE ty b := by cases v <;> simp_all [tagOf]
    obtain ⟨ty', b', rfl⟩ : ∃ ty' b', vt = .forallE ty' b' := by cases vt <;> simp_all [tagOf]
    xcut .bin
    · exact ⟨At.tail hAt0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hde hdt hd hnE (by rw [hmE]; rfl), ⟨hg, hc⟩, ty, b, ty', b', Or.inr ⟨hv, hvt⟩⟩
    · exact hmem_at hm
    · omega
  ·
    have hc := hc_of ‹_›
    have hte := tags_eq htag htagt ‹BitVec.setWidth 8 (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rsi.toBitVec.toNat + 1) 0#32)).toNat 0#32) = _›
    have h6 := tag_is htag32 ‹BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32)) = 6#32›
    obtain ⟨ty, b, rfl⟩ : ∃ ty b, v = .lam ty b := by cases v <;> simp_all [tagOf]
    obtain ⟨ty', b', rfl⟩ : ∃ ty' b', vt = .lam ty' b' := by cases vt <;> simp_all [tagOf]
    xcut .bin
    · exact ⟨At.tail hAt0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hde hdt hd hnE (by rw [hmE]; rfl), ⟨hg, hc⟩, ty, b, ty', b', Or.inl ⟨hv, hvt⟩⟩
    · exact hmem_at hm
    · omega
  ·
    have hc := hc_of ‹_›
    have hte := tags_eq htag htagt ‹BitVec.setWidth 8 (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rsi.toBitVec.toNat + 1) 0#32)).toNat 0#32) = _›
    have h8 := tag_is htag32 ‹BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32)) = 8#32›
    obtain ⟨ty, w, b, rfl⟩ : ∃ ty w b, v = .letE ty w b := by cases v <;> simp_all [tagOf]
    obtain ⟨ty', w', b', rfl⟩ : ∃ ty' w' b', vt = .letE ty' w' b' := by cases vt <;> simp_all [tagOf]
    xcut .lett
    · exact ⟨At.tail hAt0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hde hdt hd hnE (by rw [hmE]; rfl), ⟨hg, hc⟩, ty, w, b, ty', w', b', hv, hvt⟩
    · exact hmem_at hm
    · omega
  ·
    have hc := hc_of ‹_›
    have hte := tags_eq htag htagt ‹BitVec.setWidth 8 (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rsi.toBitVec.toNat + 1) 0#32)).toNat 0#32) = _›
    have h11 := tag_is htag32 ‹BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32)) = 11#32›
    obtain ⟨sn, i, e, rfl⟩ : ∃ sn i e, v = .proj sn i e := by cases v <;> simp_all [tagOf]
    obtain ⟨sn', i', e', rfl⟩ : ∃ sn' i' e', vt = .proj sn' i' e' := by cases vt <;> simp_all [tagOf]
    xcut .proj
    · exact ⟨At.tail hAt0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hde hdt hd hnE (by rw [hmE]; rfl), ⟨hg, hc⟩, sn, i, e, sn', i', e', hv, hvt⟩
    · exact hmem_at hm
    · omega
  ·
    have hc := hc_of ‹_›
    have n5 := tag_ne htag32 ‹(BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32)) == 5#32) = false›
    have n1 := tag_ne htag32 ‹(BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32)) == 1#32) = false›
    have n7 := tag_ne htag32 ‹(BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32)) == 7#32) = false›
    have n6 := tag_ne htag32 ‹(BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32)) == 6#32) = false›
    have n8 := tag_ne htag32 ‹(BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32)) == 8#32) = false›
    have n11 := tag_ne htag32 ‹(BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32)) == 11#32) = false›
    xend
    refine hret (by rw [hsp]) hdf hsv hp10 hp11 ?_ (hmem_ret hm)
    rw [sete_eq_u]
    rw [hmE, dm_leaf hc hv n1 n5 n6 n7 n8 n11]

/-- The facts of a binder pair at the cut `bin`/`bin_b`: the type and the body children of both nodes (the same
places for `lam` and `forallE`), below the nodes, decodable, read from units 1 and 2. -/
theorem bin_kids {x : GoA} {h h' ty b ty' b' : Nat} (hok : StoreImgOK2 x.st x.img)
    (hde : (x.st.decodeE h).isSome) (hdt : (x.st.decodeE h').isSome)
    (hor : (x.st.viewE? h = some (.lam ty b) ∧ x.st.viewE? h' = some (.lam ty' b')) ∨
      (x.st.viewE? h = some (.forallE ty b) ∧ x.st.viewE? h' = some (.forallE ty' b'))) :
    @LT.lt Nat instLTNat ty h ∧ @LT.lt Nat instLTNat b h ∧ (x.st.decodeE ty).isSome ∧ (x.st.decodeE b).isSome ∧
      (x.st.decodeE ty').isSome ∧ (x.st.decodeE b').isSome ∧
      x.img.us.getD (h + 1) 0 = BitVec.ofNat 32 ty ∧ x.img.us.getD (h + 2) 0 = BitVec.ofNat 32 b ∧
      x.img.us.getD (h' + 1) 0 = BitVec.ofNat 32 ty' ∧ x.img.us.getD (h' + 2) 0 = BitVec.ofNat 32 b' ∧
      h + 3 ≤ x.img.us.length ∧ h' + 3 ≤ x.img.us.length := by
  rcases hor with ⟨hv, hvt⟩ | ⟨hv, hvt⟩
  all_goals
    obtain ⟨-, hfl, -, hu, -⟩ := live_facts2 hok hv
    obtain ⟨-, hflt, -, hut, -⟩ := live_facts2 hok hvt
    simp only [Node.units, Node.small, Node.words, ite_true, Bool.false_eq_true, ite_false] at hu hut
    obtain ⟨h1, h2, hd1, hd2⟩ := kids_of_decodeE hde hv
    obtain ⟨-, -, hd1', hd2'⟩ := kids_of_decodeE hdt hvt
    exact ⟨h1, h2, hd1, hd2, hd1', hd2', hfl.1, hfl.2, hflt.1, hflt.2, hu, hut⟩

set_option maxHeartbeats 4000000 in
theorem r_bin_b {k : Nat} (hk : XInfixAt codeG k) (n : Nat) (x : GoA) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts n x R ra t).Region ((goBelow n).Outcome 0 x R ra t) .bin_b := by
  xenter hk
  obtain ⟨hAt, ⟨hg, hc⟩, ty, b, ty', b', hor, hgm⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hok, hlim, ⟨hbx, hbp, htop, hde, hdt, hd, hcs⟩, hn, hrB, hrS, hrA, hsa,
    hstk, hmod, hp10, hp11⟩ := hAt
  obtain ⟨-, hb, -, hdb, -, hdb', -, hw2, -, hw2t, hu, hut⟩ := bin_kids hok hde hdt hor
  have hb32 := (kid_facts2 hok hdb).2.2
  have hb32' := (kid_facts2 hok hdb').2.2
  have hbv := unit_val hw2 hb32
  have hbv' := unit_val hw2t hb32'
  simp only [AtMem, goBelow, goC, GoCells, MachineData.noMem]
  have hsv := hsaved
  obtain ⟨h_bx, h_bp, h12, h13, h14, h15⟩ := hsaved
  rw [← h14, ← h15]
  have hAt0 : At n x t s := ⟨hsp, hsv, hdf, hkept, hal, hok, hlim, ⟨hbx, hbp, htop, hde, hdt, hd, hcs⟩, hn, hrB,
    hrS, hrA, hsa, hstk, hmod, hp10, hp11⟩
  have hr8 : RdOK s.regs.rsp.toBitVec 8 := by have := hstk.1; simpa using this
  have hdx : (s.regs.rdx.toBitVec + 1#64).toNat = s.regs.rdx.toBitVec.toNat + 1 := by
    have : s.regs.rdx.toBitVec.toNat < 65535 := by simpa [satLbr] using hd
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  xrun hk
  ·
    have hlt : s.regs.rdx.toBitVec.toNat + 1 < satLbr := by
      have h := ‹(s.regs.rdx.toBitVec + 1#64).ult 65535#64 = true›
      simp only [BitVec.ult, decide_eq_true_eq, hdx] at h
      simpa [satLbr] using h
    xcut .top
    · refine ⟨At.tail hAt0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_, hg⟩
      · show (x.st.decodeE (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat).isSome
        rw [hbv]; exact hdb
      · show (x.st.decodeE (BitVec.setWidth 64 (x.img.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0#32)).toNat).isSome
        rw [hbv']; exact hdb'
      · show (s.regs.rdx.toBitVec + 1#64).toNat < satLbr
        rw [hdx]; exact hlt
      · show (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat < n
        rw [hbv]; omega
      · rw [hgm]; simp only [goModel]; rw [hbv, hbv', hdx, decide_eq_true hlt, Bool.true_and]
    · exact arm_mem hsp h14 h15 hm
    · show 3 * (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat + 2 <
        3 * s.regs.rdi.toBitVec.toNat
      rw [hbv]; omega
  ·
    have hge : ¬ (s.regs.rdx.toBitVec.toNat + 1 < satLbr) := by
      have h := ‹(s.regs.rdx.toBitVec + 1#64).ult 65535#64 = false›
      simp only [BitVec.ult, decide_eq_false_iff_not, hdx] at h
      simpa [satLbr] using h
    xend
    refine arm_ret (by rw [hsp]) hdf hsv hp10 hp11 ?_ (arm_mem_ret hsp h14 h15 hm)
    rw [hmod, hgm, decide_eq_false hge, Bool.false_and]; rfl

omit [XHost] in
/-- A projection's index fits 64 bits (the machine's field limit, `Node.fits`). -/
theorem proj_fits {x : GoA} {h sn i e : Nat} (hok : StoreImgOK2 x.st x.img)
    (hv : x.st.viewE? h = some (.proj sn i e)) : i < 2 ^ 64 := by
  obtain ⟨ent, hent, hev⟩ := node?_eq_some (ConLecheX86.Prove.F5.Spine.node_of_viewE hv)
  have := hok.wf2.fits h ent hent
  rw [hev] at this
  simpa [Node.fits] using this

set_option maxHeartbeats 20000000 in
theorem r_proj {k : Nat} (hk : XInfixAt codeG k) (n : Nat) (x : GoA) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts n x R ra t).Region ((goBelow n).Outcome 0 x R ra t) .proj := by
  xenter hk
  obtain ⟨hAt, ⟨hg, hc⟩, sn, i, e, sn', i', e', hv, hvt⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hok, hlim, ⟨hbx, hbp, htop, hde, hdt, hd, hcs⟩, hn, hrB, hrS, hrA, hsa,
    hstk, hmod, hp10, hp11⟩ := hAt
  obtain ⟨-, hfl, -, hu, h32⟩ := live_facts2 hok hv
  obtain ⟨-, hflt, -, hut, h32t⟩ := live_facts2 hok hvt
  simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false] at hu hut
  obtain ⟨hsn, he, hde'⟩ := kids_of_decodeE hde hv
  obtain ⟨hsn', he', hdt'⟩ := kids_of_decodeE hdt hvt
  have hsn : @LT.lt Nat instLTNat sn s.regs.rdi.toBitVec.toNat := hsn
  have he : @LT.lt Nat instLTNat e s.regs.rdi.toBitVec.toNat := he
  have hsn' : @LT.lt Nat instLTNat sn' s.regs.rsi.toBitVec.toNat := hsn'
  have he' : @LT.lt Nat instLTNat e' s.regs.rsi.toBitVec.toNat := he'
  obtain ⟨hw2, hw3⟩ := u64At_pack hfl.1 (by omega) (by omega)
  obtain ⟨hw2t, hw3t⟩ := u64At_pack hflt.1 (by omega) (by omega)
  have hi6 : u64At x.img.us (s.regs.rdi.toBitVec.toNat + 6) = BitVec.ofNat 64 i := hfl.2
  have hi6t : u64At x.img.us (s.regs.rsi.toBitVec.toNat + 6) = BitVec.ofNat 64 i' := hflt.2
  have hi := proj_fits hok hv
  have hi' := proj_fits hok hvt
  have hw2n : x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 sn := hw2
  have hw2tn : x.img.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 sn' := hw2t
  have hw3n : x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32 = BitVec.ofNat 32 e := hw3
  have hw3tn : x.img.us.getD (s.regs.rsi.toBitVec.toNat + 3) 0#32 = BitVec.ofNat 32 e' := hw3t
  have hev := unit_val hw3n (by omega)
  have hev' := unit_val hw3tn (by omega)
  have hdm := dm_proj (args := x.args) (n := x.cs.length) (k := x.cs.length) hc hv hvt he
  simp only [AtMem, goBelow, goC, GoCells, MachineData.noMem]
  have hsv := hsaved
  obtain ⟨h_bx, h_bp, h12, h13, h14, h15⟩ := hsaved
  rw [← h14, ← h15]
  have hAt0 : At n x t s := ⟨hsp, hsv, hdf, hkept, hal, hok, hlim, ⟨hbx, hbp, htop, hde, hdt, hd, hcs⟩, hn, hrB,
    hrS, hrA, hsa, hstk, hmod, hp10, hp11⟩
  have hr8 : RdOK s.regs.rsp.toBitVec 8 := by have := hstk.1; simpa using this
  have hsn32 : @LT.lt Nat instLTNat sn (2 ^ 32) := by omega
  have hsn32' : @LT.lt Nat instLTNat sn' (2 ^ 32) := by omega
  xstep 3
  xstep 1
  ·
    rename_i hne
    have hF : @BEq.beq Nat _ sn sn' = false := by
      rw [beq_eq_false_iff_ne]; rintro rfl
      rw [hw2n, hw2tn] at hne; simp at hne
    xrun hk
    xend
    refine arm_ret (by rw [hsp]) hdf hsv hp10 hp11 ?_ (arm_mem_ret hsp h14 h15 hm)
    rw [hmod]; simp only [goModel]; rw [hdm, hF, Bool.false_and, Bool.false_and]; rfl
  · rename_i heq
    have hT : @BEq.beq Nat _ sn sn' = true := by
      rw [hw2n, hw2tn] at heq
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at this
      rw [beq_iff_eq]; omega
    xstep 3
    ·
      rename_i hne
      have hF : @BEq.beq Nat _ i i' = false := by
        rw [beq_eq_false_iff_ne]; rintro rfl
        rw [hi6, hi6t] at hne; simp at hne
      clear hne
      xrun hk
      xend
      refine arm_ret (by rw [hsp]) hdf hsv hp10 hp11 ?_ (arm_mem_ret hsp h14 h15 hm)
      rw [hmod]; simp only [goModel]; rw [hdm, hT, hF, Bool.true_and, Bool.false_and]; rfl
    · rename_i heq'
      have hTi : @BEq.beq Nat _ i i' = true := by
        rw [hi6, hi6t] at heq'
        have := congrArg BitVec.toNat heq'
        simp only [BitVec.toNat_ofNat] at this
        rw [beq_iff_eq]; omega
      xrun hk
      xcut .top
      · refine ⟨At.tail hAt0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_ hd ?_ ?_, hg⟩
        · show (x.st.decodeE (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat).isSome
          rw [hev]; exact hde'
        · show (x.st.decodeE (BitVec.setWidth 64 (x.img.us.getD (s.regs.rsi.toBitVec.toNat + 3) 0#32)).toNat).isSome
          rw [hev']; exact hdt'
        · show (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat < n
          rw [hev]; omega
        · simp only [goModel]; rw [hdm, hT, hTi, Bool.true_and, Bool.true_and, hev, hev']
      · exact arm_mem hsp h14 h15 hm
      · show 3 * (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat + 2 <
          3 * s.regs.rdi.toBitVec.toNat + 1
        rw [hev]; omega

end ConLecheX86.Hand.Prove.F7.DomMatch.Go
