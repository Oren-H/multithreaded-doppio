import ConLecheX86.F2.Flush.Rehash.Probe2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env.Halves
open ConLecheX86.Prove.Cap16

namespace ConLecheX86.F2.Flush.Rehash

theorem cutAt_cutTo2 {st : Store} {P : Nat} (hwf : st.WF2)
    (hb : ∀ (q : Handle) (e : Entry), st.nodes[q]? = some e → q < P → q + e.node.units ≤ P)
    (hPt : P ≤ st.top) (hP1 : 1 ≤ P) : CutAt st P (cutTo st P) := by
  have hwf' := cutTo_wf2 hwf hb (Nat.le_trans hPt hwf.top_le) hP1
  refine ⟨hwf', ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro h hlt
    unfold cutTo
    rw [ConLecheX86.Link.restrict_nodes]
    simp [hlt]
  · intro h hge
    unfold cutTo
    rw [ConLecheX86.Link.restrict_nodes]
    simp [Nat.not_lt.mpr hge]
  · intro h hlt
    unfold cutTo
    rw [ConLecheX86.Link.restrict_resBit]
    simp [hlt]
  · intro h hge
    unfold cutTo
    rw [ConLecheX86.Link.restrict_resBit]
    simp [Nat.not_lt.mpr hge]
  · intro h hlt
    unfold cutTo
    rw [ConLecheX86.Link.restrict_declOf]
    simp [hlt]
  · intro h hge
    unfold cutTo
    rw [ConLecheX86.Link.restrict_declOf]
    simp [Nat.not_lt.mpr hge]

theorem ArenaCut2.congr {st₁ st₂ : Store} {P sb : Nat} {us us' : List (BitVec 32)}
    (h : ArenaCut2 st₁ P sb us us') (he : ∀ q : Handle, st₁.node? q = st₂.node? q) :
    ArenaCut2 st₂ P sb us us' :=
  { h with
    hdr := fun q v hv => h.hdr q v ((he q).trans hv)
    w1 := fun q v hv => h.w1 q v ((he q).trans hv)
    w3 := fun q v hv hk => h.w3 q v ((he q).trans hv) hk
    chunk := fun q v hv hvar => h.chunk q v ((he q).trans hv) hvar
    decl := fun q nm hv => h.decl q nm ((he q).trans hv)
    big := fun q n hv hn => h.big q n ((he q).trans hv) hn
    hdrHi := fun q v hv hs => h.hdrHi q v ((he q).trans hv) hs
    kids := fun q v hv hs => h.kids q v ((he q).trans hv) hs
    nodes := fun q =>
      { cache2 := fun n hv hs hlt => (h.nodes q).cache2 n ((he q).trans hv) hs hlt
        cache2lo := fun l hv hlt => (h.nodes q).cache2lo l ((he q).trans hv) hlt
        cache3 := fun nm us0 hv hlt => (h.nodes q).cache3 nm us0 ((he q).trans hv) hlt } }

theorem scanInv2_post {st st' : Store} {P sb : Nat} {img0 img : StoreImg2} {g0 g : GenImg}
    (hwf : st.WF2) (hPt : P ≤ st.top) (hP1 : 1 ≤ P) (hc : CutAt st P st')
    (hs : ScanInv2 st sb P P img0 img g0 g) :
    TablesCut2 st' img0 img g0 g ∧ ArenaCut2 st' P sb img0.us img.us ∧
      ArenaOK2 st' img.us ∧ PayloadOK2 st' img.us ∧
      img.top = img0.top ∧ img.limit = img0.limit := by
  have hcut : CutAt st P (cutTo st P) := cutAt_cutTo2 hwf hs.below hPt hP1
  have he : ∀ h : Handle, (cutTo st P).node? h = st'.node? h := by
    intro h
    rcases Nat.lt_or_ge h P with hlt | hge
    · rw [hcut.below h hlt, hc.below h hlt]
    · rw [hcut.above h hge, hc.above h hge]
  have hn : ∀ g : Handle, st'.nodes[g]? = (cutTo st P).nodes[g]? := by
    intro g
    rcases Nat.lt_or_ge g P with hlt | hge
    · rw [hc.nodes_below g hlt, hcut.nodes_below g hlt]
    · rw [hc.nodes_above g hge, hcut.nodes_above g hge]
  have hr : ∀ g : Handle, st'.nodes[g]? ≠ none → st'.resBit g = (cutTo st P).resBit g := by
    intro g hne
    have hlt : (g : Nat) < P := by
      rcases Nat.lt_or_ge g P with h1 | h2
      · exact h1
      · exact absurd (hc.nodes_above g h2) hne
    rw [hc.resBit g hlt, hcut.resBit g hlt]
  exact ⟨TablesCut2.congr hs.tables he,
          ArenaCut2.congr hs.arena he,
          ArenaOK2.congr hs.arena_ok hc.cap hn hr,
          PayloadOK2.congr hs.payload (fun g => (he g).symm),
          hs.top, hs.limit⟩

variable [XHost]

theorem cr_ret2 {x : Args2} {R : SepProp} {ra : Int64} {t st : MachineData}
    {img' : StoreImg2} {g' : GenImg}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hfacts : TablesCut2 x.st' x.img img' x.g g' ∧ ArenaCut2 x.st' x.P x.sb x.img.us img'.us ∧
      ArenaOK2 x.st' img'.us ∧ PayloadOK2 x.st' img'.us ∧
      img'.top = x.img.top ∧ img'.limit = x.img.limit)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 16) 16 ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗
        GenCells t.regs.r14.toBitVec g' ∗ TierCells t.regs.r14.toBitVec x.P x.sb) ∗ R)) :
    capRehashC2.Outcome 16 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by lia)
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono_right ?_)
  refine SepProp.sepConj_mono_left ?_
  show (StoreCells2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec img' ∗
      GenCells t.noMem.regs.r14.toBitVec g' ∗ TierCells t.noMem.regs.r14.toBitVec x.P x.sb) ⊢
    capRehashC2.post x t.noMem st.noMem
  refine SepProp.entails_trans (SepProp.pure_intro hfacts) ?_
  intro hh hp
  exact ⟨img', g', hp⟩

set_option maxHeartbeats 4000000 in
theorem r_test {k : Nat} (hk : XInfixAt code2 k) (x : Args2) (R : SepProp) (ra : Int64) (t : MachineData)
    (img : StoreImg2) (g : GenImg) (h : Nat) :
    (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.test img g h) := by
  xenter hk
  obtain ⟨⟨⟨hrsp, hsaved, hdf, hkept, hacc, hretok, hargs⟩, hrdi, hr8, hr9, hle, htiles⟩, hinv⟩ := hpre
  have hargsF := hargs
  have haccF := hacc
  obtain ⟨hok, hcut, htiled, hz, hpsb, hpt, hsb64, hP2, hlimA, hlimL, hlimP, hlimG⟩ := hargs
  obtain ⟨⟨hwS, hwB, hwA, hwL, hwP, hwV⟩, hG⟩ := hacc
  xrun hk
  · rename_i hlt
    have hlt' : h < x.P := by
      have h1 : s.regs.rdi.toBitVec.toNat < s.regs.r8.toBitVec.toNat := by
        simpa [BitVec.ult] using hlt
      lia
    xcut (Cut2.node img g h)
    · exact ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩, hinv, hlt'⟩
    · exact hm
    · exact room_lt_step dispatch_room hlt'
  · rename_i hult
    have h14 : s.regs.r14 = t.regs.r14 := hsaved.2.2.2.2.1
    have h15 : s.regs.r15 = t.regs.r15 := hsaved.2.2.2.2.2
    have hge : x.P ≤ h := by
      have h1 : ¬ (s.regs.rdi.toBitVec.toNat < s.regs.r8.toBitVec.toNat) := by
        simpa [BitVec.ult] using hult
      lia
    have hPh : h = x.P := Nat.le_antisymm hle hge
    subst hPh
    simp only [cutCells2]
    xrun hk
    xend
    rw [hrsp, h14, h15,
      show t.regs.rsp.toBitVec - 8#64 + 8#64 = t.regs.rsp.toBitVec from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show t.regs.rsp.toBitVec - 8#64 - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 16 from by
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hm
    refine cr_ret2 ?_ hdf hsaved hkept
      (scanInv2_post hok.1.wf2 (by rw [← hok.1.top]; exact hpt) (by lia) hcut hinv) ?_
    · show s.regs.rsp.toBitVec + 16#64 = t.regs.rsp.toBitVec + 8#64
      rw [hrsp]
      ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · xsep hm

set_option maxHeartbeats 4000000 in
theorem r_next {k : Nat} (hk : XInfixAt code2 k) (x : Args2) (R : SepProp) (ra : Int64) (t : MachineData)
    (img : StoreImg2) (g : GenImg) (h sz : Nat) :
    (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.next img g h sz) := by
  xenter hk
  obtain ⟨hregs, hinv, hrest, hsz1, hrsi, hlt⟩ := hpre
  obtain ⟨⟨hrsp, hsaved, hdf, hkept, hacc, hretok, hargs⟩, hrdi, hr8, hr9, hle, htiles⟩ := hregs
  have hargsF := hargs
  have haccF := hacc
  obtain ⟨hok, hcut, htiled, hz, hpsb, hpt, hsb64, hP2, hlimA, hlimL, hlimP, hlimG⟩ := hargs
  have hspan : h + sz ≤ x.P := Tiles2.le hrest
  have hcap : x.st.top ≤ x.st.cap := hok.1.wf2.top_le
  have hcap32 : x.st.cap ≤ 2 ^ 32 := hok.1.wf2.cap_le
  have htop : x.img.top = x.st.top := hok.1.top
  have hsum : h + sz < 2 ^ 64 := by lia
  xrun hk
  xcut (Cut2.test img g (h + sz))
  · refine ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, ?_, hr8, hr9, hspan, hrest⟩, hinv⟩
    have hadd : (s.regs.rsi.toBitVec + s.regs.rdi.toBitVec).toNat = h + sz := by
      simp only [BitVec.toNat_add, hrdi, hrsi]
      lia
    exact hadd
  · simp only [cutCells2, StoreCells2] at hm
    simp only [cutCells2, StoreCells2]
    first
      | exact hm
      | xsep hm
  · exact test_lt_next

end ConLecheX86.F2.Flush.Rehash
