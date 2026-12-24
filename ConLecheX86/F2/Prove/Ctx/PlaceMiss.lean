import ConLecheX86.F2.Prove.Ctx.PlaceKid
import ConLecheX86.F2.Prove.Walk.AbsGoRBin

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Link
open ConLecheX86.F2.Prove.Lvl.Nf (Proc KeepB wpS_callP afterP)

open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells)
open ConLecheX86.F2.Prove.Walk.Wn.Look (setWk)
open ConLecheX86.Hand.Kept.WkTab (WkSt WkOK WkAcc WkPlace wkOff)

namespace ConLecheX86.F2.Prove.Ctx.Place

variable [XHost]

/-- Three words cut from the stack area. -/
theorem area24 {lo T : BitVec 64} (h : lo.toNat + 24 ≤ T.toNat) :
    memRegion lo (T.toNat - lo.toNat) = memRegion (T - 8#64) 8 ∗ memRegion (T - 16#64) 8 ∗ memRegion (T - 24#64) 8 ∗ memRegion lo ((T - 24#64).toNat - lo.toNat) := by
  rw [area16 (by lia), area8 (T := T - 16#64) (by rw [sub16 (by lia)]; lia), show T - 16#64 - 8#64 = T - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

/-- The memory in the frame, as the cuts have it. -/
theorem fr_mem {x : PlaceArgs} {z : BitVec 64} {y : PlaceRes} {lo : BitVec 64} {R P : SepProp} {ra : Int64} {t s : MachineData} {m : DataMem} (hsp : s.regs.rsp = t.regs.rsp)
    (h14 : s.regs.r14.toBitVec = x.S) (h15 : s.regs.r15.toBitVec = x.B) (hcx : s.regs.rcx.toBitVec = z) (hrdi : s.regs.rdi.toBitVec.toNat = x.e)
    (hP : P ⊢ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rcx.toBitVec) ∗ ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rdi.toBitVec) ∗
      memRegion lo ((s.regs.rsp.toBitVec - 16#64).toNat - lo.toNat) ∗
      ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ CtxCells s.regs.r14.toBitVec x.top x.low x.ws ∗
        PlaceFl s.regs.r14.toBitVec x.lim x.first x.left y.ser y.sers y.tab ∗ NumCells s.regs.r14.toBitVec (setWk x.c y.w)) ∗ R)) (hm : m ⊨ P) : m ⊨ FrMem x z y lo R ra t.regs.rsp.toBitVec := by
  have e : BitVec.ofNat 64 x.e = s.regs.rdi.toBitVec := by rw [← hrdi, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  unfold FrMem Cells
  rw [← hsp, ← h14, ← h15, e, ← hcx]
  exact Satisfies.mono hP hm

/-- The same, with the word behind the frame that a pushed register had. -/
theorem fr_mem1 {x : PlaceArgs} {z : BitVec 64} {y : PlaceRes} {lo : BitVec 64} {R P : SepProp} {ra : Int64} {t s : MachineData} {m : DataMem} {w : BitVec 64} (hsp : s.regs.rsp = t.regs.rsp)
    (h14 : s.regs.r14.toBitVec = x.S) (h15 : s.regs.r15.toBitVec = x.B) (hcx : s.regs.rcx.toBitVec = z) (hrdi : s.regs.rdi.toBitVec.toNat = x.e)
    (hlo : lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat)
    (hP : P ⊢ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rcx.toBitVec) ∗ ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rdi.toBitVec) ∗
      ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ w) ∗ memRegion lo ((s.regs.rsp.toBitVec - 24#64).toNat - lo.toNat) ∗
      ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ CtxCells s.regs.r14.toBitVec x.top x.low x.ws ∗
        PlaceFl s.regs.r14.toBitVec x.lim x.first x.left y.ser y.sers y.tab ∗ NumCells s.regs.r14.toBitVec (setWk x.c y.w)) ∗ R)) (hm : m ⊨ P) : m ⊨ FrMem x z y lo R ra t.regs.rsp.toBitVec := by
  refine fr_mem hsp h14 h15 hcx hrdi (entails_trans hP (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right ?_)))) hm
  have h := fr_close1 (lo := lo) (T := s.regs.rsp.toBitVec - 16#64) (a := w) (C := (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
    CtxCells s.regs.r14.toBitVec x.top x.low x.ws ∗ PlaceFl s.regs.r14.toBitVec x.lim x.first x.left y.ser y.sers y.tab ∗ NumCells s.regs.r14.toBitVec (setWk x.c y.w)) ∗ R) (by rw [sub16 (by lia)]; lia)
  rw [show s.regs.rsp.toBitVec - 16#64 - 8#64 = s.regs.rsp.toBitVec - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
  exact h

/-- The frame given back, for a return that says nothing. -/
theorem fr_give {x : PlaceArgs} {z : BitVec 64} {y : PlaceRes} {lo T : BitVec 64} {R : SepProp} {ra : Int64} {m : DataMem} (hlo : lo.toNat + 16 ≤ T.toNat) (hm : m ⊨ FrMem x z y lo R ra T) :
    m ⊨ (T ↦₆₄ ra.toBitVec) ∗ (memRegion lo (T.toNat - lo.toNat) ∗ (Cells x y ∗ R)) :=
  Satisfies.mono (sepConj_mono_right (fr_close hlo)) hm

theorem wpS_floor {p : Program} {Q : MachineData → Prop} {T : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp} {S lim : BitVec 64} (hP : P ⊢ placeFloor S lim ∗ anyHeap)
    (h : ∀ w : BitVec 64, lim.toNat ≤ w.toNat → MemRd (fun m => (m ⊨ P) ∧ (m ⊨ ((S + 4000#64) ↦₆₄ w) ∗ anyHeap)) (S + 4000#64) .W64 w → wpS p Q T s (fun m => (m ⊨ P) ∧ (m ⊨ ((S + 4000#64) ↦₆₄ w) ∗ anyHeap))) :
    wpS p Q T s (Satisfies P) := by
  intro m hm
  obtain ⟨g, ⟨h1, h2, hd, e, h3, h4⟩, hg⟩ := Satisfies.mono hP hm
  obtain ⟨w, hw'⟩ := placeFloor_out S lim _ h3
  have hw2 : (⌜lim.toNat ≤ w.toNat⌝ ∗ ((S + 4000#64) ↦₆₄ w)).holds h1 := hw'
  rw [pure_sepConj] at hw2
  obtain ⟨hle, hw⟩ := hw2
  exact h w hle (fun m' hm' => MemRd.of_pts64 (Entails.of_eq rfl) m' hm'.2) m ⟨hm, g, ⟨h1, h2, hd, e, hw, h4⟩, hg⟩

theorem wpS_shut {p : Program} {Q : MachineData → Prop} {T : Int64 → MachineData → Prop} {s : MachineData} {A B : DataMem → Prop} (h : wpS p Q T s A) : wpS p Q T s (fun m => A m ∧ B m) :=
  fun m hm => h m hm.1

set_option maxHeartbeats 4000000 in
theorem r_miss {k kK : Nat} (hk : XInfixAt PlaceCode.code k) (hkK : XInfixAt PlaceCode.codeK kK) (x : PlaceArgs) (hrec : (placeBelow x.e).Meets (Kraken.Labels.label! "ctx_place"))
    (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) (z : BitVec 64) (y : PlaceRes) :
    (cuts x lo R ra t).Region (ctxPlaceP.Out x lo R ra t) (.miss z y) := by
  xenter hk
  obtain ⟨E, K, hsp, hdi, hcx, hz, hax, hnf⟩ := hpre
  obtain ⟨v, hv⟩ := ConLecheX86.Prove.Walk.view_of_isSome E.live
  have hE := E
  obtain ⟨hok, hlive, hfv, hct, hcp, hwS, hrB, hrE, hacc, hwacc, hnum, hpos, hsays, h24, h14t, h15t, hdit, har, hneed, hhi, hroom⟩ := E
  have h14 : s.regs.r14.toBitVec = x.S := by rw [K.keep.2.2.1]; exact h14t
  have h15 : s.regs.r15.toBitVec = x.B := by rw [K.keep.2.2.2]; exact h15t
  have hrdi : s.regs.rdi.toBitVec.toNat = x.e := by rw [hdi]; exact hdit
  obtain ⟨⟨res, hh⟩, -, hspan, he32⟩ := ConLecheX86.F2.Prove.Walk.AbsGo.node_words hok hv
  have hkind := kind_of hok hlive hfv hv (fun i T h => hnf i T (by rw [hv, h]))
  have htl : tagOf (.e v) < 256 := by cases v <;> simp only [tagOf] <;> lia
  have ht8 := tag8 hh.tag htl 8 (by decide)
  have ht11 := tag8 hh.tag htl 11 (by decide)
  have hlo : lo.toNat ≤ t.regs.rsp.toBitVec.toNat := har.1
  have hrr := (har.guard (slack := 0) (by lia)).1
  simp only [BitVec.sub_zero, Nat.zero_add] at hrr
  rw [← hsp] at hrr
  rw [← h15] at hrB
  rw [← h14] at hwS
  simp only [Cells, CtxCells, PlaceFl]
  rw [← h14, ← h15]
  have rD : RdOK (s.regs.r14.toBitVec + 4000#64) 8 := RdOK.of_wr (hwS.sub 4000 8 (by decide))
  refine wpS_floor (S := s.regs.r14.toBitVec) (lim := x.lim) (entails_trans (by xent : _ ⊢ placeFloor s.regs.r14.toBitVec x.lim ∗ _) (sepConj_mono_right (entails_anyHeap _))) fun w hwl rw4 => ?_
  xstep 3
  ·
    xcut (.low y)
    · exact ⟨hE, ⟨K.keep, K.r12, K.r13, K.df, K.tab⟩, hsp⟩
    · refine cells_mem h14 h15 ?_
      simp only [CtxCells, PlaceFl]
      exact hm.1
  ·
    have hge : s.regs.rsp.toBitVec.ult w = false := by with_reducible assumption
    have hl : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
      rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, hsp] at hge; lia
    clear hge
    refine wpS_shut ?_
    have wA : WrOK (s.regs.r14.toBitVec + 3976#64) 8 := hwS.sub 3976 8 (by decide)
    have rA := RdOK.of_wr wA
    refine wpS_spent (S := s.regs.r14.toBitVec) (by xent : _ ⊢ placeSpent s.regs.r14.toBitVec ∗ _) fun cv => ?_
    xstep 2
    ·
      xcut (.deep y)
      · exact ⟨hE, ⟨K.keep, K.r12, K.r13, K.df, K.tab⟩, hsp⟩
      · refine cells_mem h14 h15 ?_
        simp only [CtxCells, PlaceFl]
        exact Satisfies.mono (entails_trans (sepConj_mono_left (pointsTo64_memRegion _ _)) (by show placeSpent s.regs.r14.toBitVec ∗ _ ⊢ _; xent)) hm
    refine wpS_spent_in (entails_refl _) ?_
    obtain ⟨hfr, hrm⟩ := hE.frame hl
    have hspn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat := by rw [hsp]
    have hg32 := har.guard (slack := 32) hfr
    rw [← hsp] at hg32
    obtain ⟨hrd32, hwr32⟩ := hg32
    have hal : ∀ d, d < 256 → (BitVec.setWidth 8 s.regs.rax.toBitVec = BitVec.ofNat 8 d ↔ tagOf (.e v) = d) := fun d hd => by
      have e : BitVec.setWidth 8 s.regs.rax.toBitVec = BitVec.setWidth 8 (x.img.us.getD x.e 0#32) := by
        rw [hax]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; lia
      rw [e]; exact tag8 hh.tag htl d hd
    have hal8 := hal 8 (by decide)
    have hal11 := hal 11 (by decide)
    clear hal ht8 ht11 htl hh hspan
    generalize tagOf (.e v) = tg at hkind hal8 hal11
    cases hkind with
    | two ht h1 h2 hlen k1 k2 hp =>
      rename_i c1 c2
      have n8 : BitVec.setWidth 8 s.regs.rax.toBitVec ≠ 8#8 := fun h => ht.1 (hal8.mp h)
      have n11 : BitVec.setWidth 8 s.regs.rax.toBitVec ≠ 11#8 := fun h => ht.2 (hal11.mp h)
      have hj1 : s.regs.rdi.toBitVec.toNat + 1 < x.img.us.length := by lia
      have hj2 : s.regs.rdi.toBitVec.toNat + 2 < x.img.us.length := by lia
      have he32 := hE.e32
      have hc1 : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat = c1 := unit64 (by rw [hrdi]; exact h1) (Nat.lt_trans k1.lt he32)
      have hc2 : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = c2 := unit64 (by rw [hrdi]; exact h2) (Nat.lt_trans k2.lt he32)
      have hjc : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat < x.img.us.length := by rw [hc1]; have := k1.lt; lia
      rw [area24 (by lia)]
      xrun hk
      ·
        have hbit : x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32 &&& 256#32 = 0#32 := by with_reducible assumption
        obtain ⟨v1, hv1⟩ := ConLecheX86.Prove.Walk.view_of_isSome k1.live
        rw [hc1] at hbit
        have hcut := (ConLecheX86.F2.Prove.Walk.AbsGo.rbin_cut_iff hok hv1).mp hbit
        xcut (.last z c2 0 y)
        · exact ⟨hE, ⟨⟨K.keep, K.r12, K.r13, K.df, K.tab⟩, by rw [hsp], hl, hz⟩, trivial, trivial, hc2, k2.lt, k2.live, fun q' _ h => hp q' (Part.of_cut hok.wf k1.live hcut q') h⟩
        · refine fr_mem hsp h14 h15 hcx hrdi ?_ hm
          rw [area8 (T := s.regs.rsp.toBitVec - 16#64) (by rw [sub16 (by lia)]; lia), show s.regs.rsp.toBitVec - 16#64 - 8#64 = s.regs.rsp.toBitVec - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
          simp only [CtxCells, PlaceFl]
          xent
      ·
        have hbit : (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32 &&& 256#32 == 0#32) = false := by with_reducible assumption
        obtain ⟨v1, hv1⟩ := ConLecheX86.Prove.Walk.view_of_isSome k1.live
        rw [hc1] at hbit
        have hcut := ConLecheX86.F2.Prove.Walk.AbsGo.rbin_cutF hok hv1 hbit
        refine wpS_kid (y := y) (r := 32) (c := c1) (F := ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)) ∗
          ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rdi.toBitVec) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rcx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R)
          hrec hE ⟨K.keep, K.r12, K.r13, K.df, K.tab⟩ k1 hcut hc1 ?_ hl (by lia) (by lia) ?_ ?_
        · show (s.regs.rsp.toBitVec - 24#64).toNat + 32 = _
          rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
        · simp only [Cells, CtxCells, PlaceFl]
          rw [← h14, ← h15]
          xent
        · intro y' s' K' hr
          simp only [Cells, CtxCells, PlaceFl]
          rw [← h14, ← h15]
          simp only [afterP]
          have K2 : ∀ st : MachineData, st.regs.rbx = s.regs.rbx → st.regs.rbp = s.regs.rbp → st.regs.r14 = s.regs.r14 → st.regs.r15 = s.regs.r15 → st.regs.r12 = s'.regs.r12 →
              st.regs.r13 = s'.regs.r13 → st.df = false → Kp x y' t st := fun st a b c d e f g =>
            ⟨⟨a.trans K.keep.1, b.trans K.keep.2.1, c.trans K.keep.2.2.1, d.trans K.keep.2.2.2⟩, e.trans K'.r12, f.trans K'.r13, g, K'.tab⟩
          clear K' hrec
          rcases hr with hr | ⟨hr, hq1⟩
          · have hsg := sign_none hr
            xrun hk
            · rename_i h; rw [hsg] at h; cases h
            · xend
              refine out_none hE (K2 _ rfl rfl rfl rfl rfl rfl rfl) (by rw [hsp]) rfl (fr_give (by lia) (fr_mem1 (w := BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)) hsp h14 h15 hcx hrdi (by lia) ?_ hm))
              simp only [CtxCells, PlaceFl]
              xent
          · have hsg := sign_some hr
            xrun hk
            · xcut (.last z c2 s'.regs.rax.toBitVec.toNat y')
              · exact ⟨hE, ⟨K2 _ rfl rfl rfl rfl rfl rfl rfl, by rw [hsp], hl, hz⟩, rfl, hr, hc2, k2.lt, k2.live, fun q' hq' h => hp q' (hq1.mono hq') h⟩
              · refine fr_mem1 (w := BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)) hsp h14 h15 hcx hrdi (by lia) ?_ hm
                simp only [CtxCells, PlaceFl]
                xent
            · rename_i h; rw [hsg] at h; cases h
    | letE hv' =>
      obtain ⟨T, vv, b, hv'⟩ : ∃ T vv b, x.st.viewE? x.e = some (.letE T vv b) := ⟨_, _, _, hv'⟩
      obtain ⟨-, hfo, hsp', -⟩ := ConLecheX86.F2.Prove.Walk.AbsGo.node_words hok hv'
      have he32 := hE.e32
      have kT : Kid x T := ⟨Store.WF.kids_lt hok.wf (ConLecheX86.Link.node?_of_viewE hv') T (by simp [Node.kids]), (ConLecheX86.Prove.Walk.kids_letE hok.wf hv').1⟩
      have hj2 : s.regs.rdi.toBitVec.toNat + 2 < x.img.us.length := by
        have : x.e + 8 ≤ x.img.us.length := by simpa [Node.units, Node.small, Node.words] using hsp'
        lia
      have hu : x.img.us.getD (x.e + 2) 0#32 = BitVec.ofNat 32 T := unit_lo hfo.1
      have hc1 : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = T := unit64 (by rw [hrdi]; exact hu) (Nat.lt_trans kT.lt he32)
      have hjc : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat < x.img.us.length := by rw [hc1]; have := kT.lt; lia
      have t8 : BitVec.setWidth 8 s.regs.rax.toBitVec = 8#8 := hal8.mpr rfl
      rw [area16 (by lia)]
      xrun hk
      ·
        have hbit : x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat 0#32 &&& 256#32 = 0#32 := by with_reducible assumption
        obtain ⟨v1, hv1⟩ := ConLecheX86.Prove.Walk.view_of_isSome kT.live
        rw [hc1] at hbit
        have hcut := (ConLecheX86.F2.Prove.Walk.AbsGo.rbin_cut_iff hok hv1).mp hbit
        xcut (.letV z 0 y)
        · exact ⟨hE, ⟨⟨K.keep, K.r12, K.r13, K.df, K.tab⟩, by rw [hsp], hl, hz⟩, trivial, trivial, T, vv, b, hv', Part.of_cut hok.wf kT.live hcut 0⟩
        · refine fr_mem hsp h14 h15 hcx hrdi ?_ hm
          simp only [CtxCells, PlaceFl]
          xent
      ·
        have hbit : (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat 0#32 &&& 256#32 == 0#32) = false := by with_reducible assumption
        obtain ⟨v1, hv1⟩ := ConLecheX86.Prove.Walk.view_of_isSome kT.live
        rw [hc1] at hbit
        have hcut := ConLecheX86.F2.Prove.Walk.AbsGo.rbin_cutF hok hv1 hbit
        refine wpS_kid (y := y) (r := 24) (c := T)
          (F := ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rdi.toBitVec) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rcx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R)
          hrec hE ⟨K.keep, K.r12, K.r13, K.df, K.tab⟩ kT hcut hc1 ?_ hl (by lia) (by lia) ?_ ?_
        · show (s.regs.rsp.toBitVec - 16#64).toNat + 24 = _
          rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
        · simp only [Cells, CtxCells, PlaceFl]
          rw [← h14, ← h15]
          xent
        · intro y' s' K' hr
          simp only [Cells, CtxCells, PlaceFl]
          rw [← h14, ← h15]
          simp only [afterP]
          have K2 : ∀ st : MachineData, st.regs.rbx = s.regs.rbx → st.regs.rbp = s.regs.rbp → st.regs.r14 = s.regs.r14 → st.regs.r15 = s.regs.r15 → st.regs.r12 = s'.regs.r12 →
              st.regs.r13 = s'.regs.r13 → st.df = false → Kp x y' t st := fun st a b c d e f g =>
            ⟨⟨a.trans K.keep.1, b.trans K.keep.2.1, c.trans K.keep.2.2.1, d.trans K.keep.2.2.2⟩, e.trans K'.r12, f.trans K'.r13, g, K'.tab⟩
          clear K' hrec
          rcases hr with hr | ⟨hr, hq1⟩
          · have hsg := sign_none hr
            xrun hk
            · rename_i h; rw [hsg] at h; cases h
            · xend
              refine out_none hE (K2 _ rfl rfl rfl rfl rfl rfl rfl) (by rw [hsp]) rfl (fr_give (by lia) (fr_mem hsp h14 h15 hcx hrdi ?_ hm))
              simp only [CtxCells, PlaceFl]
              xent
          · have hsg := sign_some hr
            xrun hk
            · xcut (.letV z s'.regs.rax.toBitVec.toNat y')
              · exact ⟨hE, ⟨K2 _ rfl rfl rfl rfl rfl rfl rfl, by rw [hsp], hl, hz⟩, rfl, hr, T, vv, b, hv', hq1⟩
              · refine fr_mem hsp h14 h15 hcx hrdi ?_ hm
                simp only [CtxCells, PlaceFl]
                xent
            · rename_i h; rw [hsg] at h; cases h
    | proj h3 hlen k1 hp =>
      rename_i c1
      have he32 := hE.e32
      have t11 : BitVec.setWidth 8 s.regs.rax.toBitVec = 11#8 := hal11.mpr rfl
      have n8 : BitVec.setWidth 8 s.regs.rax.toBitVec ≠ 8#8 := by rw [t11]; decide
      have hj3 : s.regs.rdi.toBitVec.toNat + 3 < x.img.us.length := by lia
      have hc1 : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat = c1 := unit64 (by rw [hrdi]; exact h3) (Nat.lt_trans k1.lt he32)
      rw [area16 (by lia)]
      xrun hk
      xrun hkK
      xcut (.last z c1 0 y)
      · exact ⟨hE, ⟨⟨K.keep, K.r12, K.r13, K.df, K.tab⟩, by rw [hsp], hl, hz⟩, trivial, trivial, hc1, k1.lt, k1.live, fun q' _ h => hp q' h⟩
      · refine fr_mem hsp h14 h15 hcx hrdi ?_ hm
        simp only [CtxCells, PlaceFl]
        xent

set_option maxHeartbeats 4000000 in
theorem r_low {k kK : Nat} (hk : XInfixAt PlaceCode.code k) (hkK : XInfixAt PlaceCode.codeK kK) (x : PlaceArgs) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) (y : PlaceRes) :
    (cuts x lo R ra t).Region (ctxPlaceP.Out x lo R ra t) (.low y) := by
  xenter hk
  obtain ⟨E, K, hsp⟩ := hpre
  have h14 : s.regs.r14.toBitVec = x.S := by rw [K.keep.2.2.1]; exact E.r14
  have h15 : s.regs.r15.toBitVec = x.B := by rw [K.keep.2.2.2]; exact E.r15
  have hwS := E.wrS
  rw [← h14] at hwS
  have hrr := (E.area.guard (slack := 0) (by have := E.area.1; lia)).1
  simp only [BitVec.sub_zero, Nat.zero_add] at hrr
  rw [← hsp] at hrr
  simp only [Cells, CtxCells, PlaceFl]
  rw [← h14, ← h15]
  xrun hk
  ·
    xcut (.deep y)
    · exact ⟨E, ⟨K.keep, K.r12, K.r13, K.df, K.tab⟩, hsp⟩
    · refine cells_mem h14 h15 ?_
      simp only [CtxCells, PlaceFl]
      xsep hm
  ·
    xend
    refine out_none (y := y) E ⟨K.keep, K.r12, K.r13, K.df, K.tab⟩ (by rw [hsp]) rfl (cells_back hsp h14 h15 ?_)
    simp only [CtxCells, PlaceFl]
    xsep hm

set_option maxHeartbeats 4000000 in
theorem r_deep {k kK : Nat} (hk : XInfixAt PlaceCode.code k) (hkK : XInfixAt PlaceCode.codeK kK) (x : PlaceArgs) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) (y : PlaceRes) :
    (cuts x lo R ra t).Region (ctxPlaceP.Out x lo R ra t) (.deep y) := by
  xenter hk
  obtain ⟨E, K, hsp⟩ := hpre
  have h14 : s.regs.r14.toBitVec = x.S := by rw [K.keep.2.2.1]; exact E.r14
  have h15 : s.regs.r15.toBitVec = x.B := by rw [K.keep.2.2.2]; exact E.r15
  have hwS := E.wrS
  rw [← h14] at hwS
  have hrr := (E.area.guard (slack := 0) (by have := E.area.1; lia)).1
  simp only [BitVec.sub_zero, Nat.zero_add] at hrr
  rw [← hsp] at hrr
  have hT : Tabs x { y with w := { y.w with took := 1#64, ents := 4294967295#32 } } := ⟨K.tab.tab, K.tab.ok.hint _ _ _ K.tab.ok.nlen _ _ _ _, K.tab.inv, K.tab.mark⟩
  simp only [Cells, CtxCells, PlaceFl, NumCells, setWk, ConLecheX86.Hand.Kept.WkTab.WkCells, ConLecheX86.Hand.Kept.WkTab.wkHints]
  rw [← h14, ← h15]
  xrun hk
  xend
  refine out_none (y := { y with w := { y.w with took := 1#64, ents := 4294967295#32 } }) E ⟨K.keep, K.r12, K.r13, K.df, hT⟩ (by rw [hsp]) rfl (cells_back hsp h14 h15 ?_)
  simp only [CtxCells, PlaceFl, NumCells, setWk, ConLecheX86.Hand.Kept.WkTab.WkCells, ConLecheX86.Hand.Kept.WkTab.wkHints]
  xsep hm

end ConLecheX86.F2.Prove.Ctx.Place
