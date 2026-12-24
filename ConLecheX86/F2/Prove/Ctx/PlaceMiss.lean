import ConLecheX86.F2.Prove.Ctx.PlaceKid
import ConLecheX86.F2.Prove.Walk.AbsGoRBin

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Link
open ConLecheX86.F2.Prove.Lvl.Nf (Proc KeepB wpS_callP afterP)

namespace ConLecheX86.F2.Prove.Ctx.Place

variable [XHost]

/-- Three words cut from the stack area. -/
theorem area24 {lo T : BitVec 64} (h : lo.toNat + 24 ≤ T.toNat) :
    memRegion lo (T.toNat - lo.toNat) = memRegion (T - 8#64) 8 ∗ memRegion (T - 16#64) 8 ∗ memRegion (T - 24#64) 8 ∗ memRegion lo ((T - 24#64).toNat - lo.toNat) := by
  rw [area16 (by lia), area8 (T := T - 16#64) (by rw [sub16 (by lia)]; lia), show T - 16#64 - 8#64 = T - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

/-- The memory in the frame, as the cuts have it. -/
theorem fr_mem {x : PlaceArgs} {y : PlaceRes} {lo : BitVec 64} {R P : SepProp} {ra : Int64} {t s : MachineData} {m : DataMem} (hsp : s.regs.rsp = t.regs.rsp)
    (h14 : s.regs.r14.toBitVec = x.S) (h15 : s.regs.r15.toBitVec = x.B) (hcx : s.regs.rcx.toBitVec = slotAd x.S x.e) (hrdi : s.regs.rdi.toBitVec.toNat = x.e)
    (hP : P ⊢ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rcx.toBitVec) ∗ ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rdi.toBitVec) ∗
      memRegion lo ((s.regs.rsp.toBitVec - 16#64).toNat - lo.toNat) ∗
      ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ CtxCells s.regs.r14.toBitVec x.top x.low x.ws ∗
        PlaceCells s.regs.r14.toBitVec x.first x.left y.ser y.sers y.tab) ∗ R)) (hm : m ⊨ P) : m ⊨ FrMem x y lo R ra t.regs.rsp.toBitVec := by
  have e : BitVec.ofNat 64 x.e = s.regs.rdi.toBitVec := by rw [← hrdi, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  unfold FrMem Cells
  rw [← hsp, ← h14, ← h15, e, h14, ← hcx, ← h14]
  exact Satisfies.mono hP hm

/-- The same, with the word behind the frame that a pushed register had. -/
theorem fr_mem1 {x : PlaceArgs} {y : PlaceRes} {lo : BitVec 64} {R P : SepProp} {ra : Int64} {t s : MachineData} {m : DataMem} {w : BitVec 64} (hsp : s.regs.rsp = t.regs.rsp)
    (h14 : s.regs.r14.toBitVec = x.S) (h15 : s.regs.r15.toBitVec = x.B) (hcx : s.regs.rcx.toBitVec = slotAd x.S x.e) (hrdi : s.regs.rdi.toBitVec.toNat = x.e)
    (hlo : lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat)
    (hP : P ⊢ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rcx.toBitVec) ∗ ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rdi.toBitVec) ∗
      ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ w) ∗ memRegion lo ((s.regs.rsp.toBitVec - 24#64).toNat - lo.toNat) ∗
      ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ CtxCells s.regs.r14.toBitVec x.top x.low x.ws ∗
        PlaceCells s.regs.r14.toBitVec x.first x.left y.ser y.sers y.tab) ∗ R)) (hm : m ⊨ P) : m ⊨ FrMem x y lo R ra t.regs.rsp.toBitVec := by
  refine fr_mem hsp h14 h15 hcx hrdi (entails_trans hP (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right ?_)))) hm
  have h := fr_close1 (lo := lo) (T := s.regs.rsp.toBitVec - 16#64) (a := w) (C := (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
    CtxCells s.regs.r14.toBitVec x.top x.low x.ws ∗ PlaceCells s.regs.r14.toBitVec x.first x.left y.ser y.sers y.tab) ∗ R) (by rw [sub16 (by lia)]; lia)
  rw [show s.regs.rsp.toBitVec - 16#64 - 8#64 = s.regs.rsp.toBitVec - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
  exact h

/-- The frame given back, for a return that says nothing. -/
theorem fr_give {x : PlaceArgs} {y : PlaceRes} {lo T : BitVec 64} {R : SepProp} {ra : Int64} {m : DataMem} (hlo : lo.toNat + 16 ≤ T.toNat) (hm : m ⊨ FrMem x y lo R ra T) :
    m ⊨ (T ↦₆₄ ra.toBitVec) ∗ (memRegion lo (T.toNat - lo.toNat) ∗ (Cells x y ∗ R)) :=
  Satisfies.mono (sepConj_mono_right (fr_close hlo)) hm

set_option maxHeartbeats 4000000 in
theorem r_miss {k : Nat} (hk : XInfixAt PlaceCode.code k) (x : PlaceArgs) (hrec : (placeBelow x.e).Meets (Kraken.Labels.label! "ctx_place"))
    (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x lo R ra t).Region (ctxPlaceP.Out x lo R ra t) .miss := by
  xenter hk
  obtain ⟨E, K, hsp, hdi, hcx, hax, hnf⟩ := hpre
  obtain ⟨v, hv⟩ := ConLecheX86.Prove.Walk.view_of_isSome E.live
  have hE := E
  obtain ⟨hok, hlive, hfv, hct, hcp, hwS, hrB, hrE, hacc, h14t, h15t, hdit, har, hneed, hhi, hroom⟩ := E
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
  simp only [Cells, PlaceArgs.res0, CtxCells, PlaceCells]
  rw [← h14, ← h15]
  xstep 3
  ·
    xrun hk
    xend
    exact out_none (y := PlaceArgs.res0 x) hE ⟨K.keep, K.r12, K.r13, K.df, K.tab⟩ (by rw [hsp]) rfl (cells_back hsp h14 h15 hm)
  ·
    have hge : s.regs.rsp.toBitVec.ult x.lim = false := by with_reducible assumption
    have hl : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
      rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, hsp] at hge; lia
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
        xcut (.last c2 0 (PlaceArgs.res0 x))
        · exact ⟨hE, ⟨⟨K.keep, K.r12, K.r13, K.df, K.tab⟩, by rw [hsp], hl⟩, trivial, trivial, hc2, k2.lt, k2.live, fun q' _ h => hp q' (Part.of_cut hok.wf k1.live hcut q') h⟩
        · refine fr_mem hsp h14 h15 hcx hrdi ?_ hm
          rw [area8 (T := s.regs.rsp.toBitVec - 16#64) (by rw [sub16 (by lia)]; lia), show s.regs.rsp.toBitVec - 16#64 - 8#64 = s.regs.rsp.toBitVec - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
          simp only [PlaceArgs.res0, CtxCells, PlaceCells]
          xent
      ·
        have hbit : (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32 &&& 256#32 == 0#32) = false := by with_reducible assumption
        obtain ⟨v1, hv1⟩ := ConLecheX86.Prove.Walk.view_of_isSome k1.live
        rw [hc1] at hbit
        have hcut := ConLecheX86.F2.Prove.Walk.AbsGo.rbin_cutF hok hv1 hbit
        refine wpS_kid (y := PlaceArgs.res0 x) (r := 32) (c := c1) (F := ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)) ∗
          ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rdi.toBitVec) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rcx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R)
          hrec hE ⟨K.keep, K.r12, K.r13, K.df, K.tab⟩ k1 hcut hc1 ?_ hl (by lia) (by lia) ?_ ?_
        · show (s.regs.rsp.toBitVec - 24#64).toNat + 32 = _
          rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
        · simp only [Cells, PlaceArgs.res0, CtxCells, PlaceCells]
          rw [← h14, ← h15]
          xent
        · intro y' s' K' hr
          simp only [Cells, CtxCells, PlaceCells]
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
              simp only [CtxCells, PlaceCells]
              xent
          · have hsg := sign_some hr
            xrun hk
            · xcut (.last c2 s'.regs.rax.toBitVec.toNat y')
              · exact ⟨hE, ⟨K2 _ rfl rfl rfl rfl rfl rfl rfl, by rw [hsp], hl⟩, rfl, hr, hc2, k2.lt, k2.live, fun q' hq' h => hp q' (hq1.mono hq') h⟩
              · refine fr_mem1 (w := BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)) hsp h14 h15 hcx hrdi (by lia) ?_ hm
                simp only [CtxCells, PlaceCells]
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
        xcut (.letV 0 (PlaceArgs.res0 x))
        · exact ⟨hE, ⟨⟨K.keep, K.r12, K.r13, K.df, K.tab⟩, by rw [hsp], hl⟩, trivial, trivial, T, vv, b, hv', Part.of_cut hok.wf kT.live hcut 0⟩
        · refine fr_mem hsp h14 h15 hcx hrdi ?_ hm
          simp only [PlaceArgs.res0, CtxCells, PlaceCells]
          xent
      ·
        have hbit : (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat 0#32 &&& 256#32 == 0#32) = false := by with_reducible assumption
        obtain ⟨v1, hv1⟩ := ConLecheX86.Prove.Walk.view_of_isSome kT.live
        rw [hc1] at hbit
        have hcut := ConLecheX86.F2.Prove.Walk.AbsGo.rbin_cutF hok hv1 hbit
        refine wpS_kid (y := PlaceArgs.res0 x) (r := 24) (c := T)
          (F := ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rdi.toBitVec) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rcx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R)
          hrec hE ⟨K.keep, K.r12, K.r13, K.df, K.tab⟩ kT hcut hc1 ?_ hl (by lia) (by lia) ?_ ?_
        · show (s.regs.rsp.toBitVec - 16#64).toNat + 24 = _
          rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
        · simp only [Cells, PlaceArgs.res0, CtxCells, PlaceCells]
          rw [← h14, ← h15]
          xent
        · intro y' s' K' hr
          simp only [Cells, CtxCells, PlaceCells]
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
              simp only [CtxCells, PlaceCells]
              xent
          · have hsg := sign_some hr
            xrun hk
            · xcut (.letV s'.regs.rax.toBitVec.toNat y')
              · exact ⟨hE, ⟨K2 _ rfl rfl rfl rfl rfl rfl rfl, by rw [hsp], hl⟩, rfl, hr, T, vv, b, hv', hq1⟩
              · refine fr_mem hsp h14 h15 hcx hrdi ?_ hm
                simp only [CtxCells, PlaceCells]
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
      xcut (.last c1 0 (PlaceArgs.res0 x))
      · exact ⟨hE, ⟨⟨K.keep, K.r12, K.r13, K.df, K.tab⟩, by rw [hsp], hl⟩, trivial, trivial, hc1, k1.lt, k1.live, fun q' _ h => hp q' h⟩
      · refine fr_mem hsp h14 h15 hcx hrdi ?_ hm
        simp only [PlaceArgs.res0, CtxCells, PlaceCells]
        xent

end ConLecheX86.F2.Prove.Ctx.Place
