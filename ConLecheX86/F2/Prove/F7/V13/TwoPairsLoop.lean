import ConLecheX86.F2.Prove.F7.V13.TwoPairsDown
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Prove.F7.DefeqLazy

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.DefeqC
open ConLecheX86.F2.Prove.F7.V13.DefeqLazy (IsApp InMemR InMemB FrameB lazyNeC frame_back dl_retB)

namespace ConLecheX86.F2.Prove.F7.V13.TwoPairs
open_if_ns ConLecheX86.Prove

open ConLecheX86.F2.Prove.F7.DefeqLazy (LzM)

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH) (PI : KnotH → EnvV → Nat → H → H → RM Bool) (LDS : Bool → KnotH → EnvV → Nat → H → H → RM DeltaStepH)
  (LR : Bool → KnotH → EnvV → Nat → H → H → RM LazyResH) {T : MachineState → Prop}

omit [XHost] in
theorem pws_append (a : BitVec 64) (qs ps : List (Handle × Handle)) :
    (a ↦₆₄* pws (qs ++ ps)) = ((a ↦₆₄* pws qs) ∗ ((a + BitVec.ofNat 64 (8 * qs.length)) ↦₆₄* pws ps)) := by
  induction qs generalizing a with
  | nil => rw [List.nil_append, show pws [] = [] from rfl, pointsToWords64_nil, emp_sepConj, List.length_nil, Nat.mul_zero, show a + BitVec.ofNat 64 0 = a by simp]
  | cons q qs ih =>
    rw [List.cons_append, show pws (q :: (qs ++ ps)) = pw q :: pws (qs ++ ps) from rfl, show pws (q :: qs) = pw q :: pws qs from rfl, pointsToWords64_cons, pointsToWords64_cons, ih, sepConj_assoc,
      show a + 8#64 + BitVec.ofNat 64 (8 * qs.length) = a + BitVec.ofNat 64 (8 * (q :: qs).length) by
        rw [List.length_cons, show 8 * (qs.length + 1) = 8 + 8 * qs.length by lia, BitVec.ofNat_add, BitVec.add_assoc]]

theorem area_wr {x : KArgs V HHD} {t : MachineData} {dw b0 a : BitVec 64} (hf : Fix V x t dw b0) (h1 : x.lo.toNat ≤ a.toNat) (h2 : a.toNat + 8 ≤ b0.toNat) : WrOK a 8 := by
  obtain ⟨-, -, hwA⟩ := hf.area
  have hb0 := b0.isLt
  have hbn : (b0 - 8#64).toNat = b0.toNat - 8 := by clear hwA; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [hbn] at hwA
  have h := hwA.sub (a.toNat - x.lo.toNat) 8 (by lia)
  have e : x.lo + BitVec.ofNat 64 (a.toNat - x.lo.toNat) = a := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := a.isLt; lia
  rwa [e] at h

theorem area_low {lo r r' : BitVec 64} (h : StackArea lo r) (h1 : lo.toNat ≤ r'.toNat) (h2 : r'.toNat ≤ r.toNat) : StackArea lo r' := by
  obtain ⟨-, hb, hw⟩ := h
  refine ⟨h1, by lia, ?_⟩
  have := hw.sub 0 (r'.toNat + 8 - lo.toNat) (by lia)
  rwa [show lo + BitVec.ofNat 64 0 = lo by simp] at this

omit [XHost] in
theorem goal_true {n : Nat} {x : KArgs V HHD} {σ0 σ σ' : RState} {q : Handle × Handle} {ps : List (Handle × Handle)} (h : Goal V K n x σ0 (q :: ps) σ)
    (hq : (K x.fe n x.e).defeq x.a.d q.1 q.2 σ = .ok (true, σ')) : Goal V K n x σ0 ps σ' :=
  fun v σ'' h' => h v σ'' ((prun_step_true hq).trans h')

omit [XHost] in
theorem goal_false {n : Nat} {x : KArgs V HHD} {σ0 σ σ' : RState} {q : Handle × Handle} {ps : List (Handle × Handle)} (h : Goal V K n x σ0 (q :: ps) σ)
    (hq : (K x.fe n x.e).defeq x.a.d q.1 q.2 σ = .ok (false, σ')) : Dst V K n x σ0 = M3c.stuckIrrelHF2 x.e (K x.fe n x.e) x.fe x.a.d x.a.a x.a.b σ' :=
  h false σ' (prun_step_false hq)

omit [XHost] in
theorem goal_nil {n : Nat} {x : KArgs V HHD} {σ0 σ : RState} (h : Goal V K n x σ0 [] σ) : Dst V K n x σ0 = .ok (true, σ) := h true σ (prun_nil σ)

set_option maxHeartbeats 4000000 in
theorem r_no {k : Nat} (hk : XInfixAt code k) (n : Nat) (hsi : (armC V K M3c.stuckIrrelHF2 n).Meets 0 (Kraken.Labels.label! "stuck_irrel"))
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (hT : ∀ st, (lazyNeC V K PI LDS LR n).Outcome 0 x R ra t st → T st)
    (σ0 : RState) (y0 : KImg V) (φ0 : Nat) (aw bw : BitVec 32) (dw b0 : BitVec 64) (hfix : Fix V x t dw b0) (haw : aw.toNat = x.a.a) (hbw : bw.toNat = x.a.b)
    (hM : LzM V K PI LDS LR n x x.σ = Dst V K n x σ0) (σ : RState) (y : KImg V) (φ : Nat) :
    (cuts V K n x R ra t σ0 y0 φ0 aw bw dw b0).Region T (.no σ y φ) := by
  xenter hk
  obtain ⟨N, hS⟩ := hpre
  have hb0 := b0.isLt
  have hrd := hfix.rd
  have hwr := hfix.wr
  have hbx := N.bx
  rw [← hbx] at hrd hwr
  simp only [InMemR]
  rw [← hbx]
  have ha32 : x.a.a < 2 ^ 32 := N.la.lt32 N.rep.1.wf
  have hb32 : x.a.b < 2 ^ 32 := N.lb.lt32 N.rep.1.wf
  obtain ⟨ht, he40, hal40, h48⟩ := ConLecheX86.F2.Prove.F7.DefeqLazy.up40 hfix.top hfix.al
  xrun hk
  refine ConLecheX86.Hand.Prove.F7.KTailNext.tail_exit_next V hsi x y σ φ (⟨x.a.a, x.a.b, x.a.d⟩ : HHD)
    (fun st h => Or.inl (hT st h)) ?tmem ?trsp ⟨rfl, N.bp, N.r12, N.r13, N.r14, N.r15⟩ (by first | rfl | exact N.df) ?tal ?targs
    ?tacc (hM.trans hS) N.geo N.ext N.fx N.pk rfl rfl rfl
  case tmem =>
    intro mm hmm
    refine frame_back V (bw := bw) (dw := dw) (t := t) (by rw [hbx]; exact Nat.le_trans (Nat.le_add_right _ _) hfix.lo) (by rw [hbx]; lia) ?_
    simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell] at hmm ⊢
    xsep hmm
  case trsp =>
    have e : s.regs.rbx.toBitVec + 40#64 = t.regs.rsp.toBitVec := by rw [hbx]; exact ht.symm
    first | exact UInt64.toBitVec_inj.mp e | exact Int64.toBitVec_inj.mp e
  case tal => rw [hbx]; exact hal40
  case targs =>
    refine ⟨by rw [N.r14]; exact hfix.cells.1, by rw [N.r15]; exact hfix.cells.2, ⟨ConLecheX86.F2.Prove.F7.V13.DefeqLazy.zx_cell haw, ConLecheX86.F2.Prove.F7.V13.DefeqLazy.zx_cell hbw, hfix.dep, N.la, N.lb⟩,
      N.rep, N.fn, N.ft, hfix.lim, ?_⟩
    show x.lo.toNat + 0 ≤ (s.regs.rbx.toBitVec + 40#64).toNat
    rw [hbx, he40]; have := hfix.lo; lia
  case tacc =>
    refine ⟨hfix.acc.of_geom N.geo, trivial, ?_⟩
    show StackArea x.lo (s.regs.rbx.toBitVec + 40#64)
    rw [hbx]
    exact ConLecheX86.F2.Prove.F7.DefeqLazy.area_up hfix.lo h48 hfix.area hfix.wr

set_option maxHeartbeats 4000000 in
theorem r_yes {k k1 : Nat} (hk : XInfixAt code k) (hk1 : XInfixAt ConLecheX86.F2.Prove.F7.V13.DefeqLazy.code k1) (n : Nat)
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (hT : ∀ st, (lazyNeC V K PI LDS LR n).Outcome 0 x R ra t st → T st)
    (σ0 : RState) (y0 : KImg V) (φ0 : Nat) (aw bw : BitVec 32) (dw b0 : BitVec 64) (hfix : Fix V x t dw b0)
    (hM : LzM V K PI LDS LR n x x.σ = Dst V K n x σ0) (σ : RState) (y : KImg V) (φ : Nat) :
    (cuts V K n x R ra t σ0 y0 φ0 aw bw dw b0).Region T (.yes σ y φ) := by
  xenter hk
  obtain ⟨N, hS⟩ := hpre
  have hb0 := b0.isLt
  have hrd := hfix.rd
  have hbx := N.bx
  rw [← hbx] at hrd
  simp only [InMemR]
  rw [← hbx]
  xrun hk
  xrun hk1
  xend
  first | refine hT _ ?_ | refine Or.inl (hT _ ?_)
  refine dl_retB V K PI LDS LR (b := b0) (bw := bw) (dw := dw) true σ y φ hfix.top (Nat.le_trans (Nat.le_add_right _ _) hfix.lo) ?_ (by first | rfl | exact N.df)
    ⟨rfl, N.bp, N.r12, N.r13, N.r14, N.r15⟩ N.kept (hM.trans hS) rfl N.rep N.geo N.ext N.fx N.pk ?_
  · show s.regs.rbx.toBitVec + 48#64 = b0 + 48#64
    rw [hbx]
  · rw [← hbx]
    simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell] at hm ⊢
    xsep hm

set_option maxHeartbeats 8000000 in
theorem r_loop {k : Nat} (hk : XInfixAt code k) (n : Nat) (hK : KnotMeets V K n)
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (hT : ∀ st, (lazyNeC V K PI LDS LR n).Outcome 0 x R ra t st → T st)
    (σ0 : RState) (y0 : KImg V) (φ0 : Nat) (aw bw : BitVec 32) (dw b0 : BitVec 64) (hfix : Fix V x t dw b0)
    (σ : RState) (y : KImg V) (φ : Nat) (all ps : List (Handle × Handle)) (p : BitVec 64) (pd : Nat) :
    (cuts V K n x R ra t σ0 y0 φ0 aw bw dw b0).Region T (.loop σ y φ all ps p pd) := by
  xenter hk
  obtain ⟨N, hsp, hal, hpp0, hpd, hlim, hlo, ⟨don, rfl⟩, hG, hlive⟩ := hpre
  subst hsp
  have hb0 := b0.isLt
  have hrd := hfix.rd
  have hwr := hfix.wr
  have hbx := N.bx
  have hslack : cStackSlack = 331776 := rfl
  have hroom := hfix.lim
  have hS' : s.regs.r14.toBitVec = x.S := by rw [N.r14]; exact hfix.cells.1
  have hB' : s.regs.r15.toBitVec = x.B := by rw [N.r15]; exact hfix.cells.2
  have hpp := hpp0
  rw [List.length_append] at hpp
  simp only [PMem]
  rcases ps with _ | ⟨q, ps⟩
  ·
    rw [List.length_nil, Nat.mul_zero, show b0 - BitVec.ofNat 64 0 = b0 by simp]
    subst hbx
    xrun hk
    xcut (.yes σ y φ)
    · exact ⟨N.regs rfl rfl rfl rfl rfl rfl rfl, goal_nil V K hG⟩
    · refine Satisfies.mono (PMem.back V (C := (s.regs.rbx.toBitVec + 24#64) ↦₆₄ s.regs.rbx.toBitVec) (p := s.regs.rsp.toBitVec) (pd := pd) (ps := don ++ [])
        (pointsTo64_memRegion _ _) hlo hpp0) ?_
      simp only [PMem]
      xsep hm
  ·
    have hlen : (don ++ q :: ps).length = don.length + (ps.length + 1) := by rw [List.length_append, List.length_cons]
    rw [List.length_cons] at hpp
    have hcv0 : b0 - BitVec.ofNat 64 (8 * (q :: ps).length) = b0 - BitVec.ofNat 64 (8 * (ps.length + 1)) := by rw [List.length_cons]
    have hcvn : (b0 - BitVec.ofNat 64 (8 * (ps.length + 1))).toNat = b0.toNat - 8 * (ps.length + 1) := by clear hrd hwr; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have ec : ((b0 - BitVec.ofNat 64 (8 * (don ++ q :: ps).length)) ↦₆₄* pws (don ++ q :: ps)) =
        (((b0 - BitVec.ofNat 64 (8 * (don ++ q :: ps).length)) ↦₆₄* pws don) ∗ ((b0 - BitVec.ofNat 64 (8 * (ps.length + 1))) ↦₆₄ pw q) ∗
          ((b0 - BitVec.ofNat 64 (8 * (ps.length + 1)) + 8#64) ↦₆₄* pws ps)) := by
      rw [pws_append, show pws (q :: ps) = pw q :: pws ps from rfl, pointsToWords64_cons,
        show b0 - BitVec.ofNat 64 (8 * (don ++ q :: ps).length) + BitVec.ofNat 64 (8 * don.length) = b0 - BitVec.ofNat 64 (8 * (ps.length + 1)) by
          rw [hlen]; clear hrd hwr; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    have hrq : RdOK (b0 - BitVec.ofNat 64 (8 * (ps.length + 1))) 8 := RdOK.of_wr (area_wr V hfix (by rw [hcvn]; lia) (by rw [hcvn]; lia))
    have hnx : b0 - BitVec.ofNat 64 (8 * ps.length) = b0 - BitVec.ofNat 64 (8 * (ps.length + 1)) + 8#64 := by clear hrd hwr; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hq1 : q.1 < 2 ^ 32 := (hlive q (List.mem_cons_self ..)).1.lt32 N.rep.1.wf
    have hq2 : q.2 < 2 ^ 32 := (hlive q (List.mem_cons_self ..)).2.lt32 N.rep.1.wf
    rw [ec, hcv0]
    have hne : b0 - BitVec.ofNat 64 (8 * (ps.length + 1)) ≠ b0 := fun h => by
      have := congrArg BitVec.toNat h; rw [hcvn] at this; lia
    generalize b0 - BitVec.ofNat 64 (8 * (ps.length + 1)) = cv at hrq hne hnx hcvn ec ⊢
    have hpl : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by
      have := hlim (by simp); rw [hslack] at hroom; lia
    have harea : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
      have e1 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by clear hrd hwr hrq; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e2 : (b0 - 8#64).toNat = b0.toNat - 8 := by clear hrd hwr hrq; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      exact area_low hfix.area (by rw [e1]; lia) (by rw [e1, e2]; lia)
    subst hbx
    xrun hk
    xcallK hK.defeq with (ConLecheX86.F2.Prove.F7.KArgs.next V x y σ φ (⟨q.1, q.2, x.a.d⟩ : HHD)) (frame := F1)
    case hmem =>
      simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
      xent
    case h14 => exact hS'
    case h15 => exact hB'
    case hrep => exact N.rep
    case hn => exact N.fn
    case htop => exact N.ft
    case hlo => exact hroom
    case hneed => exact hpl
    case hacc => exact hfix.acc.of_geom N.geo
    case hxacc => trivial
    case harea => exact harea
    case hal => exact hal
    case hdf => first | rfl | exact N.df
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (hT _ (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' N.r14 N.r15 N.kept (by xanyL hm'))))
    case hregs =>
      refine ⟨?_, ?_, hfix.dep, (hlive q (List.mem_cons_self ..)).1, (hlive q (List.mem_cons_self ..)).2⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (pw q))).toNat = q.1
        rw [pw_lo, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq1]; exact Nat.mod_eq_of_lt (Nat.lt_trans hq1 (by decide))
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (pw q >>> 32))).toNat = q.2
        rw [pw_hi, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq2]; exact Nat.mod_eq_of_lt (Nat.lt_trans hq2 (by decide))
    case hret =>
    intro s1 v1 σ1 y1 φ1 hq1' hres1 hrep1 hgeo1 hext1 hφ1 hpk1
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    have N1 : ∀ s' : MachineData, s'.regs.rbx = s.regs.rbx → s'.df = false → s'.regs.rbp = s.regs.rbp → s'.regs.r12 = s.regs.r12 → s'.regs.r13 = s.regs.r13 →
        s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → Now V n x t s.regs.rbx.toBitVec σ1 y1 φ1 s' := fun s' e1 e2 e3 e4 e5 e6 e7 =>
      ⟨by rw [e1], e2, Kept.intro, by rw [e3]; exact N.bp, by rw [e4]; exact N.r12, by rw [e5]; exact N.r13, by rw [e6]; exact N.r14, by rw [e7]; exact N.r15,
        Nat.le_trans hφ1 N.fn, Nat.le_trans hφ1 N.ft, Nat.le_trans hφ1 N.fx, hrep1, N.geo.trans hgeo1, N.ext.trans hext1,
        ConLecheX86.F2.Prove.F7.KPadsKept.trans N.ext hext1 N.pk hpk1, N.la.ext hext1, N.lb.ext hext1⟩
    xrun hk
    ·
      have hv : v1 = true := resB_true hres1 (by assumption)
      subst hv
      xcut (.loop σ1 y1 φ1 (don ++ q :: ps) ps s.regs.rsp.toBitVec pd)
      · exact ⟨N1 _ rfl rfl rfl rfl rfl rfl rfl, rfl, hal, hpp0, hpd, hlim, hlo, ⟨don ++ [q], by simp⟩, goal_true V K hG hq1',
          fun r hr => ⟨(hlive r (List.mem_cons_of_mem _ hr)).1.ext hext1, (hlive r (List.mem_cons_of_mem _ hr)).2.ext hext1⟩⟩
      · simp only [PMem, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [ec, hnx]
        xsep hm
      · show 2 + ps.length < 2 + (ps.length + 1); lia
    ·
      have hv : v1 = false := resB_false hres1 (by assumption)
      subst hv
      xcut (.no σ1 y1 φ1)
      · exact ⟨N1 _ rfl rfl rfl rfl rfl rfl rfl, goal_false V K hG hq1'⟩
      · refine Satisfies.mono (PMem.back V (C := (s.regs.rbx.toBitVec + 24#64) ↦₆₄ (cv + 8#64)) (p := s.regs.rsp.toBitVec) (pd := pd) (ps := don ++ q :: ps)
          (pointsTo64_memRegion _ _) hlo hpp0) ?_
        simp only [PMem, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [ec]
        xsep hm
      · show 1 < 2 + (ps.length + 1); lia

end ConLecheX86.F2.Prove.F7.V13.TwoPairs
