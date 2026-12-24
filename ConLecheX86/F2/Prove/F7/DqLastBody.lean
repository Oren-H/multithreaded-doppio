import ConLecheX86.F2.Prove.F7.DqLastCuts
import ConLecheX86.F2.Prove.F7.DefeqWords
import ConLecheX86.Hand.Prove.F7.KTailNext

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Hand.Prove.F7.DefeqPair (PairImgs PairKView PairPutI)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.F2.Prove.F7.DefeqC
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.Kept.PairTwo ConLecheX86.F2.Prove.Kept.PairFar ConLecheX86.F2.Prove.Kept.PairHome
open ConLecheX86.Prove.Kept (PairImg PairCells PairOK)
open ConLecheX86.F2.Prove.F7.Defeq (setAddr KRestP kcells_pair SetAt call_area wpS_ent wpS_open1 defeq_mv probe_run probeV_res memo_main mv_closed key_lo key_hi slack_big)

namespace ConLecheX86.F2.Prove.F7.DqLast
open_if_ns ConLecheX86.Prove

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 1000000 in
theorem r_call {k : Nat} (hk : XInfixAt code k) (P : PairKView V) (n : Nat) (hdq : (defeqC V K n).Meets 0 (Kraken.Labels.label! "defeq"))
    (x : KArgs V LQ) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V K P n x R ra t).Region ((lastC V K n).Outcome 0 x R ra t) .call := by
  xenter hk
  obtain ⟨hs, hst, hdi, hsi, hdx⟩ := hpre
  obtain ⟨-, -, -, ⟨-, -, -, -, hla, hlb, -, -, -⟩, hrep, hφn, -⟩ := id hst
  xrun hk
  refine lcall V K hst (by xtgt) hdq (⟨x.a.a, x.a.b, x.a.d⟩ : HHD) hs hrep (KGeom.refl _) (Nat.le_refl _) hφn ⟨hdi, hsi, hdx, hla, hlb⟩ ?_
  intro s2 v σ2 x2 φ2 hm2 hr2 hs2 hrep2 hG2 hX2 hφ2 hpk2
  xrun hk
  xcut (.got v σ2 x2 φ2)
  case pre => exact ⟨hr2, hs2, hst, hrep2, hG2, hX2, hpk2, hφ2, hm2⟩
  case mem => exact hm

theorem last_yes {n : Nat} {x : KArgs V LQ} {σ1 : RState} (h : (K x.fe n x.e).defeq x.a.d x.a.a x.a.b x.σ = .ok (true, σ1)) :
    lastH x.e (K x.fe n x.e) x.fe x.a x.σ = .ok (true, σ1) := by
  unfold lastH; rw [RM.bind_ok h]; rfl

theorem last_no {n : Nat} {x : KArgs V LQ} {σ1 : RState} (h : (K x.fe n x.e).defeq x.a.d x.a.a x.a.b x.σ = .ok (false, σ1)) :
    lastH x.e (K x.fe n x.e) x.fe x.a x.σ = M3c.stuckIrrelHF2 x.e (K x.fe n x.e) x.fe x.a.d x.a.u x.a.v σ1 := by
  unfold lastH; rw [RM.bind_ok h]; rfl

set_option maxHeartbeats 4000000 in
theorem r_got {k : Nat} (hk : XInfixAt code k) (P : PairKView V) (n : Nat) (hsi : (armC V K M3c.stuckIrrelHF2 n).Meets 0 (Kraken.Labels.label! "stuck_irrel"))
    (x : KArgs V LQ) (R : SepProp) (ra : Int64) (t : MachineData) (v : Bool) (σ1 : RState) (x1 : KImg V) (φ1 : Nat) :
    (cuts V K P n x R ra t).Region ((lastC V K n).Outcome 0 x R ra t) (.got v σ1 x1 φ1) := by
  xenter hk
  obtain ⟨hax, hs, hst, hrep1, hG1, hX1, hpk1, hφ1, hrun⟩ := hpre
  obtain ⟨hal, h14, h15, ⟨-, -, hdx, hr8, -, -, hlu, hlv, -⟩, hrep, hφn, hφt, hlim, hacc, harea, hge⟩ := id hst
  obtain ⟨hrd, hwr⟩ := fr_acc V hst hs
  have hsl : cStackSlack = 331776 := rfl
  have hu32 : x.a.u < 2 ^ 32 := hlu.lt32 hrep.1.wf
  have hv32 : x.a.v < 2 ^ 32 := hlv.lt32 hrep.1.wf
  obtain ⟨l1, l2, l3⟩ := up_lits s.regs.rsp.toBitVec
  have h24 : x.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have e14 : s.regs.r14.toBitVec = x.S := by rw [hs.2.1.2.2.2.2.1]; exact h14
  have e15 : s.regs.r15.toBitVec = x.B := by rw [hs.2.1.2.2.2.2.2]; exact h15
  have hback : ∀ φ', LMem V x x1 φ' t (Top t (M0 t) R ra) ⊢ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((KCells V x.S x.B x1 ∗ KnotWords x.S x.lim φ' x.e ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) := fun φ' => by
    rw [frame24 h24]
    simp only [LMem, Top, M0, KnotWords, LimitCell, FuelCell, TowerCell]
    refine SepProp.entails_trans (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
      (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono_left (pointsTo64_memRegion _ _))))))) ?_
    xent
  simp only [LMem, Top, M0]
  rw [up_top hs, l1, l2, l3]
  xrun hk
  ·
    have hv : v = false := by
      have hz : BitVec.setWidth 32 s.regs.rax.toBitVec = 0#32 := by assumption
      cases v
      · rfl
      · exfalso
        rw [show s.regs.rax.toBitVec = 1#64 from BitVec.eq_of_toNat_eq hax] at hz; exact absurd hz (by decide)
    subst hv
    have ht : s.regs.rsp.toBitVec + 24#64 = t.regs.rsp.toBitVec := (up_top hs).symm
    refine ConLecheX86.Hand.Prove.F7.KTailNext.tail_exit_next V hsi x x1 σ1 φ1 (⟨x.a.u, x.a.v, x.a.d⟩ : HHD)
      (fun st h => Or.inl h) ?tmem ?trsp hs.2.1 hs.2.2.1 ?tal ?targs ?tacc (last_no V K hrun) hG1 hX1 hφ1 hpk1 rfl rfl rfl
    case tmem =>
      intro mm hmm
      show mm ⊨ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ ((KCells V x.S x.B x1 ∗ KnotWords x.S x.lim φ1 x.e ∗ memRegion x.lo ((s.regs.rsp.toBitVec + 24#64).toNat - x.lo.toNat)) ∗ R)
      rw [ht]
      refine Satisfies.mono (hback φ1) ?_
      simp only [LMem, Top, M0]
      rw [up_top hs, l1, l2, l3]
      xsep hmm
    case trsp => first | exact UInt64.toBitVec_inj.mp ht | exact Int64.toBitVec_inj.mp ht
    case tal => show (s.regs.rsp.toBitVec + 24#64).toNat % 16 = 8; rw [ht]; exact hal
    case targs =>
      refine ⟨e14, e15, ⟨?_, ?_, hdx, hlu.ext hX1, hlv.ext hX1⟩, hrep1, Nat.le_trans hφ1 hφn, Nat.le_trans hφ1 hφt, hlim, ?_⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 t.regs.r8.toBitVec)).toNat = _; rw [hr8]; exact key_lo hu32
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (t.regs.r8.toBitVec >>> 32))).toNat = _; rw [hr8]; exact key_hi hu32 hv32
      · show x.lo.toNat + 0 ≤ (s.regs.rsp.toBitVec + 24#64).toNat; rw [ht]; lia
    case tacc => exact ⟨hacc.of_geom hG1, trivial, by show StackArea x.lo (s.regs.rsp.toBitVec + 24#64); rw [ht]; exact harea⟩
  ·
    have hv : v = true := by
      have hz : (BitVec.setWidth 32 s.regs.rax.toBitVec == 0#32) = false := by assumption
      cases v
      · exfalso
        rw [show s.regs.rax.toBitVec = 0#64 from BitVec.eq_of_toNat_eq hax] at hz; exact absurd hz (by decide)
      · rfl
    subst hv
    xend
    refine ConLecheX86.F2.Prove.F7.rmC.out_ret V true σ1 x1 φ1 (by show s.regs.rsp.toBitVec + 32#64 = _; rw [hs.1]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
      hs.2.2.1 hs.2.1 hs.2.2.2 ⟨last_yes V K hrun, hax, hrep1, hG1, hX1, hφ1, hpk1⟩ ?_
    refine Satisfies.mono (SepProp.entails_trans (hback φ1) ?_) (?_ : _ ⊨ LMem V x x1 φ1 t (Top t (M0 t) R ra))
    · simp only [emp_sepConj]
      refine SepProp.entails_trans (SepProp.sepConj_mono_left (pointsTo64_memRegion _ _)) ?_
      xent
    · simp only [LMem, Top, M0]
      rw [up_top hs, l1, l2, l3]
      xsep hm

set_option maxHeartbeats 8000000 in
theorem r_body {k : Nat} {bodyF : Bool → KnotH → EnvV → Nat → Handle → Handle → RM Bool} (hk : XInfixAt code k)
    (hKd : ∀ fe f e d a b, (K fe (f + 1) e).defeq d a b = memoB fe e (fun d a b => movedHF2 fe e d a b (bodyF e (K fe f e) fe d a b)) d a b)
    (P : PairKView V) (PW : PairPutI V P) (hov : overC.Meets 64 (Kraken.Labels.label! "pm_over")) (n : Nat)
    (hbody : ∀ f, n = f + 1 → 1 ≤ f → (ConLecheX86.F2.Prove.F7.V13.armNeC V K bodyF f).Meets 0 (Kraken.Labels.label! "defeq_body"))
    (x : KArgs V LQ) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V K P n x R ra t).Region ((lastC V K n).Outcome 0 x R ra t) .body := by
  xenter hk
  obtain ⟨⟨hs, hst, ⟨hdi, hsi, hdx⟩, hr8, hrax, hφ1, hra, hrb, hcl⟩, hnone⟩ := hpre
  obtain ⟨hal, h14, h15, ⟨-, -, -, -, hla, hlb, -, -, hab⟩, hrep, hφn, hφt, hlim, hacc, harea, hge⟩ := id hst
  have hprobe := probeV_res (fe := x.fe) hnone hra hrb
  obtain ⟨hrd, hwr⟩ := fr_acc V hst hs
  obtain ⟨l1, l2, l3⟩ := up_lits s.regs.rsp.toBitVec
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  simp only [LMem, Top, M0]
  rw [up_top hs, l1, l2, l3]
  xrun hk
  obtain ⟨f, rfl⟩ : ∃ f, n = f + 1 := ⟨n - 1, by lia⟩
  refine wpS_ent ?_ (lcall V K (M := Mq V x t) (φ1 := x.φ - 1) hst (by xtgt) (hbody f rfl (by lia)) (⟨x.a.a, x.a.b, x.a.d⟩ : HHD) hs hrep (KGeom.refl _) (Nat.sub_le _ _)
    (by show x.φ - 1 ≤ min f (fuelTop - 1); lia)
    ⟨⟨hdi, hsi, hdx, hla, hlb⟩, hab⟩ ?_)
  · simp only [LMem, Top, Mq]
    rw [up_top hs, l1, l2, l3, ← hr8]
    xent
  intro s2 v σ2 x2 φ2 hb hax hs2 hrep2 hG2 hX2 hφ2 hpk2
  have hrun : (K x.fe (f + 1) x.e).defeq x.a.d x.a.a x.a.b x.σ = .ok (v, σ2.putBRaw x.e (x.a.a, x.a.b) v) :=
    (congrFun (defeq_mv V K hKd (f + 1) (asH V x) (by lia)) x.σ).trans
      (memo_main hab (by rw [probe_run, hprobe]) hra hrb hcl ((mv_closed hcl).trans hb))
  have hacc2 : KAcc V x.S x.B x2 := hacc.of_geom hG2
  have hla2 : LiveE σ2.store x.a.a := hla.ext hX2
  have hlb2 : LiveE σ2.store x.a.b := hlb.ext hX2
  have h14s : s2.regs.r14.toBitVec = x.S := by rw [hs2.2.1.2.2.2.2.1]; exact h14
  have hok2 := P.ok hrep2
  have hA : SetAt (P.pi x2.kept) x.a.a x.a.b (setAddr (P.pi x2.kept) x.a.a x.a.b) := SetAt.of_ok hok2.pair x.a.a x.a.b
  obtain ⟨⟨hSw, hHw⟩, hPw⟩ := P.acc hacc2
  rw [← h14s] at hSw
  have hSr : RdOK s2.regs.r14.toBitVec 4096 := RdOK.of_wr hSw
  have hPr : RdOK (P.pi x2.kept).base (8 * (P.pi x2.kept).ws.length) := RdOK.of_wr hPw
  have hj := hA.room
  have hw32 := hA.w32
  obtain ⟨hrd2, hwr2⟩ := fr_acc V hst hs2
  obtain ⟨m1, m2, m3⟩ := up_lits s2.regs.rsp.toBitVec
  have hnum : (P.hi x2.kept).num < 2 ^ 32 := hok2.rel.num_lt
  have hlow : (BitVec.setWidth 32 (s2.regs.rax.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat)) <<< 8))).toNat = v.toNat + 2 ^ 8 * x.e.toNat := by
    have h1 : s2.regs.rax.toBitVec = BitVec.ofNat 64 v.toNat := BitVec.eq_of_toNat_eq (by rw [hax]; cases v <;> rfl)
    rw [h1]; cases v <;> cases x.e <;> rfl
  have hgot : ∀ (k' : V.Kept) (s' : MachineData), s'.regs.rax.toBitVec.toNat = v.toNat → InL t s' → KRep V x.fe { x2 with kept := k' } (σ2.putBRaw x.e (x.a.a, x.a.b) v) → V.keptGeom x2.kept k' →
      Got V K (f + 1) x t v (σ2.putBRaw x.e (x.a.a, x.a.b) v) { x2 with kept := k' } φ2 s' := fun k' s' h0 h1 h3 h4 =>
    ⟨h0, h1, hst, h3, hG2.trans ⟨(KGeom.refl x2).1, (KGeom.refl x2).2.1, rfl, rfl, h4⟩, by rw [ConLecheX86.Link.RState.store_putBRaw]; exact hX2, by rw [ConLecheX86.Link.RState.store_putBRaw]; exact hpk2, by lia, hrun⟩
  have hslot : ∀ (x' : KImg V) (φ' : Nat), LMem V x x' φ' t (Top t (Mq V x t) R ra) ⊢ LMem V x x' φ' t (Top t (M0 t) R ra) := fun x' φ' => by
    simp only [LMem, Top]
    exact SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left (mq_m0 V x t))))
  simp only [LMem, Top, Mq]
  rw [up_top hs2, m1, m2, m3, kcells_pair V P, ← h14s]
  simp only [HCells, PairCells]
  xrun hk
  have hR : (P.pi x2.kept).base + ((PairImg.key x.a.a x.a.b * 18446744072069020081#64) >>> 27 &&& BitVec.ofNat 64 ((2 ^ (P.pi x2.kept).lg - 1) * 32)) = setAddr (P.pi x2.kept) x.a.a x.a.b := by
    unfold setAddr; rw [BitVec.mul_comm 18446744072069020081#64]
  rw [hR]; clear hR
  have had := hA.adr
  obtain ⟨sa, hsa⟩ : ∃ sa, setAddr (P.pi x2.kept) x.a.a x.a.b = sa := ⟨_, rfl⟩
  rw [hsa] at hA had ⊢
  xrun hk
  ·
    have hne : (BitVec.setWidth 32 ((P.pi x2.kept).ws.getD ((sa + 28#64 - (P.pi x2.kept).base).toNat / 8) 0#64 >>> (8 * ((sa + 28#64 - (P.pi x2.kept).base).toNat % 8))) == BitVec.ofNat 32 (P.hi x2.kept).num) = false := by assumption
    rw [hA.i28, hA.i28m] at hne
    have hne' : stamp ((P.tab x2.kept σ2).p.word ((P.tab x2.kept σ2).at x.a.a x.a.b + 3)) ≠ (P.tab x2.kept σ2).h.num := fun h => by
      have h2 := (ConLecheX86.F2.Prove.Kept.PairPut.stamp_eq _ hnum).mpr h
      have h3 : BitVec.setWidth 32 ((P.pi x2.kept).ws.getD (4 * (P.pi x2.kept).set x.a.a x.a.b + 3) 0#64 >>> (8 * 4)) = BitVec.ofNat 32 (P.hi x2.kept).num := h2
      rw [h3, beq_self_eq_true] at hne; exact Bool.noConfusion hne
    obtain ⟨k', hk1, hk2, hk3, hk4, hk5⟩ := PW.put x.e x.a.a x.a.b v hrep2 hla2 hlb2 _ (ConLecheX86.F2.Prove.Kept.PairPut.putPost_shift (tag := x.e.toNat) (r := v) hne')
    xcut (.got v (σ2.putBRaw x.e (x.a.a, x.a.b) v) { x2 with kept := k' } φ2)
    case pre => exact hgot k' _ hax (by exact hs2) hk3 hk4
    case mem =>
      rw [hA.i0, hA.i8, hA.i8m, hA.i12, hA.i12m, hA.i16, hA.i24, ConLecheX86.F2.Prove.Kept.PairPut.put_words hj, ConLecheX86.F2.Prove.Kept.PairPut.val_two hlow hnum] at hm
      refine Satisfies.mono (hslot _ φ2) ?_
      simp only [LMem, Top, Mq]
      rw [up_top hs2, m1, m2, m3, kcells_pair V P, ← h14s]
      simp only [HCells, PairCells, hk1, hk2, KRestP, hk5, PairImgs.tab, ConLecheX86.F2.Prove.Kept.PmPut.putV, PairImg.word]
      simp only [KRestP] at hm
      xsep hm
  ·
    have heq : BitVec.setWidth 32 ((P.pi x2.kept).ws.getD ((sa + 28#64 - (P.pi x2.kept).base).toNat / 8) 0#64 >>> (8 * ((sa + 28#64 - (P.pi x2.kept).base).toNat % 8))) = BitVec.ofNat 32 (P.hi x2.kept).num := by assumption
    rw [hA.i28, hA.i28m] at heq
    have heq' : stamp ((P.tab x2.kept σ2).p.word ((P.tab x2.kept σ2).at x.a.a x.a.b + 3)) = (P.tab x2.kept σ2).h.num :=
      (ConLecheX86.F2.Prove.Kept.PairPut.stamp_eq _ hnum).mp heq
    have hlen := hok2.pair.len
    have hway := hok2.ways (2 * (P.pi x2.kept).set x.a.a x.a.b + 1) (by show _ < 2 * (P.pi x2.kept).n; change (P.pi x2.kept).ws.length = 4 * (P.pi x2.kept).n at hlen; lia)
    rw [show 2 * (2 * (P.pi x2.kept).set x.a.a x.a.b + 1) + 1 = (P.tab x2.kept σ2).at x.a.a x.a.b + 3 by unfold Two.at; show _ = 4 * (P.pi x2.kept).set _ _ + 3; lia] at hway
    have hold := ConLecheX86.F2.Prove.Kept.PairPut.old_ok hway
    have hsl := slack_big
    have hrt : s2.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
      rw [hs2.1, BitVec.toNat_sub, BitVec.toNat_ofNat]; have := t.regs.rsp.toBitVec.isLt; lia
    have hareaS : StackArea x.lo s2.regs.rsp.toBitVec := by
      rw [hs2.1]; exact harea.below (n := 24) (by lia)
    refine call_area (lo := x.lo) (d := 64) (by xtgt) hov (x := ⟨P.hi x2.kept, P.sec σ2, ((x.a.a, x.a.b), x.e.toNat), v, (P.pi x2.kept).base, (P.pi x2.kept).ws, 4 * (P.pi x2.kept).set x.a.a x.a.b,
      oldWay ((P.pi x2.kept).word (4 * (P.pi x2.kept).set x.a.a x.a.b + 2)) ((P.pi x2.kept).word (4 * (P.pi x2.kept).set x.a.a x.a.b + 3))⟩)
      (F := (((s2.regs.r14.toBitVec + 600#64) ↦₆₄ BitVec.ofNat 64 (59 - (P.pi x2.kept).lg)) ∗ ((s2.regs.r14.toBitVec + 896#64) ↦₆₄ (P.pi x2.kept).base) ∗
          ((s2.regs.r14.toBitVec + 592#64) ↦₆₄ BitVec.ofNat 64 ((2 ^ (P.pi x2.kept).lg - 1) * 32))) ∗ KRestP V P s2.regs.r14.toBitVec x.B x2 ∗
          (((s2.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((s2.regs.r14.toBitVec + 64#64) ↦₆₄ BitVec.ofNat 64 φ2) ∗ ((s2.regs.r14.toBitVec + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗
          Top t (Mq V x t) R ra) (by decide) (by show _ ≤ s2.regs.rsp.toBitVec.toNat; lia) hareaS ?mem (by show s2.regs.rsp.toBitVec.toNat % 16 = 0; lia) (by exact hs2.2.2.1)
      ⟨hok2.rel, ⟨ha32, hb32, by show x.e.toNat < 256; have := x.e.toNat_le; lia⟩, rfl, ?low, hA.word, hj, hA.wrap, hold⟩ ⟨⟨hSw, hHw⟩, hPw⟩ ?ret ?ends
    case mem =>
      show _ ⊢ memRegion x.lo (s2.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ ((HCells s2.regs.r14.toBitVec (P.hi x2.kept) ∗ ((P.pi x2.kept).base ↦₆₄* (P.pi x2.kept).ws)) ∗ _)
      simp only [Top, Mq, HCells]
      rw [up_top hs2, m1, m2, m3]
      xent
    case low =>
      show (BitVec.setWidth 64 (BitVec.setWidth 32 (s2.regs.rax.toBitVec + _))).toNat % 2 ^ 32 = _
      rw [BitVec.toNat_setWidth, hlow]; unfold lowW
      show _ = v.toNat + 2 ^ 8 * x.e.toNat
      have := v.toNat_le; have := x.e.toNat_le; lia
    case ends =>
      intro ra' a' s' he hm'
      exact he.elim
    case ret =>
      intro s' hres
      obtain ⟨g1, -⟩ := hres
      refine wpS_open1 (fun y hpost => ?_)
      obtain ⟨h', ws'⟩ := y
      obtain ⟨m', hpp⟩ := ConLecheX86.F2.Prove.Kept.PairPut.putPost_over (tag := x.e.toNat) (r := v) heq' hpost
      obtain ⟨k', hk1, hk2, hk3, hk4, hk5⟩ := PW.put x.e x.a.a x.a.b v hrep2 hla2 hlb2 _ hpp
      simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64, HCells, Top, Mq] at g1 ⊢
      rw [up_top hs2, m1, m2, m3]
      xrun hk
      xcut (.got v (σ2.putBRaw x.e (x.a.a, x.a.b) v) { x2 with kept := k' } φ2)
      case pre => exact hgot k' _ (by show s'.regs.rax.toBitVec.toNat = _; rw [g1]; exact hax) (by exact ⟨hs2.1, hs2.2.1, rfl, hs2.2.2.2⟩) hk3 hk4
      case mem =>
        refine Satisfies.mono (hslot _ φ2) ?_
        simp only [LMem, Top, Mq]
        rw [up_top hs2, m1, m2, m3, kcells_pair V P, ← h14s]
        simp only [HCells, PairCells, hk1, hk2, KRestP, hk5, PairImgs.tab]
        simp only [KRestP] at hm
        xsep hm

end ConLecheX86.F2.Prove.F7.DqLast
