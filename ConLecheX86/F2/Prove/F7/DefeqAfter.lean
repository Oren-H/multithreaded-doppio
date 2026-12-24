import ConLecheX86.F2.Prove.F7.DefeqWords
import ConLecheX86.F2.Prove.F7.DefeqMoved

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Hand.Prove.F7.DefeqPair (PairImgs PairKView PairPutI)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.F2.Prove.F7.DefeqC
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.Kept.PairTwo ConLecheX86.F2.Prove.Kept.PairFar ConLecheX86.F2.Prove.Kept.PairHome
open ConLecheX86.Prove.Kept (PairImg PairCells PairOK)

namespace ConLecheX86.F2.Prove.F7.Defeq
open_if_ns ConLecheX86.Prove

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- The middle slots with the answer `w` in its own. -/
def MidV (t : MachineData) (w : BitVec 32) : SepProp :=
  memRegion (t.regs.rsp.toBitVec - 24#64) 8 ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₃₂ w) ∗
    memRegion (t.regs.rsp.toBitVec - 12#64) 4 ∗ memRegion (t.regs.rsp.toBitVec - 8#64) 8

theorem midV_mid (t : MachineData) (w : BitVec 32) : MidV t w ⊢ FMid t :=
  sepConj_mono_right (sepConj_mono_left (slot4_region _ _))

/-- **`defeq__ret`**: the return from the frame. -/
theorem r_ret {k : Nat} {bodyF : Bool → KnotH → EnvV → Nat → Handle → Handle → RM Bool} (hk : XInfixAt ConLecheX86.F2.Prove.F7.V13.Defeq.code k) (P : PairKView V)
    (n : Nat) (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (v : Bool) (σ2 : RState) (x2 : KImg V) (φ2 : Nat) :
    (cuts V K bodyF P n x R ra t).Region ((defeqC V K n).Outcome 0 x R ra t) (.ret v σ2 x2 φ2) := by
  xenter hk
  obtain ⟨hax, ⟨hs, hst, hrep2, hG2, hX2, hpk2, hφ2⟩, hrun⟩ := hpre
  obtain ⟨hrd, hwr⟩ := fr_acc V hst hs
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := fr_lits s.regs.rsp.toBitVec
  simp only [CMem, FTop, FMid]
  rw [fr_top hs, l1, l2, l3, l4, l5, l6]
  xrun hk
  xend
  refine fret V K hst (P := P) (M := FMid t) v σ2 x2 φ2 (SepProp.entails_refl _)
    (by show s.regs.rsp.toBitVec + 48#64 = _; rw [hs.1]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hs.2.2.1 hs.2.1 hs.2.2.2 hrun hax hrep2 hG2 hX2 (by lia) hpk2 ?_
  simp only [CMem, FTop, FMid]
  rw [fr_top hs, l1, l2, l3, l4, l5, l6]
  xsep hm

set_option maxHeartbeats 4000000 in
/-- **`defeq__put`**: `pm_put`. -/
theorem r_put {k : Nat} {bodyF : Bool → KnotH → EnvV → Nat → Handle → Handle → RM Bool} (hk : XInfixAt ConLecheX86.F2.Prove.F7.V13.Defeq.code k) (P : PairKView V)
    {np : Nat} (hnp : np + 512 ≤ cStackSlack) (hpp : (pmPutK V np).Meets 0 (Kraken.Labels.label! "pm_put"))
    (n : Nat) (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (v : Bool) (σ2 : RState) (x2 : KImg V) (φ2 : Nat) :
    (cuts V K bodyF P n x R ra t).Region ((defeqC V K n).Outcome 0 x R ra t) (.put v σ2 x2 φ2) := by
  xenter hk
  obtain ⟨hax, ⟨hs, hst, hprobe, hrep2, hG2, hX2, hpk2, hφ2⟩, hrun⟩ := hpre
  obtain ⟨-, h14, h15, hla, hlb, hrep, hφn, hφt, -, hacc, -, hφ1, -, hab⟩ := id hst
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  have hka := key_lo (b := x.a.b) ha32
  have hkb := key_hi ha32 hb32
  obtain ⟨hrd, hwr⟩ := fr_acc V hst hs
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := fr_lits s.regs.rsp.toBitVec
  simp only [CMem, FTop, FMid]
  rw [fr_top hs, l1, l2, l3, l4, l5, l6]
  xrun hk
  refine wpS_ent ?_ (fcall V K (bodyF := bodyF) (P := P) (φ1 := φ2) (F := FTop V x P R ra t (MidV t (BitVec.setWidth 32 s.regs.rax.toBitVec)))
    (X := ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ PairImg.key x.a.a x.a.b) ∗ ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ setAddr (P.pi x.x.kept) x.a.a x.a.b) ∗
      MidV t (BitVec.setWidth 32 s.regs.rax.toBitVec) ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec)) hst (by xtgt) hpp (⟨x.a.a, x.a.b, v⟩ : HHB) hnp (by exact hs) hrep2 hG2 (by lia)
    (by lia) ⟨hka, hkb, zxB hax, hla.ext hX2, hlb.ext hX2⟩ (by simp only [FTop]; xent) ?_)
  · simp only [CMem, FTop, MidV]
    rw [fr_top hs, l1, l2, l3, l4, l5, l6]
    xent
  intro s3 u σ3 x3 φ3 hm3 _ hs3 hrep3 hG3 hX3 hφ3 hpk3
  have hu3 : putBM x.fe x.e x.a.a x.a.b v σ2 = .ok ((), σ3) := by cases u; exact hm3
  obtain ⟨hrd3, -⟩ := fr_acc V hst hs3
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := fr_lits s3.regs.rsp.toBitVec
  simp only [CMem, FTop, MidV]
  rw [fr_top hs3, m1, m2, m3, m4, m5, m6]
  xrun hk
  xcut (.ret v σ3 x3 φ3)
  case pre =>
    exact ⟨zxB hax, ⟨hs3, hst, hrep3, hG3, hX2.trans hX3, KPadsKept.trans hX2 hX3 hpk2 hpk3, by lia⟩, hrun σ3 hu3⟩
  case mem =>
    refine Satisfies.mono (cmem_mid V (midV_mid t (BitVec.setWidth 32 s.regs.rax.toBitVec))) ?_
    simp only [CMem, FTop, MidV]
    rw [fr_top hs3, m1, m2, m3, m4, m5, m6]
    xsep hm

set_option maxHeartbeats 8000000 in
/-- **`defeq__after`**: the lasting write. -/
theorem r_after {k : Nat} {bodyF : Bool → KnotH → EnvV → Nat → Handle → Handle → RM Bool} (hk : XInfixAt ConLecheX86.F2.Prove.F7.V13.Defeq.code k) (P : PairKView V)
    (PW : PairPutI V P) (hov : overC.Meets 64 (Kraken.Labels.label! "pm_over"))
    (n : Nat) (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (v : Bool) (σ2 : RState) (x2 : KImg V) (φ2 : Nat) :
    (cuts V K bodyF P n x R ra t).Region ((defeqC V K n).Outcome 0 x R ra t) (.after v σ2 x2 φ2) := by
  xenter hk
  obtain ⟨hax, ⟨hs, hst, hprobe, hrep2, hG2, hX2, hpk2, hφ2⟩, hrun⟩ := hpre
  obtain ⟨-, h14, h15, hla, hlb, hrep, hφn, hφt, hlim, hacc, harea, hφ1, hge, hab⟩ := id hst
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  have hacc2 : KAcc V x.S x.B x2 := hacc.of_geom hG2
  have hla2 : LiveE σ2.store x.a.a := hla.ext hX2
  have hlb2 : LiveE σ2.store x.a.b := hlb.ext hX2
  have h14s : s.regs.r14.toBitVec = x.S := by rw [hs.2.1.2.2.2.2.1]; exact h14
  have hok := P.ok hrep
  have hok2 := P.ok hrep2
  obtain ⟨hgb, hgl⟩ := PW.geom hG2.2.2.2.2
  have hA := (SetAt.of_ok hok.pair x.a.a x.a.b).later hok.pair hok2.pair hgb hgl
  change SetAt (P.pi x2.kept) _ _ (setAddr (P.pi x.x.kept) x.a.a x.a.b) at hA
  obtain ⟨⟨hSw, hHw⟩, hPw⟩ := P.acc hacc2
  rw [← h14s] at hSw
  have hSr : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hSw
  have hPr : RdOK (P.pi x2.kept).base (8 * (P.pi x2.kept).ws.length) := RdOK.of_wr hPw
  have hj := hA.room
  have hw32 := hA.w32
  have had := hA.adr
  obtain ⟨hrd, hwr⟩ := fr_acc V hst hs
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := fr_lits s.regs.rsp.toBitVec
  simp only [CMem, FTop, FMid]
  rw [fr_top hs, l1, l2, l3, l4, l5, l6, kcells_pair V P, ← h14s]
  simp only [HCells, PairCells]
  obtain ⟨sa, hsa⟩ : ∃ sa, setAddr (P.pi x.x.kept) x.a.a x.a.b = sa := ⟨_, rfl⟩
  rw [hsa] at hA had ⊢
  have hnum : (P.hi x2.kept).num < 2 ^ 32 := hok2.rel.num_lt
  have hlow : (BitVec.setWidth 32 (s.regs.rax.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat)) <<< 8))).toNat = v.toNat + 2 ^ 8 * x.e.toNat := by
    have h1 : s.regs.rax.toBitVec = BitVec.ofNat 64 v.toNat := BitVec.eq_of_toNat_eq (by rw [hax]; cases v <;> rfl)
    rw [h1]; cases v <;> cases x.e <;> rfl
  have hfr : ∀ (σ' : RState) (k' : V.Kept) (s' : MachineData), InF t s' → σ' = σ2.putBRaw x.e (x.a.a, x.a.b) v → KRep V x.fe { x2 with kept := k' } σ' → V.keptGeom x2.kept k' →
      FrA V n x t σ' { x2 with kept := k' } φ2 s' := fun σ' k' s' h1 h2 h3 h4 =>
    ⟨h1, hst, h3, hG2.trans ⟨(KGeom.refl x2).1, (KGeom.refl x2).2.1, rfl, rfl, h4⟩, by rw [h2, ConLecheX86.Link.RState.store_putBRaw]; exact hX2, by rw [h2, ConLecheX86.Link.RState.store_putBRaw]; exact hpk2, hφ2⟩
  xrun hk
  ·
    rename_i hne
    rw [hA.i28, hA.i28m] at hne
    have hne' : stamp ((P.tab x2.kept σ2).p.word ((P.tab x2.kept σ2).at x.a.a x.a.b + 3)) ≠ (P.tab x2.kept σ2).h.num := fun h => by
      have h2 := (ConLecheX86.F2.Prove.Kept.PairPut.stamp_eq _ hnum).mpr h
      have h3 : BitVec.setWidth 32 ((P.pi x2.kept).ws.getD (4 * (P.pi x2.kept).set x.a.a x.a.b + 3) 0#64 >>> (8 * 4)) = BitVec.ofNat 32 (P.hi x2.kept).num := h2
      rw [h3, beq_self_eq_true] at hne; exact Bool.noConfusion hne
    obtain ⟨k', hk1, hk2, hk3, hk4, hk5⟩ := PW.put x.e x.a.a x.a.b v hrep2 hla2 hlb2 _ (ConLecheX86.F2.Prove.Kept.PairPut.putPost_shift (tag := x.e.toNat) (r := v) hne')
    xcut (.ret v (σ2.putBRaw x.e (x.a.a, x.a.b) v) { x2 with kept := k' } φ2)
    case pre => exact ⟨hax, hfr _ _ _ hs rfl hk3 hk4, hrun⟩
    case mem =>
      rw [hA.i0, hA.i8, hA.i8m, hA.i12, hA.i12m, hA.i16, hA.i24, ConLecheX86.F2.Prove.Kept.PairPut.put_words hj, ConLecheX86.F2.Prove.Kept.PairPut.val_two hlow hnum] at hm
      simp only [CMem, FTop, FMid]
      rw [fr_top hs, l1, l2, l3, l4, l5, l6, kcells_pair V P, ← h14s, hsa]
      simp only [HCells, PairCells, hk1, hk2, KRestP, hk5, PairImgs.tab, ConLecheX86.F2.Prove.Kept.PmPut.putV, PairImg.word]
      simp only [KRestP] at hm
      xsep hm
  ·
    rename_i heq
    rw [hA.i28, hA.i28m] at heq
    have heq' : stamp ((P.tab x2.kept σ2).p.word ((P.tab x2.kept σ2).at x.a.a x.a.b + 3)) = (P.tab x2.kept σ2).h.num :=
      (ConLecheX86.F2.Prove.Kept.PairPut.stamp_eq _ hnum).mp heq
    have hlen := hok2.pair.len
    have hway := hok2.ways (2 * (P.pi x2.kept).set x.a.a x.a.b + 1) (by show _ < 2 * (P.pi x2.kept).n; change (P.pi x2.kept).ws.length = 4 * (P.pi x2.kept).n at hlen; lia)
    rw [show 2 * (2 * (P.pi x2.kept).set x.a.a x.a.b + 1) + 1 = (P.tab x2.kept σ2).at x.a.a x.a.b + 3 by unfold Two.at; show _ = 4 * (P.pi x2.kept).set _ _ + 3; lia] at hway
    have hold := ConLecheX86.F2.Prove.Kept.PairPut.old_ok hway
    have hrt : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
      rw [hs.1, BitVec.toNat_sub, BitVec.toNat_ofNat]; have := t.regs.rsp.toBitVec.isLt; have := slack_big; lia
    have hal := hst.1
    have hareaS : StackArea x.lo s.regs.rsp.toBitVec := by
      rw [hs.1]; exact harea.below (n := 40) (by have := slack_big; lia)
    refine call_area (lo := x.lo) (d := 64) (by xtgt) hov (x := ⟨P.hi x2.kept, P.sec σ2, ((x.a.a, x.a.b), x.e.toNat), v, (P.pi x2.kept).base, (P.pi x2.kept).ws, 4 * (P.pi x2.kept).set x.a.a x.a.b,
      oldWay ((P.pi x2.kept).word (4 * (P.pi x2.kept).set x.a.a x.a.b + 2)) ((P.pi x2.kept).word (4 * (P.pi x2.kept).set x.a.a x.a.b + 3))⟩)
      (F := ((((s.regs.r14.toBitVec + 600#64) ↦₆₄ BitVec.ofNat 64 (59 - (P.pi x2.kept).lg)) ∗ ((s.regs.r14.toBitVec + 896#64) ↦₆₄ (P.pi x2.kept).base) ∗
          ((s.regs.r14.toBitVec + 592#64) ↦₆₄ BitVec.ofNat 64 ((2 ^ (P.pi x2.kept).lg - 1) * 32))) ∗ KRestP V P s.regs.r14.toBitVec x.B x2 ∗
          (((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((s.regs.r14.toBitVec + 64#64) ↦₆₄ BitVec.ofNat 64 φ2) ∗ ((s.regs.r14.toBitVec + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗
          FTop V x P emp ra t (FMid t)) ∗ R) (by decide) (by have := slack_big; show _ ≤ s.regs.rsp.toBitVec.toNat; lia) hareaS ?mem (by show s.regs.rsp.toBitVec.toNat % 16 = 0; lia) (by exact hs.2.2.1)
      ⟨hok2.rel, ⟨ha32, hb32, by show x.e.toNat < 256; have := x.e.toNat_le; lia⟩, rfl, ?low, hA.word, hj, hA.wrap, hold⟩ ⟨⟨hSw, hHw⟩, hPw⟩ ?ret ?ends
    case mem =>
      show _ ⊢ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ ((HCells s.regs.r14.toBitVec (P.hi x2.kept) ∗ ((P.pi x2.kept).base ↦₆₄* (P.pi x2.kept).ws)) ∗ _)
      simp only [FTop, FMid, HCells]
      rw [fr_top hs, l1, l2, l3, l4, l5, l6, hsa]
      xent
    case low =>
      show (BitVec.setWidth 64 (BitVec.setWidth 32 (s.regs.rax.toBitVec + _))).toNat % 2 ^ 32 = _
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
      simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64, HCells, FTop, FMid] at g1 ⊢
      rw [fr_top hs, l1, l2, l3, l4, l5, l6, hsa]
      xrun hk
      xcut (.ret v (σ2.putBRaw x.e (x.a.a, x.a.b) v) { x2 with kept := k' } φ2)
      case pre => exact ⟨by show s'.regs.rax.toBitVec.toNat = _; rw [g1]; exact hax, hfr _ _ _ ⟨hs.1, hs.2.1, rfl, hs.2.2.2⟩ rfl hk3 hk4, hrun⟩
      case mem =>
        simp only [CMem, FTop, FMid]
        rw [fr_top hs, l1, l2, l3, l4, l5, l6, kcells_pair V P, ← h14s, hsa]
        simp only [HCells, PairCells, hk1, hk2, KRestP, hk5, PairImgs.tab]
        simp only [KRestP] at hm
        xsep hm

end ConLecheX86.F2.Prove.F7.Defeq
