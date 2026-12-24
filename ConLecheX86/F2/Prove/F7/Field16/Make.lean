import ConLecheX86.F2.Prove.F7.Field16.Two

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.DefeqC

namespace ConLecheX86.F2.Prove.F7.ProjField16
open_if_ns ConLecheX86.Prove

open ConLecheX86.F2.Prove.F7.ProjField
open ConLecheX86.F2.Prove.F7.DefeqLazy (kc_split)

/-- The pairs' bytes are stack area again. -/
theorem give128 {lo c : BitVec 64} {ps : List (BitVec 64)} (hl : ps.length = 16) (hlo : lo.toNat ≤ c.toNat) (hc : c.toNat + 128 < 2 ^ 64) :
    ((c ↦₆₄* ps) ∗ memRegion lo (c.toNat - lo.toNat)) ⊢ memRegion lo ((c + 128#64).toNat - lo.toNat) := by
  have e : (c + 128#64).toNat = c.toNat + 128 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have h0 := below (lo := lo) (r := c + 128#64) (c := c + 128#64) 0 128 (d := c) (by simp) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by lia)
  rw [h0]
  have h1 := words_region c ps
  rw [hl] at h1
  exact sepConj_mono_left h1

/-- The frame's cells from 128 bytes below it. -/
theorem fr128 {ra : Int64} {t : MachineData} {fw c : BitVec 64} : Fr ra t fw (c + 128#64) =
    (((c + 168#64) ↦₆₄ ra.toBitVec) ∗ ((c + 160#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((c + 152#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((c + 144#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((c + 136#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((c + 128#64) ↦₆₄ fw)) := by
  unfold Fr
  rw [show c + 128#64 + 40#64 = c + 168#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show c + 128#64 + 32#64 = c + 160#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show c + 128#64 + 24#64 = c + 152#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show c + 128#64 + 16#64 = c + 144#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show c + 128#64 + 8#64 = c + 136#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

/-- The frame's cells given back at a jump: the return address stands on top. -/
theorem frame_tail (V : KView) {x : KArgs V PA} {R : SepProp} {ra : Int64} {t : MachineData} {xi : KImg V} {φ : Nat} {fw c : BitVec 64}
    (hlo : x.lo.toNat ≤ (c + 128#64).toNat) (hb : (c + 128#64).toNat + 40 < 2 ^ 64) :
    (KCells V x.S x.B xi ∗ KnotWords x.S x.lim φ x.e ∗ memRegion x.lo ((c + 128#64).toNat - x.lo.toNat) ∗ ((c + 168#64) ↦₆₄ ra.toBitVec) ∗
      ((c + 160#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((c + 152#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((c + 144#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((c + 136#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((c + 128#64) ↦₆₄ fw) ∗ R) ⊢
    ((c + 168#64) ↦₆₄ ra.toBitVec) ∗ memRegion (c + 168#64 - BitVec.ofNat 64 0) 0 ∗
      ((KCells V x.S x.B xi ∗ KnotWords x.S x.lim φ x.e ∗ emp ∗ memRegion x.lo ((c + 168#64).toNat - x.lo.toNat)) ∗ R) := by
  have e : (c + 168#64).toNat = (c + 128#64).toNat + 40 := by
    rw [show c + 168#64 = c + 128#64 + 40#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [memRegion_zero, frame40 (lo := x.lo) (r := c + 168#64) (by lia), show c + 168#64 - 8#64 = c + 160#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show c + 168#64 - 16#64 = c + 152#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show c + 168#64 - 24#64 = c + 144#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show c + 168#64 - 32#64 = c + 136#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show c + 168#64 - 40#64 = c + 128#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _)))))))))) ?_
  xent

section Regions

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)
variable {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs V PA) (ha hb : Nat) (as bs : List Handle) (R : SepProp) (ra : Int64) (t : MachineData)
include hk

set_option maxHeartbeats 8000000 in
/-- One argument behind each of the two terms. -/
theorem r_make (hat : StackArea x.lo t.regs.rsp.toBitVec) (hla : ∀ v ∈ as, LiveE x.σ.store v) (hlb : ∀ v ∈ bs, LiveE x.σ.store v) {na : Nat} (hna : na + 184 ≤ cStackSlack)
    (hma : (mkAppK V na).Meets 0 (Kraken.Labels.label! "st_mk_app")) (hwc : (whnfCoreC V K n).Meets 0 (Kraken.Labels.label! "whnf_core"))
    (hdq : (defeqC V K n).Meets 0 (Kraken.Labels.label! "defeq")) (q : Pf) (g : Sf V) (i p1 q1 : Nat) :
    (cutsF V K n x ha hb as bs R ra t).Region ((fieldC V K n).Outcome 0 x R ra t) (.make q g i p1 q1) := by
  xenter hk
  obtain ⟨hP, hw128, hr128, harea', hc, hfw, hps, hbx, hi, hbp, h13, hlp, hlq, hM⟩ := hpre
  have hP0 := hP
  obtain ⟨hrsp, hdf0, hkept0, hr14, hr15, h140, h150, h120, hal0, hlim, harea, hrr, hww, hlo, hφn, hφt, hφx, hrep, hacc, hG, hX, hpk⟩ := hP0
  have hdf : s.df = false := hdf0
  have hkept : Kept t s := hkept0
  have h14 : s.regs.r14.toBitVec = x.S := h140
  have h15 : s.regs.r15.toBitVec = x.B := h150
  have h12 : s.regs.r12.toBitVec.toNat = x.a.d := h120
  have hr14 : s.regs.r14 = t.regs.r14 := hr14
  have hr15 : s.regs.r15 = t.regs.r15 := hr15
  have hsl : cStackSlack = 331776 := rfl
  have hrsp : (s.regs.rsp.toBitVec + 128#64).toNat + 40 = t.regs.rsp.toBitVec.toNat := hrsp
  have hlim : x.lim.toNat ≤ (s.regs.rsp.toBitVec + 128#64).toNat + 40 := hlim
  have hal0 : (s.regs.rsp.toBitVec + 128#64).toNat % 16 = 0 := hal0
  have hcb := harea'.1
  have hcN : s.regs.rsp.toBitVec.toNat + 128 < 2 ^ 64 ∧ (s.regs.rsp.toBitVec + 128#64).toNat = s.regs.rsp.toBitVec.toNat + 128 := by
    have h1 := s.regs.rsp.toBitVec.isLt
    have h2 : (s.regs.rsp.toBitVec + 128#64).toNat = (s.regs.rsp.toBitVec.toNat + 128) % 2 ^ 64 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    lia
  obtain ⟨hcN, hc128⟩ := hcN
  rw [hc128] at hrsp hlim hal0
  have hlx : (as.drop q.m).length = as.length - q.m := List.length_drop
  have hly : (bs.drop q.m).length = as.length - q.m := by rw [List.length_drop, ← hc.2.1]
  have hc4 := hc.2.2.2
  have hpsl := hps.1
  obtain ⟨hpx, hpy⟩ := hps.2 i (Nat.zero_le _) (by lia)
  rw [zip_drop (by lia) (by lia)] at hM
  have hidx : (s.regs.rbx.toBitVec * 8#64).toNat / 8 = i := by
    rw [BitVec.toNat_mul, hbx, BitVec.toNat_ofNat]; lia
  have hb8 : (s.regs.rbx.toBitVec * 8#64).toNat / 8 < g.ps.length := by lia
  have hal : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hlX := live_getD hla hX (m := q.m) (i := i) (by lia)
  have hlY := live_getD hlb hX (m := q.m) (i := i) (by lia)
  have hp32 := hlp.lt32 hrep.1.wf
  have hq32 := hlq.lt32 hrep.1.wf
  simp only [Handle] at hp32 hq32
  have hFr := fr128 (ra := ra) (t := t) (fw := g.fw) (c := s.regs.rsp.toBitVec)
  simp only [MemP]
  rw [hFr]
  xrun hk
  rw [hidx]
  xcallK hma with (ConLecheX86.F2.Prove.F7.KArgs.next V x g.xi g.σ g.φ (⟨p1, (as.drop q.m).getD i 0⟩ : HH)) (frame := F1)
  case hmem =>
    simp only [KAt]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨zx hbp hp32, (ProjField.zx32 _).trans hpx, hlp, hlX⟩
  case hrep => exact hrep
  case hn => exact hφt
  case htop => exact hφt
  case hlo => exact hlo
  case hneed => show x.lo.toNat + na + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hacc => exact hP.kacc
  case hxacc => trivial
  case harea => exact harea'
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of _ hg' hr14 hr15 hkept (by xanyL hm')))
  case hret =>
  intro s1 p2 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hpk1
  obtain ⟨hr1, hl1⟩ := hres1
  have hr1' : s1.regs.rax.toBitVec.toNat = p2 := hr1
  have hP1 := hP.step hrep1 hgeo1 hext1 hφ1 hpk1 (s' := up128 s) (hdf := hdf) (hk := hkept)
  have h132 := hl1.lt32 hrep1.1.wf
  simp only [Handle] at h132
  simp only [KAt]
  xrun hk
  rw [hbx]
  xcallK hma with (ConLecheX86.F2.Prove.F7.KArgs.next V x x1 σ1 φ1 (⟨q1, (bs.drop q.m).getD i 0⟩ : HH)) (frame := F2)
  case hmem =>
    simp only [KAt]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨zx h13 hq32, (ProjField.zx32 _).trans hpy, hlq.ext hext1, hlY.ext hext1⟩
  case hrep => exact hrep1
  case hn => exact Nat.le_trans hφ1 hφt
  case htop => exact Nat.le_trans hφ1 hφt
  case hlo => exact hlo
  case hneed => show x.lo.toNat + na + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hacc => exact hP1.kacc
  case hxacc => trivial
  case harea => exact harea'
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of _ hg' hr14 hr15 hkept (by xanyL hm')))
  case hret =>
  intro s2 q2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hpk2
  obtain ⟨hr2, hl2⟩ := hres2
  have hr2' : s2.regs.rax.toBitVec.toNat = q2 := hr2
  have hP2 := hP1.step hrep2 hgeo2 hext2 hφ2 hpk2 (s' := up128 s) (hdf := hdf) (hk := hkept)
  have h232 := hl2.lt32 hrep2.1.wf
  simp only [Handle] at h232
  rw [two_cons hm1 hm2] at hM
  have hbx1 : (s.regs.rbx.toBitVec + 1#64).toNat = i + 1 := by
    rw [BitVec.toNat_add, hbx, BitVec.toNat_ofNat]; lia
  have hbx32 : (BitVec.setWidth 32 (s.regs.rbx.toBitVec + 1#64)).toNat = i + 1 := by rw [BitVec.toNat_setWidth, hbx1]; lia
  simp only [KAt]
  xrun hk
  ·
    rename_i hlt
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, hbx32, hfw.1] at hlt
    xcut (.make q { g with σ := σ2, xi := x2, φ := φ2 } (i + 1) p2 q2)
    · exact ⟨hP2.same (s' := up128 _), hw128, hr128, harea', hc, hfw, hps, hbx1, hlt, zx hr1' h132, zx hr2' h232, hl1.ext hext2, hl2, hM⟩
    · simp only [MemP]; rw [hFr]; xsep hm
    · show 2 ^ 15 + (as.length - q.m - (i + 1)) < 2 ^ 15 + (as.length - q.m - i)
      lia
  have hlt := ‹(BitVec.setWidth 32 (s.regs.rbx.toBitVec + 1#64)).ult (BitVec.setWidth 32 g.fw) = false›
  rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, hbx32, hfw.1] at hlt
  rw [List.drop_eq_nil_of_le (by rw [List.length_zip, hlx, hly]; lia : ((as.drop q.m).zip (bs.drop q.m)).length ≤ i + 1)] at hM
  have hg128 := give128 (lo := x.lo) (c := s.regs.rsp.toBitVec) (ps := g.ps) hpsl (by have := hcb; rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at this; lia) hcN
  have har2 : StackArea x.lo (s.regs.rsp.toBitVec + 128#64 - 8#64) := harea
  have hal2 : (s.regs.rsp.toBitVec + 128#64).toNat % 16 = 0 := by lia
  xcallK hwc with (ConLecheX86.F2.Prove.F7.KArgs.next V x x2 σ2 φ2 (⟨p2, false, x.a.d⟩ : HFD)) (frame := F3)
  case hmem =>
    simp only [KAt]
    refine entails_trans (?_ : _ ⊢ ((s.regs.rsp.toBitVec ↦₆₄* g.ps) ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
      (KCells V x.S x.B x2 ∗ KnotWords x.S x.lim φ2 x.e ∗ ((s.regs.rsp.toBitVec + 168#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 160#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 152#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((s.regs.rsp.toBitVec + 144#64) ↦₆₄ t.regs.r12.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 136#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((s.regs.rsp.toBitVec + 128#64) ↦₆₄ g.fw) ∗ R)) (entails_trans (sepConj_mono_left hg128) ?_)
    · xent
    · xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨zx hr1' h132, rfl, h12, hl1.ext hext2⟩
  case hrep => exact hrep2
  case hn => exact Nat.le_trans (Nat.le_trans hφ2 hφ1) hφn
  case htop => exact Nat.le_trans (Nat.le_trans hφ2 hφ1) hφt
  case hlo => exact hlo
  case hneed => show x.lo.toNat + 0 + 8 ≤ (s.regs.rsp.toBitVec + 128#64).toNat; lia
  case hacc => exact hP2.kacc
  case hxacc => trivial
  case harea => exact har2
  case hal => exact hal2
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of _ hg' hr14 hr15 hkept (by xanyL hm')))
  case hret =>
  intro s3 u σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hpk3
  obtain ⟨hr3, hl3⟩ := hres3
  have hr3' : s3.regs.rax.toBitVec.toNat = u := hr3
  have hP3 := hP2.step hrep3 hgeo3 hext3 hφ3 hpk3 (s' := up128 s) (hdf := hdf) (hk := hkept)
  have h332 := hl3.lt32 hrep3.1.wf
  simp only [Handle] at h332
  simp only [KAt]
  xrun hk
  xcallK hwc with (ConLecheX86.F2.Prove.F7.KArgs.next V x x3 σ3 φ3 (⟨q2, false, x.a.d⟩ : HFD)) (frame := F4)
  case hmem =>
    simp only [KAt]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨zx hr2' h232, rfl, h12, hl2.ext hext3⟩
  case hrep => exact hrep3
  case hn => exact Nat.le_trans (Nat.le_trans (Nat.le_trans hφ3 hφ2) hφ1) hφn
  case htop => exact Nat.le_trans (Nat.le_trans (Nat.le_trans hφ3 hφ2) hφ1) hφt
  case hlo => exact hlo
  case hneed => show x.lo.toNat + 0 + 8 ≤ (s.regs.rsp.toBitVec + 128#64).toNat; lia
  case hacc => exact hP3.kacc
  case hxacc => trivial
  case harea => exact har2
  case hal => exact hal2
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of _ hg' hr14 hr15 hkept (by xanyL hm')))
  case hret =>
  intro s4 u' σ4 x4 φ4 hm4 hres4 hrep4 hgeo4 hext4 hφ4 hpk4
  obtain ⟨hr4, hl4⟩ := hres4
  have hr4' : s4.regs.rax.toBitVec.toNat = u' := hr4
  have hP4 := hP3.step hrep4 hgeo4 hext4 hφ4 hpk4 (s' := up128 s) (hdf := hdf) (hk := hkept)
  have h432 := hl4.lt32 hrep4.1.wf
  simp only [Handle] at h432
  have e32 : ∀ {r : BitVec 64} {v : Nat}, r.toNat = v → v < 2 ^ 32 → (BitVec.setWidth 32 r).toNat = v := by
    intro r v h hv; rw [BitVec.toNat_setWidth, h]; lia
  simp only [KAt]
  xrun hk
  ·
    rename_i heq
    have e : u = u' := by
      have := congrArg BitVec.toNat heq
      rwa [e32 hr3' h332, e32 hr4' h432] at this
    subst e
    xcut (.yes q { g with σ := σ4, xi := x4, φ := φ4 })
    · exact ⟨hP4.same, by rw [hM]; exact two_nil_eq hm3 hm4⟩
    · simp only [MemS]; rw [hFr]; xsep hm
    · show 3 < 2 ^ 15 + (as.length - q.m - i)
      lia
  rename_i hne
  have hne' : u ≠ u' := by
    intro e
    rw [BitVec.eq_of_toNat_eq ((e32 hr3' h332).trans (e.trans (e32 hr4' h432).symm)), beq_self_eq_true] at hne
    exact absurd hne (by decide)
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 168#64 := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia)
  have hφ4' : φ4 ≤ g.φ := Nat.le_trans (Nat.le_trans (Nat.le_trans hφ4 hφ3) hφ2) hφ1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hφx4, -, -, hG4, hX4, hpk4'⟩ := hP4
  rw [ht] at hat
  refine ConLecheX86.F2.Prove.F7.IotaB.ISpine.exitS_tail hdq (x := ConLecheX86.F2.Prove.F7.KArgs.next V x x4 σ4 φ4 (⟨u, u', x.a.d⟩ : HHD)) (R := R) (ra := ra) (by lia) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact frame_tail V (by lia) (by lia)
  · show (s.regs.rsp.toBitVec + 168#64).toNat % 16 = 8
    rw [← ht]; lia
  · first | rfl | exact hdf
  · refine ⟨h14, h15, ⟨zx hr3' h332, zx hr4' h432, h12, hl3.ext hext4, hl4⟩, hrep4, Nat.le_trans hφ4' hφn, Nat.le_trans hφ4' hφt, hlo, ?_⟩
    show x.lo.toNat + 0 ≤ (s.regs.rsp.toBitVec + 168#64).toNat
    rw [← ht]; lia
  · exact ⟨hacc.of_geom hG4, trivial, hat⟩
  · exact hat.guard (slack := 0) (by rw [← ht]; lia)
  · intro mm st hmm hout
    refine Or.inl (out_defeq V K n x R ra t (u := u) (u' := u') ?_ ?_ ?_ ?_ hG4 hX4 hφx4 hpk4' ?_ hout)
    · rfl
    · exact ht.symm
    · exact ⟨rfl, rfl, rfl, rfl, hr14, hr15⟩
    · exact ⟨hkept.1, hkept.2.1, hkept.2.2.1, hkept.2.2.2⟩
    · intro v σ' hrun
      rw [hM]
      exact two_nil_ne hm3 hm4 hne' hrun

end Regions

end ConLecheX86.F2.Prove.F7.ProjField16
