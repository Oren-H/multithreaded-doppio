import ConLecheX86.F2.Prove.F7.Field16.Steps
import ConLecheX86.F2.Prove.F7.ProjFieldRun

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

/-- The frame's parts cut from the stack area below `r`. -/
theorem frame40 {lo r : BitVec 64} (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 24#64) 8 ∗ (memRegion (r - 32#64) 8 ∗
      (memRegion (r - 40#64) 8 ∗ memRegion lo ((r - 40#64).toNat - lo.toNat))))) := by
  rw [below (lo := lo) (r := r) (c := r) 0 8 (d := r - 8#64) (by simp) rfl (by lia), below (lo := lo) (r := r) (c := r - 8#64) 8 8 (d := r - 16#64) rfl rfl (by lia),
    below (lo := lo) (r := r) (c := r - 16#64) 16 8 (d := r - 24#64) rfl rfl (by lia), below (lo := lo) (r := r) (c := r - 24#64) 24 8 (d := r - 32#64) rfl rfl (by lia),
    below (lo := lo) (r := r) (c := r - 32#64) 32 8 (d := r - 40#64) rfl rfl (by lia)]

/-- The stack area below `b + 40` from the frame at `b`. -/
theorem frame_back (V : KView) {x : KArgs V PA} {R : SepProp} {ra : Int64} {t : MachineData} {g : Sf V} {b : BitVec 64} {mm : DataMem}
    (hlo : x.lo.toNat ≤ b.toNat) (hb : b.toNat + 40 < 2 ^ 64) (hm : mm ⊨ MemS V x R ra t g b) :
    mm ⊨ memRegion (b + 40#64) 8 ∗ ((KCells V x.S x.B g.xi ∗ KnotWords x.S x.lim g.φ x.e ∗ emp ∗ memRegion x.lo ((b + 40#64).toNat - x.lo.toNat)) ∗ R) := by
  have e : (b + 40#64).toNat = b.toNat + 40 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [frame40 (lo := x.lo) (r := b + 40#64) (by lia), show b + 40#64 - 8#64 = b + 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show b + 40#64 - 16#64 = b + 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show b + 40#64 - 24#64 = b + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show b + 40#64 - 32#64 = b + 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show b + 40#64 - 40#64 = b by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  refine Satisfies.mono ?_ hm
  refine SepProp.entails_trans (sepConj_mono_left (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _))))))) ?_
  xent

section Regions

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)
variable {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs V PA) (ha hb : Nat) (as bs : List Handle) (R : SepProp) (ra : Int64) (t : MachineData)
include hk

set_option maxHeartbeats 4000000 in
/-- The first pair is wanted. -/
theorem r_stuck (q : Pf) (g : Sf V) :
    (cutsF V K n x ha hb as bs R ra t).Region ((fieldC V K n).Outcome 0 x R ra t) (.stuck q g) := by
  xenter hk
  obtain ⟨hA, hM⟩ := hpre
  obtain ⟨hP, hc, hfw, hbx⟩ := hA
  have hP0 := hP
  obtain ⟨hrsp, hdf, hkept, hr14, hr15, h14, h15, h12, hal, hlim, harea, hrr, hww, hlo, hφn, hφt, hφx, hrep, hacc, hG, hX, hpk⟩ := hP0
  have hc3 := hc.2.2.1
  have hfl := hfw.1
  simp only [MemS, Fr]
  xrun hk
  xcut (.ask q g 0)
  · refine ⟨⟨hP.same, hc, hfw, hbx⟩, by lia, ?_, by rw [hM]⟩
    show (BitVec.setWidth 64 (BitVec.setWidth 32 g.fw) - 1#64).toNat + 0 + 1 = as.length - q.m
    rw [BitVec.toNat_sub, ProjField.zx32, hfl, BitVec.toNat_ofNat]
    have := hc.2.2.2
    lia
  · simp only [MemS, Fr]; xsep hm
  · have := hc.2.2.2
    show 2 ^ 16 + 64 * (as.length - q.m - 0) + 32 < 2 ^ 17
    lia

set_option maxHeartbeats 4000000 in
/-- The tops are taken out; how many steps lie before the pair. -/
theorem r_ask (hla : LiveE x.σ.store x.a.a) (hlb : LiveE x.σ.store x.a.b)
    (haa : Red.appArgsAccS x.σ.store x.a.a [] = some as) (hab : Red.appArgsAccS x.σ.store x.a.b [] = some bs) (hwf : x.σ.store.WF) (q : Pf) (g : Sf V) (i : Nat) :
    (cutsF V K n x ha hb as bs R ra t).Region ((fieldC V K n).Outcome 0 x R ra t) (.ask q g i) := by
  xenter hk
  obtain ⟨hA, hi, hbp, hM⟩ := hpre
  obtain ⟨hP, hc, hfw, hbx⟩ := hA
  have hP0 := hP
  obtain ⟨hrsp, hdf, hkept, hr14, hr15, h14, h15, h12, hal, hlim, harea, hrr, hww, hlo, hφn, hφt, hφx, hrep, hacc, hG, hX, hpk⟩ := hP0
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hwf
  have hc2 := hc.2.1
  have hc4 := hc.2.2.2
  have hcx : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat = x.a.a := (ProjField.zx32 _).trans (tops_lo hbx ha32)
  have hdx : (s.regs.rbx.toBitVec >>> 32).toNat = x.a.b := tops_hi hbx ha32
  have hTa : Down V x as (q.m + i + 1 + s.regs.rbp.toBitVec.toNat) x.a.a :=
    ⟨hla, by rw [show q.m + i + 1 + s.regs.rbp.toBitVec.toNat = as.length by lia, List.take_length]; exact haa⟩
  have hTb : Down V x bs (q.m + i + 1 + s.regs.rbp.toBitVec.toNat) x.a.b :=
    ⟨hlb, by rw [show q.m + i + 1 + s.regs.rbp.toBitVec.toNat = bs.length by lia, List.take_length]; exact hab⟩
  simp only [MemS]
  xrun hk
  ·
    rename_i h1
    rw [show s.regs.rbp.toBitVec.toNat = 0 by rw [h1]; rfl] at hTa hTb
    xcut (.askat q g i x.a.a x.a.b)
    · exact ⟨⟨hP.same, hc, hfw, hbx⟩, hi, hbp, hcx, hdx, hTa, hTb, hM⟩
    · simp only [MemS]; xsep hm
    · show 2 ^ 16 + 64 * (as.length - q.m - i) + 2 < 2 ^ 16 + 64 * (as.length - q.m - i) + 32
      lia
  · rename_i h1
    have h0 : 1 ≤ s.regs.rbp.toBitVec.toNat := by
      rcases Nat.eq_zero_or_pos s.regs.rbp.toBitVec.toNat with h | h
      · rw [show s.regs.rbp.toBitVec = 0#64 from BitVec.eq_of_toNat_eq h, beq_self_eq_true] at h1
        cases h1
      · exact h
    xcut (.askw q g i s.regs.rbp.toBitVec.toNat x.a.a x.a.b)
    · exact ⟨⟨hP.same, hc, hfw, hbx⟩, hi, hbp, h0, rfl, hcx, hdx, by lia, hTa, hTb, hM⟩
    · simp only [MemS]; xsep hm
    · show 2 ^ 16 + 64 * (as.length - q.m - i) + 2 + s.regs.rbp.toBitVec.toNat < 2 ^ 16 + 64 * (as.length - q.m - i) + 32
      lia

set_option maxHeartbeats 4000000 in
/-- One step along the two spines. -/
theorem r_askw (hwf : x.σ.store.WF) (q : Pf) (g : Sf V) (j i a b : Nat) :
    (cutsF V K n x ha hb as bs R ra t).Region ((fieldC V K n).Outcome 0 x R ra t) (.askw q g j i a b) := by
  xenter hk
  obtain ⟨hA, hj, hbp, hi1, hax, hcx, hdx, hle, hDa, hDb, hM⟩ := hpre
  obtain ⟨hP, hc, hfw, hbx⟩ := hA
  have hP0 := hP
  obtain ⟨hrsp, hdf, hkept, hr14, hr15, h14, h15, h12, hal, hlim, harea, hrr, hww, hlo, hφn, hφt, hφx, hrep, hacc, hG, hX, hpk⟩ := hP0
  have hok := hrep.1
  have hcap : g.xi.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf2.cap_le
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by lia⟩
  obtain ⟨f1, a1, hDa', -, hca, hza, -⟩ := hDa.units (m := q.m + j + 1 + i) hwf (by lia) hX hok
  obtain ⟨f2, a2, hDb', -, hcb, hzb, -⟩ := hDb.units (m := q.m + j + 1 + i) hwf (by have := hc.2.1; lia) hX hok
  have hB : RdOK s.regs.r15.toBitVec (4 * g.xi.img.us.length) := by rw [h15]; exact hP.kacc.1.2.1
  have hi1 : s.regs.rcx.toBitVec.toNat + 1 < g.xi.img.us.length := by lia
  have hi2 : s.regs.rdx.toBitVec.toNat + 1 < g.xi.img.us.length := by lia
  rw [← hcx] at hza
  rw [← hdx] at hzb
  have hax1 : (s.regs.rax.toBitVec - 1#64).toNat = i := by rw [BitVec.toNat_sub, hax, BitVec.toNat_ofNat]; lia
  simp only [MemS]
  rw [kc_split, ← h15]
  xrun hk
  ·
    rename_i h1
    have hi0 : 1 ≤ i := by
      rcases Nat.eq_zero_or_pos i with rfl | h
      · rw [show s.regs.rax.toBitVec = 1#64 from BitVec.eq_of_toNat_eq hax, beq_self_eq_true] at h1
        cases h1
      · exact h
    xcut (.askw q g j i f1 f2)
    · exact ⟨⟨hP.same, hc, hfw, hbx⟩, hj, hbp, hi0, hax1, hza, hzb, by lia, hDa', hDb', hM⟩
    · simp only [MemS]; rw [kc_split, ← h15]; xsep hm
    · exact Nat.lt_succ_self _
  ·
    rename_i h1
    have hi0 : i = 0 := by
      rw [h1] at hax
      have : (1#64 : BitVec 64).toNat = 1 := rfl
      lia
    subst hi0
    xcut (.askat q g j f1 f2)
    · exact ⟨⟨hP.same, hc, hfw, hbx⟩, hj, hbp, hza, hzb, hDa', hDb', hM⟩
    · simp only [MemS]; rw [kc_split, ← h15]; xsep hm
    · exact Nat.lt_succ_of_le (Nat.le_refl _)

set_option maxHeartbeats 8000000 in
/-- The pair: passed where it is one node, else asked. -/
theorem r_askat (hdq : (defeqC V K n).Meets 0 (Kraken.Labels.label! "defeq")) (hwf : x.σ.store.WF) (q : Pf) (g : Sf V) (j a b : Nat) :
    (cutsF V K n x ha hb as bs R ra t).Region ((fieldC V K n).Outcome 0 x R ra t) (.askat q g j a b) := by
  xenter hk
  obtain ⟨hA, hj, hbp, hcx, hdx, hDa, hDb, hM⟩ := hpre
  obtain ⟨hP, hc, hfw, hbx⟩ := hA
  have hP0 := hP
  obtain ⟨hrsp, hdf, hkept, hr14, hr15, h14, h15, h12, hal, hlim, harea, hrr, hww, hlo, hφn, hφt, hφx, hrep, hacc, hG, hX, hpk⟩ := hP0
  have hok := hrep.1
  have hcap : g.xi.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf2.cap_le
  have hc2 := hc.2.1
  obtain ⟨f1, u, -, hua, hca, -, hz1, hy1, hlu, hu32⟩ := hDa.units (m := q.m + j) hwf (by lia) hX hok
  obtain ⟨f2, v, -, hvb, hcb, -, hz2, hy2, hlv, hv32⟩ := hDb.units (m := q.m + j) hwf (by lia) hX hok
  have hzl := List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp (pair_get hua hvb)).1
  rw [(List.getElem?_eq_some_iff.mp (pair_get hua hvb)).2] at hzl
  rw [hzl] at hM
  have hB : RdOK s.regs.r15.toBitVec (4 * g.xi.img.us.length) := by rw [h15]; exact hP.kacc.1.2.1
  have hi1 : s.regs.rcx.toBitVec.toNat + 2 < g.xi.img.us.length := by lia
  have hi2 : s.regs.rdx.toBitVec.toNat + 2 < g.xi.img.us.length := by lia
  rw [← hcx] at hz1 hy1
  rw [← hdx] at hz2 hy2
  simp only [MemS]
  rw [kc_split, ← h15]
  xrun hk
  ·
    rename_i h1
    have huv : u = v := by rw [← hy1, ← hy2, h1]
    subst huv
    rw [ask_eq] at hM
    xcut (.askn q g j)
    · exact ⟨⟨hP.same, hc, hfw, hbx⟩, hj, hbp, hM⟩
    · simp only [MemS]; rw [kc_split, ← h15]; xsep hm
    · show 2 ^ 16 + 64 * (as.length - q.m - j) < 2 ^ 16 + 64 * (as.length - q.m - j) + 2
      lia
  rename_i h1
  have hne : u ≠ v := by
    rintro rfl
    rw [BitVec.eq_of_toNat_eq (hy1.trans hy2.symm), beq_self_eq_true] at h1
    cases h1
  xcallK hdq with (ConLecheX86.F2.Prove.F7.KArgs.next V x g.xi g.σ g.φ (⟨u, v, x.a.d⟩ : HHD)) (frame := F1)
  case hmem =>
    simp only [KAt]
    rw [kc_split, ← h15]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨hz1, hz2, h12, hlu, hlv⟩
  case hrep => exact hrep
  case hn => exact hφn
  case htop => exact hφt
  case hlo => exact hlo
  case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; have : cStackSlack = 331776 := rfl; lia
  case hacc => exact hP.kacc
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of _ hg' hr14 hr15 hkept (by xanyL hm')))
  case hret =>
  intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hpk1
  have hrx : s1.regs.rax.toBitVec.toNat = v1.toNat := hres1
  have hP1 := hP.step hrep1 hgeo1 hext1 hφ1 hpk1
  simp only [KAt]
  xrun hk
  ·
    rename_i hz
    have hr : v1 = false := by
      cases v1 with
      | false => rfl
      | true =>
        have := congrArg BitVec.toNat hz
        rw [BitVec.toNat_setWidth, hrx] at this
        exact absurd this (by decide)
    subst hr
    xcut (.old q { g with σ := σ1, xi := x1, φ := φ1 })
    · exact ⟨hP1.same, by rw [hM]; exact ask_no hne hm1⟩
    · simp only [MemS]; xsep hm
    · show 3 < 2 ^ 16 + 64 * (as.length - q.m - j) + 2
      lia
  ·
    rename_i hz
    have hr : v1 = true := by
      cases v1 with
      | true => rfl
      | false =>
        rw [show BitVec.setWidth 32 s1.regs.rax.toBitVec = 0#32 from BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, hrx]; rfl)] at hz
        exact absurd hz (by decide)
    subst hr
    xcut (.askn q { g with σ := σ1, xi := x1, φ := φ1 } j)
    · exact ⟨⟨hP1.same, hc, hfw, hbx⟩, hj, hbp, by rw [hM]; exact ask_yes hne hm1⟩
    · simp only [MemS]; xsep hm
    · show 2 ^ 16 + 64 * (as.length - q.m - j) < 2 ^ 16 + 64 * (as.length - q.m - j) + 2
      lia

set_option maxHeartbeats 4000000 in
/-- The next pair, or all are through. -/
theorem r_askn (q : Pf) (g : Sf V) (i : Nat) :
    (cutsF V K n x ha hb as bs R ra t).Region ((fieldC V K n).Outcome 0 x R ra t) (.askn q g i) := by
  xenter hk
  obtain ⟨hA, hi, hbp, hM⟩ := hpre
  obtain ⟨hP, hc, hfw, hbx⟩ := hA
  have hP0 := hP
  obtain ⟨hrsp, hdf, hkept, hr14, hr15, h14, h15, h12, hal, hlim, harea, hrr, hww, hlo, hφn, hφt, hφx, hrep, hacc, hG, hX, hpk⟩ := hP0
  have hc2 := hc.2.1
  simp only [MemS]
  xrun hk
  ·
    rename_i h1
    rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, show (1#64 : BitVec 64).toNat = 1 from rfl] at h1
    xcut (.ask q g (i + 1))
    · refine ⟨⟨hP.same, hc, hfw, hbx⟩, by lia, ?_, hM⟩
      show (s.regs.rbp.toBitVec - 1#64).toNat + (i + 1) + 1 = as.length - q.m
      rw [BitVec.toNat_sub, show (1#64 : BitVec 64).toNat = 1 from rfl]; lia
    · simp only [MemS]; xsep hm
    · show 2 ^ 16 + 64 * (as.length - q.m - (i + 1)) + 32 < 2 ^ 16 + 64 * (as.length - q.m - i)
      lia
  ·
    rename_i h1
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, show (1#64 : BitVec 64).toNat = 1 from rfl] at h1
    rw [List.drop_eq_nil_of_le (by rw [List.length_zip, List.length_drop, List.length_drop]; lia), ask_nil] at hM
    xcut (.yes q g)
    · exact ⟨hP.same, hM⟩
    · simp only [MemS]; xsep hm
    · show 3 < 2 ^ 16 + 64 * (as.length - q.m - i)
      lia

set_option maxHeartbeats 4000000 in
theorem r_yes (q : Pf) (g : Sf V) : (cutsF V K n x ha hb as bs R ra t).Region ((fieldC V K n).Outcome 0 x R ra t) (.yes q g) := by
  xenter hk
  obtain ⟨hP, hM⟩ := hpre
  have hdf := hP.2.1
  have hkept := hP.2.2.1
  simp only [MemS]
  xrun hk
  xcut (.ret q g (some true))
  · exact ⟨hP.same, hM, rfl⟩
  · simp only [MemS]; xsep hm

set_option maxHeartbeats 4000000 in
theorem r_old (q : Pf) (g : Sf V) : (cutsF V K n x ha hb as bs R ra t).Region ((fieldC V K n).Outcome 0 x R ra t) (.old q g) := by
  xenter hk
  obtain ⟨hP, hM⟩ := hpre
  have hdf := hP.2.1
  have hkept := hP.2.2.1
  simp only [MemS]
  xrun hk
  xcut (.ret q g none)
  · exact ⟨hP.same, hM, rfl⟩
  · simp only [MemS]; xsep hm

set_option maxHeartbeats 4000000 in
/-- The frame given back. -/
theorem r_ret (q : Pf) (g : Sf V) (v : Option Bool) : (cutsF V K n x ha hb as bs R ra t).Region ((fieldC V K n).Outcome 0 x R ra t) (.ret q g v) := by
  xenter hk
  obtain ⟨hP, hM, hrax⟩ := hpre
  have hP0 := hP
  obtain ⟨hrsp, hdf, hkept, hr14, hr15, h14, h15, h12, hal, hlim, harea, hrr, hww, hlo, hφn, hφt, hφx, hrep, hacc, hG, hX, hpk⟩ := hP0
  have hsl : cStackSlack = 331776 := rfl
  simp only [MemS, Fr]
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia)
  xrun hk
  xend
  exact rmC.out_ret V v g.σ g.xi g.φ (by rw [ht]; show s.regs.rsp.toBitVec + 48#64 = _; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf ⟨rfl, rfl, rfl, rfl, hr14, hr15⟩ hkept
    ⟨hM, hrax, hrep, hG, hX, hφx, hpk⟩ (by rw [ht]; exact frame_back V (by lia) (by lia) hm)

end Regions

end ConLecheX86.F2.Prove.F7.ProjField16
