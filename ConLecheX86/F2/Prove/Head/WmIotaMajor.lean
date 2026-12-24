import ConLecheX86.F2.Prove.Head.WmIotaFacts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F7.IotaB (IsName)

namespace ConLecheX86.F2.Prove.F7.WmIota

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7.IotaRec (rulesOff)

theorem meas_v {h : Nat} (hh : h < 2 ^ 32) : 2 ^ 66 + h < 2 ^ 67 + 1 := by omega

section Regions

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- The arguments of the call of `prepare_major`. -/
def mta (x : A W) : MTA :=
  { R := x.a.R, base := x.a.base, m := x.a.m, d := x.a.d, c := x.a.c, cv := x.a.cv, mI := x.a.mI, rP := x.a.rP, isK := x.a.isK, rules := x.a.rules,
    en := x.x.env }

set_option maxHeartbeats 8000000 in
/-- `wm_iota__slow`: `prepare_major` on the raw major. -/
theorem r_slow {k : Nat} (hk : XInfixAt code k) (n : Nat) (hpm : (prepareMajorC W K n).Meets 0 (Kraken.Labels.label! "prepare_major"))
    (x : A W) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts W K n x R ra t).Region ((wmIotaC W K n).Outcome 0 x R ra t) .slow := by
  xenter hk
  obtain ⟨h0, hf, h13, hps⟩ := hpre
  have hb := t_of_s hf.hsp
  obtain ⟨hsr, hsw⟩ : StackAt 72 t.regs.rsp.toBitVec := h0.harea.guard (by have := h0.hlo1; unfold cStackSlack at this; omega)
  rw [hb] at hsr hsw
  obtain ⟨hal0, harea8, hneed0⟩ := call_area W h0 hf
  have hreg := h0.hregs
  have hml : LiveE x.σ.store x.a.m := hreg.2.2.2.2.2.1
  have hm32 : x.a.m < 2 ^ 32 := hml.lt32 h0.hrep.1.wf
  simp only [FMem0, FMem, FrameS]
  xrun hk
  xcallKX2 hpm with (re x x.x x.σ x.φ (mta W x)) (frame := F1)
  case hmem =>
    simp only [KAt, re, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    xent
  case h14 => exact (congrArg _ hf.h14).trans h0.h14
  case h15 => exact (congrArg _ hf.h15).trans h0.h15
  case hregs => exact ⟨hf.hbx, hf.hbp, sw32 h13 hm32, hreg.2.2.2.2.1, hml, hreg.2.2.2.2.2.2.2.2.2.1⟩
  case hxi => exact ⟨rfl, h0.hxi⟩
  case hrep => exact h0.hrep
  case hn => exact h0.hφn
  case htop => exact h0.hφt
  case hlo => exact h0.hlo
  case hneed => exact hneed0
  case hacc => exact h0.hacc
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => exact hf.hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (by
      unfold wmIotaC
      rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
      exact ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' hf.h14 hf.h15 hf.hkept (end_any hm' (by xent))))
  case hret =>
    intro s1 v σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    obtain ⟨v1, en'⟩ := v
    obtain ⟨hm1', hen⟩ := withEn_ok.mp hm1
    subst hen
    have hP1 : SP W x σ1 x1 φ1 := ⟨hrep1, hgeo1, hext1, hφ1, hext1_pk⟩
    simp only [KAt, re, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    xrun hk
    xcut (.back v1 σ1 x1 φ1)
    · exact ⟨h0, ⟨hf.hsp, (by first | rfl | assumption), hf.hkept, hf.h14, hf.h15, hf.hbx, hf.hbp, hf.h12⟩, hP1, hps.trans (slow_run hm1'), hres1⟩
    · simp only [FMem0, FMem, FrameS, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      xsep hm

set_option maxHeartbeats 8000000 in
/-- `wm_iota__s_m`: `major_to_ctor` on what `whnf` and the literal gave: `prepareMajorH`'s last question. -/
theorem r_sm {k : Nat} (hk : XInfixAt code k) (n : Nat) (hmtc : (majorToCtorC W K n).Meets 0 (Kraken.Labels.label! "major_to_ctor"))
    (x : A W) (R : SepProp) (ra : Int64) (t : MachineData) (σ₂ : RState) (x₂ : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ₂ : Nat) (m₁ : Nat) :
    (cuts W K n x R ra t).Region ((wmIotaC W K n).Outcome 0 x R ra t) (.sm σ₂ x₂ φ₂ m₁) := by
  xenter hk
  obtain ⟨h0, hf, hsp, hlive, hrun, h10⟩ := hpre
  have hb := t_of_s hf.hsp
  obtain ⟨hsr, hsw⟩ : StackAt 72 t.regs.rsp.toBitVec := h0.harea.guard (by have := h0.hlo1; unfold cStackSlack at this; omega)
  rw [hb] at hsr hsw
  obtain ⟨hal0, harea8, hneed0⟩ := call_area W h0 hf
  have hreg := h0.hregs
  have hm32 : m₁ < 2 ^ 32 := hlive.lt32 hsp.rep.1.wf
  have hen2 : x₂.env = x.x.env := hsp.geo.2.2.1
  have hxi2 : CRecAt x₂.env (.recInfo x.a.cv x.a.mI x.a.rP x.a.isK x.a.rules) x.a.R x.a.base := by rw [hen2]; exact h0.hxi
  simp only [FMem0, FMem, FrameS]
  xrun hk
  xcallKX2 hmtc with (re x x₂ σ₂ φ₂ { mta W x with m := m₁ }) (frame := F1)
  case hmem =>
    simp only [KAt, re, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    xent
  case h14 => exact (congrArg _ hf.h14).trans h0.h14
  case h15 => exact (congrArg _ hf.h15).trans h0.h15
  case hregs => exact ⟨hf.hbx, hf.hbp, sw32 h10 hm32, hreg.2.2.2.2.1, hlive, fun rl hr => isName_ext hsp.ext (hreg.2.2.2.2.2.2.2.2.2.1 rl hr)⟩
  case hxi => exact ⟨hen2.symm, hxi2⟩
  case hrep => exact hsp.rep
  case hn => exact Nat.le_trans hsp.fuel h0.hφn
  case htop => exact Nat.le_trans hsp.fuel h0.hφt
  case hlo => exact h0.hlo
  case hneed => exact hneed0
  case hacc => exact h0.hacc.of_geom hsp.geo
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => exact hf.hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (by
      unfold wmIotaC
      rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
      exact ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' hf.h14 hf.h15 hf.hkept (end_any hm' (by xent))))
  case hret =>
    intro s1 v σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    obtain ⟨v1, en'⟩ := v
    obtain ⟨hm1', hen⟩ := withEn_ok.mp hm1
    subst hen
    have hP1 : SP W x σ1 x1 φ1 := ⟨hrep1, hsp.geo.trans hgeo1, hsp.ext.trans hext1, Nat.le_trans hφ1 hsp.fuel,
      ConLecheX86.F2.Prove.F7.KPadsKept.trans hsp.ext hext1 hsp.pads hext1_pk⟩
    simp only [KAt, re, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    xrun hk
    xcut (.back v1 σ1 x1 φ1)
    · exact ⟨h0, ⟨hf.hsp, (by first | rfl | assumption), hf.hkept, hf.h14, hf.h15, hf.hbx, hf.hbp, hf.h12⟩, hP1, hrun.trans (RM.bind_ok hm1'), hres1⟩
    · simp only [FMem0, FMem, FrameS, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      xsep hm

set_option maxHeartbeats 8000000 in
/-- `wm_iota__back`: what `prepare_major` or `major_to_ctor` answered: stuck, or a constructor's application. -/
theorem r_back {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : A W) (R : SepProp) (ra : Int64) (t : MachineData) (v1 : MajorViewH)
    (σ1 : RState) (x1 : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ1 : Nat) :
    (cuts W K n x R ra t).Region ((wmIotaC W K n).Outcome 0 x R ra t) (.back v1 σ1 x1 φ1) := by
  xenter hk
  obtain ⟨h0, hf, hP1, hrun, hrax1, hlv1, hrest⟩ := hpre
  have hen1 : x.x.env = x1.env := hP1.geo.2.2.1.symm
  have hrep1 := hP1.rep
  have hfp := fun s' => FP.keep W (x := x) (t := t) (s := s) (s' := s') hf
  simp only [FMem0, FMem]
  xrun hk
  ·
    rename_i hz1
    cases v1 with
    | ctor e cj usj cvj nP nF ind =>
      exfalso
      have hc1 : CRecAt x1.env (.ctorInfo cvj nP nF ind) s.regs.rdx.toBitVec s.regs.rcx.toBitVec := by rw [← hen1]; exact hrest.1
      exact ConLecheX86.F2.Prove.Env.CRecAt.rax_ne_zero hrep1.2.2.1.1 hc1 hz1
    | stuck e =>
      xcut (.none σ1 x1 φ1)
      · exact ⟨h0, hfp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hP1, hrun.trans rs_stuck⟩
      · simp only [FMem0, FMem]
        xsep hm
  ·
    rename_i hnz1 _
    cases v1 with
    | stuck e =>
      have h00 : s.regs.rdx.toBitVec = 0#64 := hrest
      rw [h00] at hnz1; simp at hnz1
    | ctor e cj usj cvj nP nF ind =>
      have he32 : e < 2 ^ 32 := hlv1.lt32 hrep1.1.wf
      have hc1 : CRecAt x1.env (.ctorInfo cvj nP nF ind) s.regs.rdx.toBitVec s.regs.rcx.toBitVec := by rw [← hen1]; exact hrest.1
      xcut (.v ⟨σ1, x1, φ1, e, cj, usj, cvj, nP, nF, ind⟩ 0 e)
      · refine ⟨h0, hfp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl,
          ⟨⟨hP1, hlv1, sw32 hrax1 he32, hc1, hrest.2.1, hrest.2.2.1⟩, hrun⟩, sw32 hrax1 he32, ?_, hlv1, rfl, rfl⟩
        first | rfl | trivial
      · simp only [FMem0, FMem]
        xsep hm
      · exact meas_v he32

end Regions

end ConLecheX86.F2.Prove.F7.WmIota
