import ConLecheX86.F2.Prove.Head.WmIotaEntry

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

/-! ## The model: a major that is a constructor's application -/

section Model

variable {fe : EnvV} {eg : Bool} {k : KnotH} {d : Nat} {c : Handle} {isK : Bool} {rules : List RecRuleH} {σ : RState} {m h cj usj : Handle} {cvj : CValH}
  {nP nF : Nat} {ind : Handle}

/-- **The major as it stands is `prepare_major`'s answer** when its head is a stored constructor and it is not `Nat.succ` of one argument. -/
theorem prep_fast (hfn : Red.appFnS σ.store m = some h) (hv : σ.store.viewE? h = some (.const cj usj))
    (hf : fe.findV σ.store cj = some (.ctorInfo cvj nP nF ind)) (hs : isNatSuccAppHF2 m σ = .ok (false, σ)) :
    prepareMajorHF2 fe eg k d c isK rules m σ = .ok (.ctor m cj usj cvj nP nF ind, σ) := by
  have h1 := M2c.mtc_ctor (e := eg) (k := k) (d := d) (c := c) (isK := isK) (rules := rules)
    (ConLecheX86.Prove.F7.M2c.CtorView.run_ctor hfn hv hf) rfl
  cases isK with
  | true => rw [pm_K]; exact h1
  | false => exact pm_ctor_out fe eg k d c rules h1 rfl hs

/-- `isNatSuccAppHF2` says no: the head is another name, or there is not exactly one argument. -/
theorem nsa_false {na : Nat} {hsucc : Handle} (hfn : Red.appFnS σ.store m = some h) (hv : σ.store.viewE? h = some (.const cj usj))
    (hna : Red.numArgsS σ.store m 0 = some na) (hls : ∃ l, σ.store.viewLs? usj = some l)
    (hh : Red.nameHF2 ConLeche.natSuccName σ = .ok (hsucc, σ)) (hor : cj ≠ hsucc ∨ na ≠ 1) : isNatSuccAppHF2 m σ = .ok (false, σ) := by
  rcases F5.Spine.numArgsS_cases hna with ⟨v, hv0, hna0, -⟩ | ⟨f, a, hv0, hf, h1, hn1⟩
  · exact nsa_notapp hv0 hna0
  · rw [F5.Spine.appFnS_app hv0 hf] at hfn
    rcases F5.Spine.numArgsS_cases hn1 with ⟨v, hv1, hna1, h2⟩ | ⟨f', a', hv1, hf', h2, -⟩
    · rw [F5.Spine.appFnS_other hv1 hna1] at hfn
      cases hfn
      obtain ⟨l, hl⟩ := hls
      have hl' : σ.store.lsLen? usj = some l.length := by simp [Store.lsLen?, hl]
      by_cases h0 : l.length = 0
      · rw [h0] at hl'
        rw [nsa_name hv0 hv hl' hh]
        have hne : cj ≠ hsucc := by
          rcases hor with h | h
          · exact h
          · exact absurd (by omega) h
        rw [beq_eq_false_iff_ne.2 hne]
      · exact nsa_lvls hv0 hv hl' h0
    · exact nsa_notconst hv0 hv1 (fun c us h => by cases h)

end Model

theorem meas_v {h : Nat} (hh : h < 2 ^ 32) : 2 ^ 66 + h < 2 ^ 67 := by omega

section Regions

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- The body's stack pointer: its place in the stack area, for a call. -/
theorem call_area {n : Nat} {x : A W} {t s : MachineData} (h0 : E0 W n x t) (hf : FP W x t s) :
    s.regs.rsp.toBitVec.toNat % 16 = 0 ∧ StackArea x.lo (s.regs.rsp.toBitVec - 8#64) ∧ x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by
  have h1 := h0.hlo1
  unfold cStackSlack at h1
  have ht72 : 72 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 72 := by rw [hf.hsp]; exact sub72_toNat ht72
  have h2 := h0.hal
  refine ⟨by omega, ?_, by omega⟩
  have := h0.harea.below (n := 80) (by omega)
  rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 by rw [hf.hsp]; bv_omega] at this

/-- The arguments of the call of `prepare_major`. -/
def mta (x : A W) : MTA :=
  { R := x.a.R, base := x.a.base, m := x.a.m, d := x.a.d, c := x.a.c, cv := x.a.cv, mI := x.a.mI, rP := x.a.rP, isK := x.a.isK, rules := x.a.rules,
    en := x.x.env }

set_option maxHeartbeats 8000000 in
/-- `wm_iota__prep`: `prepare_major` on the raw major. -/
theorem r_prep {k : Nat} (hk : XInfixAt code k) (n : Nat) (hpm : (prepareMajorC W K n).Meets 0 (Kraken.Labels.label! "prepare_major"))
    (x : A W) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts W K n x R ra t).Region ((wmIotaC W K n).Outcome 0 x R ra t) .prep := by
  xenter hk
  obtain ⟨h0, hf, h13, hps⟩ := hpre
  have hb := t_of_s hf.hsp
  obtain ⟨hsr, hsw⟩ : StackAt 72 t.regs.rsp.toBitVec := h0.harea.guard (by have := h0.hlo1; unfold cStackSlack at this; omega)
  rw [hb] at hsr hsw
  obtain ⟨hal0, harea8, hneed0⟩ := call_area W h0 hf
  have hreg := h0.hregs
  have hml : LiveE x.σ.store x.a.m := hreg.2.2.2.2.2.1
  have hm32 : x.a.m < 2 ^ 32 := hml.lt32 h0.hrep.1.wf
  simp only [FMem, FrameS]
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
    have hen1 : x.x.env = x1.env := hgeo1.2.2.1.symm
    have hP1 : SP W x σ1 x1 φ1 := ⟨hrep1, hgeo1, hext1, hφ1, hext1_pk⟩
    obtain ⟨hrax1, hlv1, hrest⟩ := hres1
    simp only [KAt, re, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    have hfp : ∀ s' : MachineData, s'.regs.rsp = s.regs.rsp → s'.df = false → Kept s s' → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 →
        s'.regs.rbx = s.regs.rbx → s'.regs.rbp = s.regs.rbp → s'.regs.r12 = s.regs.r12 → FP W x t s' := fun s' a b c d e f g h =>
      ⟨(congrArg _ a).trans hf.hsp, b, ⟨c.1.trans hf.hkept.1, c.2.1.trans hf.hkept.2.1, c.2.2.1.trans hf.hkept.2.2.1, c.2.2.2.trans hf.hkept.2.2.2⟩,
        d.trans hf.h14, e.trans hf.h15, (congrArg _ f).trans hf.hbx, (congrArg _ g).trans hf.hbp, (congrArg (fun r => r.toBitVec.toNat) h).trans hf.h12⟩
    xrun hk
    ·
      rename_i hz1
      cases v1 with
      | ctor e cj usj cvj nP nF ind =>
        exfalso
        have hc1 : CRecAt x1.env (.ctorInfo cvj nP nF ind) s1.regs.rdx.toBitVec s1.regs.rcx.toBitVec := by rw [← hen1]; exact hrest.1
        exact ConLecheX86.F2.Prove.Env.CRecAt.rax_ne_zero hrep1.2.2.1.1 hc1 hz1
      | stuck e =>
        xcut (.none σ1 x1 φ1)
        · exact ⟨h0, hfp _ rfl (by first | rfl | assumption) ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hP1, wi_stuck hps hm1'⟩
        · simp only [FMem, FrameS, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
          xsep hm
    ·
      rename_i hnz1 _
      cases v1 with
      | stuck e =>
        have h00 : s1.regs.rdx.toBitVec = 0#64 := hrest
        rw [h00] at hnz1; simp at hnz1
      | ctor e cj usj cvj nP nF ind =>
        have he32 : e < 2 ^ 32 := hlv1.lt32 hrep1.1.wf
        have hc1 : CRecAt x1.env (.ctorInfo cvj nP nF ind) s1.regs.rdx.toBitVec s1.regs.rcx.toBitVec := by rw [← hen1]; exact hrest.1
        xcut (.v ⟨σ1, x1, φ1, e, cj, usj, cvj, nP, nF, ind⟩ 0 e)
        · refine ⟨h0, hfp _ rfl (by first | rfl | assumption) ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl,
            ⟨hps, hm1', hP1, hlv1, sw32 hrax1 he32, hc1, hrest.2.1, hrest.2.2.1⟩, sw32 hrax1 he32, ?_, hlv1, rfl, rfl⟩
          first | rfl | trivial
        · simp only [FMem, FrameS, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
          xsep hm
        · exact meas_v he32

end Regions

end ConLecheX86.F2.Prove.F7.WmIota
