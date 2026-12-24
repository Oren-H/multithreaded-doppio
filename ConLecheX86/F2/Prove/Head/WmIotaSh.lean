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

theorem meas_sh_sw {h : Nat} (hh : h < 2 ^ 32) : 2 ^ 67 + 3 + h < 2 ^ 68 := by omega

theorem meas_sw_ask {h : Nat} : 2 ^ 67 + 2 < 2 ^ 67 + 3 + h := by omega

theorem meas_sw_none {h : Nat} : 0 < 2 ^ 67 + 3 + h := by omega

/-- What is no number stays. -/
theorem lit_stays {fe : EnvV} {eg : Bool} {σ : RState} {e : Handle} {v : NodeE} (hv : σ.store.viewE? e = some v) (hn : ∀ n, v ≠ .natLit n) :
    litToCtorIfNatHF2 fe eg e σ = .ok (e, σ) := by
  unfold litToCtorIfNatHF2
  rw [RM.bind_ok (ProjLit.view_run hv)]
  cases v <;> first | rfl | exact absurd rfl (hn _)

section Regions

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 16000000 in
/-- `wm_iota__short`: `whnf` of the raw major, then the literal. -/
theorem r_sh {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (hwh : (whnfC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "whnf"))
    (hlm : (litMajorC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "lit_major_to_ctor"))
    (x : A W) (R : SepProp) (ra : Int64) (t : MachineData) (σs : RState) (xs : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) :
    (cuts W K n x R ra t).Region ((wmIotaC W K n).Outcome 0 x R ra t) (.sh σs xs) := by
  xenter hk
  obtain ⟨h0, hf, h13, hsp, hrun⟩ := hpre
  have hb := t_of_s hf.hsp
  obtain ⟨hsr, hsw⟩ : StackAt 72 t.regs.rsp.toBitVec := h0.harea.guard (by have := h0.hlo1; unfold cStackSlack at this; omega)
  rw [hb] at hsr hsw
  obtain ⟨hal0, harea8, hneed0⟩ := call_area W h0 hf
  have hB15 : s.regs.r15.toBitVec = x.B := by rw [hf.h15]; exact h0.h15
  have hreg := h0.hregs
  have hml : LiveE σs.store x.a.m := LiveE.ext hsp.ext hreg.2.2.2.2.2.1
  have hm32 : x.a.m < 2 ^ 32 := hml.lt32 hsp.rep.1.wf
  simp only [FMem0, FMem, FrameS]
  xrun hk
  xcallK2 hwh with (re x xs σs x.φ (⟨x.a.m, x.a.d⟩ : HD)) (frame := F1)
  case hmem =>
    simp only [KAt, re, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    xent
  case h14 => exact (congrArg _ hf.h14).trans h0.h14
  case h15 => exact (congrArg _ hf.h15).trans h0.h15
  case hregs => exact ⟨sw32 h13 hm32, hreg.2.2.2.2.1, hml⟩
  case hrep => exact hsp.rep
  case hn => exact h0.hφn
  case htop => exact h0.hφt
  case hlo => exact h0.hlo
  case hneed => exact hneed0
  case hacc => exact h0.hacc.of_geom hsp.geo
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hf.hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (by
      unfold wmIotaC
      rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
      exact ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' hf.h14 hf.h15 hf.hkept (end_any hm' (by xent))))
  case hret =>
    intro s1 m0 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    have hw : (K x.fe n x.e).whnf x.a.d x.a.m σs = .ok (m0, σ1) := hm1
    have hP1 : SP W x σ1 x1 φ1 := ⟨hrep1, hsp.geo.trans hgeo1, hsp.ext.trans hext1, hφ1,
      ConLecheX86.F2.Prove.F7.KPadsKept.trans hsp.ext hext1 hsp.pads hext1_pk⟩
    have hm0 : m0 < 2 ^ 32 := hres1.2.lt32 hrep1.1.wf
    have hok1 := hrep1.1
    have hacc1 := h0.hacc.of_geom hP1.geo
    have hB1 : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := hB15 ▸ hacc1.1.2.1
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hres1.2
    obtain ⟨-, -, -, hmu, -⟩ := F2.Prove.F5.Spine.live_facts hok1 hv
    have hrx : s1.regs.rax.toBitVec.toNat = m0 := hres1.1
    have hrb : s1.regs.rax.toBitVec.toNat < x1.img.us.length := by rw [hrx]; omega
    simp only [KAt, re, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, KCells, StoreCells2]
    rw [← hB15]
    xrun hk
    rotate_left
    ·
      rename_i h9 _
      rw [hrx] at h9
      have hl : litToCtorIfNatHF2 x.fe x.e m0 σ1 = .ok (m0, σ1) := lit_stays hv (fun n he => by
        subst he
        rw [tag8u hok1 hv] at h9
        simp [tagOf] at h9)
      xcut (.sw σ1 x1 φ1 m0 0 m0)
      · exact ⟨h0, ⟨hf.hsp, (by first | rfl | assumption), hf.hkept, hf.h14, hf.h15, hf.hbx, hf.hbp, hf.h12⟩, hP1, hres1.2, hrun.trans (sh_run hw hl),
          sw32 hres1.1 hm0, sw32 hres1.1 hm0, trivial, hres1.2, rfl, rfl⟩
      · simp only [FMem0, FMem, FrameS, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, KCells, StoreCells2]
        rw [← hB15]
        xsep hm
      · exact meas_sh_sw hm0
    ·
      xcallK2 hlm with (re x x1 σ1 φ1 (⟨m0, x.a.d⟩ : HD)) (frame := F2)
      case hmem =>
        simp only [KAt, re, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, KCells, StoreCells2]
        rw [← hB15]
        xent
      case h14 => exact (congrArg _ hf.h14).trans h0.h14
      case h15 => exact (congrArg _ hf.h15).trans h0.h15
      case hregs => exact ⟨sw32 hres1.1 hm0, hreg.2.2.2.2.1, hres1.2⟩
      case hrep => exact hrep1
      case hn => exact Nat.le_trans hφ1 h0.hφn
      case htop => exact Nat.le_trans hφ1 h0.hφt
      case hlo => exact h0.hlo
      case hneed => exact hneed0
      case hacc => exact hacc1
      case hxacc => trivial
      case harea => exact harea8
      case hal => exact hal0
      case hdf => first | rfl | exact hf.hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (by
          unfold wmIotaC
          rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
          exact ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' hf.h14 hf.h15 hf.hkept (end_any hm' (by xent))))
      case hret =>
        intro s2 m1 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
        have hl : litToCtorIfNatHF2 x.fe x.e m0 σ1 = .ok (m1, σ2) := hm2
        have hm1' : m1 < 2 ^ 32 := hres2.2.lt32 hrep2.1.wf
        have hP2 : SP W x σ2 x2 φ2 := ⟨hrep2, hP1.geo.trans hgeo2, hP1.ext.trans hext2, Nat.le_trans hφ2 hφ1,
          ConLecheX86.F2.Prove.F7.KPadsKept.trans hP1.ext hext2 hP1.pads hext2_pk⟩
        simp only [KAt, re, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
        xrun hk
        xcut (.sw σ2 x2 φ2 m1 0 m1)
        · exact ⟨h0, ⟨hf.hsp, (by first | rfl | assumption), hf.hkept, hf.h14, hf.h15, hf.hbx, hf.hbp, hf.h12⟩, hP2, hres2.2, hrun.trans (sh_run hw hl),
            sw32 hres2.1 hm1', sw32 hres2.1 hm1', trivial, hres2.2, rfl, rfl⟩
        · simp only [FMem0, FMem, FrameS, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
          xsep hm
        · exact meas_sh_sw hm1'

set_option maxHeartbeats 16000000 in
/-- `wm_iota__s_w`: the spine of what the short way gave; at its head a constructor by its name's link, or none, or `major_to_ctor`. -/
theorem r_sw {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (x : A W) (R : SepProp) (ra : Int64) (t : MachineData) (σ₂ : RState) (x₂ : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ₂ : Nat) (m₁ i h : Nat) :
    (cuts W K n x R ra t).Region ((wmIotaC W K n).Outcome 0 x R ra t) (.sw σ₂ x₂ φ₂ m₁ i h) := by
  xenter hk
  obtain ⟨h0, hf, hsp, hml, hrun, h10, hdx, hax, hlive, hna, hfn⟩ := hpre
  have hrep := hsp.rep
  have hok := hrep.1
  have hacc := h0.hacc.of_geom hsp.geo
  have hB15 : s.regs.r15.toBitVec = x.B := by rw [hf.h15]; exact h0.h15
  have hS14 : s.regs.r14.toBitVec = x.S := by rw [hf.h14]; exact h0.h14
  have hB : RdOK s.regs.r15.toBitVec (4 * x₂.img.us.length) := hB15 ▸ hacc.1.2.1
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [hS14]; exact hacc.1.1
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hlive
  obtain ⟨htag, hfl1, hh1, hh2, hh32⟩ := F2.Prove.F5.Spine.live_facts hok hv
  have hrb : s.regs.rdx.toBitVec.toNat + 2 < x₂.img.us.length := by omega
  have hm32 : m₁ < 2 ^ 32 := hml.lt32 hok.wf
  have hfp := fun s' => FP.keep W (x := x) (t := t) (s := s) (s' := s') hf
  obtain ⟨Rest, hES⟩ := env_split s.regs.r14.toBitVec x₂.env
  have henvE : (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x₂.env = EnvCells s.regs.r14.toBitVec x₂.env := rfl
  simp only [FMem0, FMem, KCells, StoreCells2]
  rw [← hB15, ← hS14, henvE, hES]
  xrun hk
  ·
    rename_i h5
    rw [hdx] at h5
    obtain ⟨f, a, rfl⟩ := app_of_tag hok hv h5
    have hw1 := app_unit1 hok hv
    obtain ⟨hflt, -, hfl, -⟩ := F5.Spine.app_kids hok.wf hv
    xcut (.sw σ₂ x₂ φ₂ m₁ (i + 1) f)
    · refine ⟨h0, hfp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hsp, hml, hrun, h10, ?_, ?_, hfl, ?_, ?_⟩
      · show (BitVec.setWidth 64 (x₂.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat = f
        rw [hdx, hw1]; exact unit_val' rfl (Nat.lt_trans hflt hh32)
      · show (s.regs.rax.toBitVec + 1#64).toNat = i + 1
        rw [BitVec.toNat_add, hax]; simp only [BitVec.toNat_ofNat]
        have hle : i < 2 ^ 32 := numArgs_bound hok.wf hlive hna hm32
        omega
      · rw [hna, F5.Spine.numArgsS_app hv hflt]
      · rw [hfn, F5.Spine.appFnS_app hv hflt]
    · simp only [FMem0, FMem, KCells, StoreCells2]
      rw [← hB15, ← hS14, henvE, hES]
      xsep hm
    · exact meas_step hflt
  ·
    rename_i h5 h4
    rw [hdx] at h5 h4
    have hfnI : Red.appFnS σ₂.store m₁ = some h := hfn.trans (F5.Spine.appFnS_other hv (not_app_of_tag hok hv h5))
    xcut (.none σ₂ x₂ φ₂)
    · exact ⟨h0, hfp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hsp, hrun.trans (sh_other (hk_other hfnI hv (not_const_of_tag hok hv h4)))⟩
    · simp only [FMem0, FMem, KCells, StoreCells2]
      rw [← hB15, ← hS14, henvE, hES]
      xsep hm
    · exact meas_sw_none
  ·
    rename_i h5 h4
    rw [hdx] at h5 h4
    have hnapp := not_app_of_tag hok hv h5
    obtain ⟨cj, usj, rfl⟩ := const_of_tag hok hv h4
    have hnaI : Red.numArgsS σ₂.store m₁ 0 = some i := hna.trans (F5.Spine.numArgsS_other hv hnapp i)
    have hfnI : Red.appFnS σ₂.store m₁ = some h := hfn.trans (F5.Spine.appFnS_other hv hnapp)
    obtain ⟨⟨vn, hvn⟩, hcj32, hcju⟩ := M2c.CtorView.viewE_const hok hv
    obtain ⟨hl5, hlw⟩ := link_unit hok hvn
    have hRD : (BitVec.setWidth 64 (x₂.img.us.getD (s.regs.rdx.toBitVec.toNat + 2) 0#32)).toNat = cj := by
      rw [hdx]; exact (congrArg (fun v => (BitVec.setWidth 64 v).toNat) hcju).trans (zx32 hcj32)
    have hb4 : (BitVec.setWidth 64 (x₂.img.us.getD (s.regs.rdx.toBitVec.toNat + 2) 0#32)).toNat + 4 < x₂.img.us.length := by
      rw [hRD]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hl5
    have hER := hrep.2.2.1.1
    have hEA := hacc.2.2.1
    obtain ⟨u, hu⟩ : ∃ u, x₂.img.us.getD ((BitVec.setWidth 64 (x₂.img.us.getD (s.regs.rdx.toBitVec.toNat + 2) 0#32)).toNat + 4) 0#32 = u := ⟨_, rfl⟩
    have hun : u.toNat = ConLecheX86.F2.Prove.Env.nw x₂.img.us cj := by rw [← hu, hRD]; exact hlw
    xrun hk
    ·
      rename_i hl0
      rw [hu] at hl0
      have hu0 : u = 0#32 := by simpa using hl0
      have hw0 : ConLecheX86.F2.Prove.Env.nw x₂.img.us cj = 0 := by rw [← hun, hu0]; rfl
      xcut (.sm σ₂ x₂ φ₂ m₁)
      · exact ⟨h0, hfp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hsp, hml, hrun.trans (sh_far (headK_far hfnI hv (findH_none hER hvn hw0))), h10⟩
      · simp only [FMem0, FMem, KCells, StoreCells2]
        rw [← hB15, ← hS14, henvE, hES]
        xsep hm
      · exact meas_sw_ask
    rename_i hl0
    rw [hu] at hl0 ⊢
    have hw0 : ConLecheX86.F2.Prove.Env.nw x₂.img.us cj ≠ 0 := by
      rw [← hun]; intro h00
      have : u = 0#32 := BitVec.eq_of_toNat_eq h00
      rw [this] at hl0; exact absurd hl0 (by decide)
    obtain ⟨c, hfB, hfV, hcrc⟩ := findH_P hER hvn hw0
    have hoL := hcrc.1
    have hetL := hER.et_le
    have hebN := hER.eb_geom.2
    have hR9 : x₂.env.eb + BitVec.setWidth 64 u * 8#64 = x₂.env.eb + BitVec.ofNat 64 (8 * ConLecheX86.F2.Prove.Env.nw x₂.img.us cj) := link_addr hun
    have hrk : RdOK (x₂.env.eb + BitVec.setWidth 64 u * 8#64) 1 :=
      ConLecheX86.Prove.F7.M2c.CtorView.rdok_fld0 hEA.1 hR9 (by omega) (by omega)
    refine ConLecheX86.Prove.F7.M2c.CtorView.wpS_rd (ConLecheX86.Prove.F7.M2c.CtorView.rd_fld0 (w := .W8) (a := x₂.env.eb) (ws := x₂.env.ews) (by xent) hR9
      (by omega) (by decide)) fun hr4 => ?_
    xrun hk
    ·
      rename_i h5
      xcut (.none σ₂ x₂ φ₂)
      · refine ⟨h0, hfp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hsp, hrun.trans (sh_other (headK_noctor hfnI hv hfB fun cvj nP nF ind he => ?_))⟩
        subst he
        have h1 : ConLecheX86.Prove.Store.fld (x₂.env.ews.getD (ConLecheX86.F2.Prove.Env.nw x₂.img.us cj) 0#64) 0 8 = 5 := hcrc.kind
        rw [h1] at h5; exact absurd h5 (by decide)
      · simp only [FMem0, FMem, KCells, StoreCells2]
        rw [← hB15, ← hS14, henvE, hES]
        xsep hm
      · exact meas_sw_none
    ·
      have h5 : BitVec.ofNat 8 (ConLecheX86.Prove.Store.fld (x₂.env.ews.getD (ConLecheX86.F2.Prove.Env.nw x₂.img.us cj) 0#64) 0 8) = 5#8 := by assumption
      have hk5 : kindOf x₂.env.ews (ConLecheX86.F2.Prove.Env.nw x₂.img.us cj) = 5 := by
        unfold kindOf
        exact ConLecheX86.Prove.F7.M2c.CtorView.ofNat_eq_lit (n := 8) h5 (ConLecheX86.Prove.F7.M2c.CtorView.fld_lt _ _ _) (by decide)
      obtain ⟨cvj, nP, nF, ind, rfl⟩ := ckOf_eq_ctor.mp (hcrc.kind.symm.trans hk5)
      xcut (.ask1 ⟨σ₂, x₂, φ₂, m₁, cj, usj, cvj, nP, nF, ind⟩ h)
      · refine ⟨h0, hfp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, ⟨hsp, hml, sw32 h10 hm32, ?_, ⟨h, hfnI, hv⟩, ?_⟩, HC.of_link hfnI hv hfB, hrun, hRD, ?_⟩
        · exact ⟨ConLecheX86.F2.Prove.Env.nw x₂.img.us cj, Or.inl ⟨hR9, rfl, hcrc⟩⟩
        · exact hrep.2.2.1.names.find hfV
        · rw [hnaI]; exact congrArg some hax.symm
      · simp only [FMem0, FMem, KCells, StoreCells2]
        rw [← hB15, ← hS14, henvE, hES]
        xsep hm
      · exact meas_sw_ask

end Regions

end ConLecheX86.F2.Prove.F7.WmIota
