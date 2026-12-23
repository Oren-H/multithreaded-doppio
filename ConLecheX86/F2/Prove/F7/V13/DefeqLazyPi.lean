import ConLecheX86.F2.Prove.F7.V13.DefeqLazyCuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.DefeqC
open ConLeche

namespace ConLecheX86.F2.Prove.F7.V13.DefeqLazy
open_if_ns ConLecheX86.Prove

open ConLecheX86.F2.Prove.F7.DefeqLazy (st1 st2 st2b st3 tailL tailU tailP tailF LzM kc_split RM.match_some RM.match_none st2_first
  st2b_run tailL_verdict tailL_unknown headIsProj_run tailP_stuck tailP_full tailF_stuck tailF_restart rax_ob rax_ob2
  isProj_of_tag notProj_of_tag tag_of_eq tag_of_ne qd_apps WcSlot fuel_sub2 fuel_ge2 ls_word node_lt kind6_ne headZ_of headZ_of_zero ne_of_w32
  w32_eq_iff)

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH) (PI : KnotH → EnvV → Nat → H → H → RM Bool)
  (LDS : Bool → KnotH → EnvV → Nat → H → H → RM DeltaStepH)
  (LR : Bool → KnotH → EnvV → Nat → H → H → RM LazyResH)

set_option maxHeartbeats 4000000 in
/-- **The region at `defeq_lazy__q1n`**: `prop_irrel`'s steps in `defeq_lazy`'s frame, at the model
`PropIrrel.propIrrelP pw` of `PI`: `prop_pw(a)`, `prop_pw(b)` (through `prop_pw`'s form at the stack need `nd`),
`proof_irrel(a, b, d)`; `true` returns, `false` goes to `defeq_lazy__pi0`. -/
theorem r_q1n {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (pw : EnvV → Handle → RM (Option PropWhen)) (hPI : ∀ e k fe, PI k fe = PropIrrel.propIrrelP pw e k fe)
    {nd : Nat} (hpw : (PropIrrel.propPwF V pw nd).Meets 0 (Kraken.Labels.label! "prop_pw"))
    (hnd : nd + 48 ≤ cStackSlack)
    (hpiA : (armC V K ProofIrrel.proofIrrelA n).Meets 0 (Kraken.Labels.label! "proof_irrel"))
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (σ : RState) (xi : KImg V) (φ : Nat) (bw : BitVec 32)
    (dw : BitVec 64) :
    (cuts V K PI LDS LR n x R ra t).Region ((lazyNeC V K PI LDS LR n).Outcome 0 x R ra t) (.q1n σ xi φ bw dw) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim, hφn, hφt, hφx, hrep,
    hacc, hG, hX, hX_pk⟩, hM, hbx, hbw, hla, hlb, hroom⟩ := hpre
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  have hneedW : x.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat := by
    unfold cStackSlack at hlim hnd; omega
  have hneedA : x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
  have hM' : LzM V K PI LDS LR n x x.σ = st1 x.e (K x.fe n x.e) x.fe
      (PropIrrel.propIrrelP pw x.e (K x.fe n x.e) x.fe) (LDS x.e (K x.fe n x.e) x.fe) (LR x.e (K x.fe n x.e) x.fe) x.a.d x.a.a x.a.b σ := by
    rw [hM, hPI x.e]
  simp only [InMemB, FrameB]
  xrun hk
  xcallK hpw with (ConLecheX86.F2.Prove.F7.KArgs.next V x xi σ φ (⟨x.a.a⟩ : ConLecheX86.F2.Prove.F7.HE)) (frame := F1)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨zx32 hbx ha32, hla⟩
  case hrep => exact hrep
  case hn => exact hφt
  case htop => exact hφt
  case hlo => exact hlim
  case hneed => exact hneedW
  case hacc => exact hacc.of_geom hG
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14t h15t hkept (by xanyL hm')))
  case hret =>
  intro s1 pa σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
  simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
  have hG1 : KGeom V x.x x1 := hG.trans hgeo1
  have hX1 : x.σ.store.Ext σ1.store := hX.trans hext1
  have hX1_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hX hext1 hX_pk hext1_pk
  have hΨ1 : φ1 ≤ φ := hφ1
  have hΦ1 : φ1 ≤ x.φ := Nat.le_trans hφ1 hφx
  have hpa : s1.regs.rax.toBitVec.toNat = pwCode pa := hres1
  xrun hk
  any_goals (
    have hca : pwCode pa = 1 :=
      PropIrrel.code_eq hpa 1 ‹BitVec.setWidth 32 s1.regs.rax.toBitVec = 1#32› (by decide)
    xcut (.pi0 σ1 x1 φ1 bw dw)
    · refine ⟨?_, hM'.trans (RM.ite_false (PropIrrel.pp_false1 hm1 hca)), hbx, hbw, hla.ext hext1,
        hlb.ext hext1⟩
      unfold InPre
      exact ⟨hsp, by first | rfl | exact hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
        Nat.le_trans hΨ1 hφn, Nat.le_trans hΨ1 hφt, hΦ1, hrep1, hacc, hG1, hX1, hX1_pk⟩
    · simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell]
      xsep hm)
  have hn1 : pwCode pa ≠ 1 :=
    PropIrrel.code_ne hpa 1 ‹(BitVec.setWidth 32 s1.regs.rax.toBitVec == 1#32) = false› (by decide)
  xcallK hpw with (ConLecheX86.F2.Prove.F7.KArgs.next V x x1 σ1 φ1 (⟨x.a.b⟩ : ConLecheX86.F2.Prove.F7.HE)) (frame := F2)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨zx_cell hbw, hlb.ext hext1⟩
  case hrep => exact hrep1
  case hn => exact Nat.le_trans hΨ1 hφt
  case htop => exact Nat.le_trans hΨ1 hφt
  case hlo => exact hlim
  case hneed => exact hneedW
  case hacc => exact hacc.of_geom hG1
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14t h15t hkept (by xanyL hm')))
  case hret =>
  intro s2 pb σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
  simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
  have hG2 : KGeom V x.x x2 := hG1.trans hgeo2
  have hX2 : x.σ.store.Ext σ2.store := hX1.trans hext2
  have hX2_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 hext2 hX1_pk hext2_pk
  have hΨ2 : φ2 ≤ φ := Nat.le_trans hφ2 hΨ1
  have hΦ2 : φ2 ≤ x.φ := Nat.le_trans hφ2 hΦ1
  have hpb : s2.regs.rax.toBitVec.toNat = pwCode pb := hres2
  have hla2 : LiveE σ2.store x.a.a := hla.ext (hext1.trans hext2)
  have hlb2 : LiveE σ2.store x.a.b := hlb.ext (hext1.trans hext2)
  xrun hk
  any_goals (
    have hcb : pwCode pb = 1 :=
      PropIrrel.code_eq hpb 1 ‹BitVec.setWidth 32 s2.regs.rax.toBitVec = 1#32› (by decide)
    xcut (.pi0 σ2 x2 φ2 bw dw)
    · refine ⟨?_, hM'.trans (RM.ite_false (PropIrrel.pp_false2 hm1 hn1 hm2 hcb)), hbx, hbw, hla2, hlb2⟩
      unfold InPre
      exact ⟨hsp, by first | rfl | exact hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
        Nat.le_trans hΨ2 hφn, Nat.le_trans hΨ2 hφt, hΦ2, hrep2, hacc, hG2, hX2, hX2_pk⟩
    · simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell]
      xsep hm)
  any_goals (
    have hca : pwCode pa = 2 :=
      PropIrrel.code_eq hpa 2 ‹BitVec.setWidth 32 s1.regs.rax.toBitVec = 2#32› (by decide)
    have hcb : pwCode pb = 2 :=
      PropIrrel.code_eq hpb 2 ‹BitVec.setWidth 32 s2.regs.rax.toBitVec = 2#32› (by decide)
    xend
    exact dl_retB V K PI LDS LR true σ2 x2 φ2 hsp (by omega) rfl (by first | rfl | exact hdf)
      ⟨rfl, hsv.1, hsv.2.1, hsv.2.2, h14t, h15t⟩ hkept (hM'.trans (RM.ite_true (PropIrrel.pp_true hm1 hm2 ⟨hca, hcb⟩))) rfl
      hrep2 hG2 hX2 hΦ2 hX2_pk
        (bw := bw) (dw := dw) (by simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell]; xsep hm))
  all_goals (
    have hn2 : pwCode pb ≠ 1 :=
      PropIrrel.code_ne hpb 1 ‹(BitVec.setWidth 32 s2.regs.rax.toBitVec == 1#32) = false› (by decide)
    have hns : ¬(pwCode pa = 2 ∧ pwCode pb = 2) := by
      first
        | exact fun h => PropIrrel.code_ne hpa 2 ‹(BitVec.setWidth 32 s1.regs.rax.toBitVec == 2#32) = false›
            (by decide) h.1
        | exact fun h => PropIrrel.code_ne hpb 2 ‹(BitVec.setWidth 32 s2.regs.rax.toBitVec == 2#32) = false›
            (by decide) h.2
    xcallK hpiA with (ConLecheX86.F2.Prove.F7.KArgs.next V x x2 σ2 φ2 (⟨x.a.a, x.a.b, x.a.d⟩ : HHD)) (frame := F3)
    case hmem =>
      simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
      xent
    case h14 => exact h14
    case h15 => exact h15
    case hregs => exact ⟨zx32 hbx ha32, zx_cell hbw, h12, hla2, hlb2⟩
    case hrep => exact hrep2
    case hn => exact Nat.le_trans hΨ2 hφn
    case htop => exact Nat.le_trans hΨ2 hφt
    case hlo => exact hlim
    case hneed => exact hneedA
    case hacc => exact hacc.of_geom hG2
    case hxacc => trivial
    case harea => exact harea
    case hal => exact hal
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14t h15t hkept (by xanyL hm')))
    case hret =>
    intro s3 v3 σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    have hG3 : KGeom V x.x x3 := hG2.trans hgeo3
    have hX3 : x.σ.store.Ext σ3.store := hX2.trans hext3
    have hX3_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hext3 hX2_pk hext3_pk
    have hΨ3 : φ3 ≤ φ := Nat.le_trans hφ3 hΨ2
    have hΦ3 : φ3 ≤ x.φ := Nat.le_trans hφ3 hΦ2
    have hS := PropIrrel.pp_slow (e := x.e) (k := K x.fe n x.e) (d := x.a.d) hm1 hn1 hm2 hn2 hns hm3
    xrun hk
    any_goals (
      rename_i hb
      have hv := resB_true hres3 hb
      subst hv
      xend
      exact dl_retB V K PI LDS LR true σ3 x3 φ3 hsp (by omega) rfl (by first | rfl | exact hdf)
        ⟨rfl, hsv.1, hsv.2.1, hsv.2.2, h14t, h15t⟩ hkept (hM'.trans (RM.ite_true hS)) rfl hrep3 hG3 hX3 hΦ3 hX3_pk
        (bw := bw) (dw := dw) (by simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell]; xsep hm))
    rename_i hb
    have hv := resB_false hres3 hb
    subst hv
    xcut (.pi0 σ3 x3 φ3 bw dw)
    · refine ⟨?_, hM'.trans (RM.ite_false hS), hbx, hbw, hla2.ext hext3, hlb2.ext hext3⟩
      unfold InPre
      exact ⟨hsp, by first | rfl | exact hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
        Nat.le_trans hΨ3 hφn, Nat.le_trans hΨ3 hφt, hΦ3, hrep3, hacc, hG3, hX3, hX3_pk⟩
    · simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell]
      xsep hm)

set_option maxHeartbeats 4000000 in
/-- **The region at `defeq_lazy__s_q1n`**: `prop_irrel`'s steps in `defeq_lazy`'s frame, at the model
`PropIrrel.propIrrelP pw` of `PI`: `prop_pw(a)`, `prop_pw(b)` (through `prop_pw`'s form at the stack need `nd`),
`proof_irrel(a, b, d)`; `true` returns, `false` goes to `defeq_lazy__s_pi0`. -/
theorem r_sq1n {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (pw : EnvV → Handle → RM (Option PropWhen)) (hPI : ∀ e k fe, PI k fe = PropIrrel.propIrrelP pw e k fe)
    {nd : Nat} (hpw : (PropIrrel.propPwF V pw nd).Meets 0 (Kraken.Labels.label! "prop_pw"))
    (hnd : nd + 48 ≤ cStackSlack)
    (hpiA : (armC V K ProofIrrel.proofIrrelA n).Meets 0 (Kraken.Labels.label! "proof_irrel"))
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (σ : RState) (xi : KImg V) (φ : Nat) (bw : BitVec 32)
    (dw : BitVec 64) :
    (cuts V K PI LDS LR n x R ra t).Region ((lazyNeC V K PI LDS LR n).Outcome 0 x R ra t) (.sq1n σ xi φ bw dw) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim, hφn, hφt, hφx, hrep,
    hacc, hG, hX, hX_pk⟩, hM, hbx, hbw, hia, hib, hroom⟩ := hpre
  have hla := hia.live
  have hlb := hib.live
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  have hneedW : x.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat := by
    unfold cStackSlack at hlim hnd; omega
  have hneedA : x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
  have hM' : LzM V K PI LDS LR n x x.σ = st1 x.e (K x.fe n x.e) x.fe
      (PropIrrel.propIrrelP pw x.e (K x.fe n x.e) x.fe) (LDS x.e (K x.fe n x.e) x.fe) (LR x.e (K x.fe n x.e) x.fe) x.a.d x.a.a x.a.b σ := by
    rw [hM, hPI x.e]
  simp only [InMemB, FrameB]
  xrun hk
  xcallK hpw with (ConLecheX86.F2.Prove.F7.KArgs.next V x xi σ φ (⟨x.a.a⟩ : ConLecheX86.F2.Prove.F7.HE)) (frame := F1)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨zx32 hbx ha32, hla⟩
  case hrep => exact hrep
  case hn => exact hφt
  case htop => exact hφt
  case hlo => exact hlim
  case hneed => exact hneedW
  case hacc => exact hacc.of_geom hG
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14t h15t hkept (by xanyL hm')))
  case hret =>
  intro s1 pa σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
  simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
  have hG1 : KGeom V x.x x1 := hG.trans hgeo1
  have hX1 : x.σ.store.Ext σ1.store := hX.trans hext1
  have hX1_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hX hext1 hX_pk hext1_pk
  have hΨ1 : φ1 ≤ φ := hφ1
  have hΦ1 : φ1 ≤ x.φ := Nat.le_trans hφ1 hφx
  have hpa : s1.regs.rax.toBitVec.toNat = pwCode pa := hres1
  xrun hk
  any_goals (
    have hca : pwCode pa = 1 :=
      PropIrrel.code_eq hpa 1 ‹BitVec.setWidth 32 s1.regs.rax.toBitVec = 1#32› (by decide)
    xcut (.spi0 σ1 x1 φ1 bw dw)
    · refine ⟨?_, hM'.trans (RM.ite_false (PropIrrel.pp_false1 hm1 hca)), hbx, hbw, hia.ext hext1,
        hib.ext hext1⟩
      unfold InPre
      exact ⟨hsp, by first | rfl | exact hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
        Nat.le_trans hΨ1 hφn, Nat.le_trans hΨ1 hφt, hΦ1, hrep1, hacc, hG1, hX1, hX1_pk⟩
    · simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell]
      xsep hm)
  have hn1 : pwCode pa ≠ 1 :=
    PropIrrel.code_ne hpa 1 ‹(BitVec.setWidth 32 s1.regs.rax.toBitVec == 1#32) = false› (by decide)
  xcallK hpw with (ConLecheX86.F2.Prove.F7.KArgs.next V x x1 σ1 φ1 (⟨x.a.b⟩ : ConLecheX86.F2.Prove.F7.HE)) (frame := F2)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨zx_cell hbw, hlb.ext hext1⟩
  case hrep => exact hrep1
  case hn => exact Nat.le_trans hΨ1 hφt
  case htop => exact Nat.le_trans hΨ1 hφt
  case hlo => exact hlim
  case hneed => exact hneedW
  case hacc => exact hacc.of_geom hG1
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14t h15t hkept (by xanyL hm')))
  case hret =>
  intro s2 pb σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
  simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
  have hG2 : KGeom V x.x x2 := hG1.trans hgeo2
  have hX2 : x.σ.store.Ext σ2.store := hX1.trans hext2
  have hX2_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 hext2 hX1_pk hext2_pk
  have hΨ2 : φ2 ≤ φ := Nat.le_trans hφ2 hΨ1
  have hΦ2 : φ2 ≤ x.φ := Nat.le_trans hφ2 hΦ1
  have hpb : s2.regs.rax.toBitVec.toNat = pwCode pb := hres2
  have hia2 : IsApp σ2 x.a.a := hia.ext (hext1.trans hext2)
  have hib2 : IsApp σ2 x.a.b := hib.ext (hext1.trans hext2)
  have hla2 : LiveE σ2.store x.a.a := hla.ext (hext1.trans hext2)
  have hlb2 : LiveE σ2.store x.a.b := hlb.ext (hext1.trans hext2)
  xrun hk
  any_goals (
    have hcb : pwCode pb = 1 :=
      PropIrrel.code_eq hpb 1 ‹BitVec.setWidth 32 s2.regs.rax.toBitVec = 1#32› (by decide)
    xcut (.spi0 σ2 x2 φ2 bw dw)
    · refine ⟨?_, hM'.trans (RM.ite_false (PropIrrel.pp_false2 hm1 hn1 hm2 hcb)), hbx, hbw, hia2, hib2⟩
      unfold InPre
      exact ⟨hsp, by first | rfl | exact hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
        Nat.le_trans hΨ2 hφn, Nat.le_trans hΨ2 hφt, hΦ2, hrep2, hacc, hG2, hX2, hX2_pk⟩
    · simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell]
      xsep hm)
  any_goals (
    have hca : pwCode pa = 2 :=
      PropIrrel.code_eq hpa 2 ‹BitVec.setWidth 32 s1.regs.rax.toBitVec = 2#32› (by decide)
    have hcb : pwCode pb = 2 :=
      PropIrrel.code_eq hpb 2 ‹BitVec.setWidth 32 s2.regs.rax.toBitVec = 2#32› (by decide)
    xend
    exact dl_retB V K PI LDS LR true σ2 x2 φ2 hsp (by omega) rfl (by first | rfl | exact hdf)
      ⟨rfl, hsv.1, hsv.2.1, hsv.2.2, h14t, h15t⟩ hkept (hM'.trans (RM.ite_true (PropIrrel.pp_true hm1 hm2 ⟨hca, hcb⟩))) rfl
      hrep2 hG2 hX2 hΦ2 hX2_pk
        (bw := bw) (dw := dw) (by simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell]; xsep hm))
  all_goals (
    have hn2 : pwCode pb ≠ 1 :=
      PropIrrel.code_ne hpb 1 ‹(BitVec.setWidth 32 s2.regs.rax.toBitVec == 1#32) = false› (by decide)
    have hns : ¬(pwCode pa = 2 ∧ pwCode pb = 2) := by
      first
        | exact fun h => PropIrrel.code_ne hpa 2 ‹(BitVec.setWidth 32 s1.regs.rax.toBitVec == 2#32) = false›
            (by decide) h.1
        | exact fun h => PropIrrel.code_ne hpb 2 ‹(BitVec.setWidth 32 s2.regs.rax.toBitVec == 2#32) = false›
            (by decide) h.2
    xcallK hpiA with (ConLecheX86.F2.Prove.F7.KArgs.next V x x2 σ2 φ2 (⟨x.a.a, x.a.b, x.a.d⟩ : HHD)) (frame := F3)
    case hmem =>
      simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
      xent
    case h14 => exact h14
    case h15 => exact h15
    case hregs => exact ⟨zx32 hbx ha32, zx_cell hbw, h12, hla2, hlb2⟩
    case hrep => exact hrep2
    case hn => exact Nat.le_trans hΨ2 hφn
    case htop => exact Nat.le_trans hΨ2 hφt
    case hlo => exact hlim
    case hneed => exact hneedA
    case hacc => exact hacc.of_geom hG2
    case hxacc => trivial
    case harea => exact harea
    case hal => exact hal
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14t h15t hkept (by xanyL hm')))
    case hret =>
    intro s3 v3 σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    have hG3 : KGeom V x.x x3 := hG2.trans hgeo3
    have hX3 : x.σ.store.Ext σ3.store := hX2.trans hext3
    have hX3_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hext3 hX2_pk hext3_pk
    have hΨ3 : φ3 ≤ φ := Nat.le_trans hφ3 hΨ2
    have hΦ3 : φ3 ≤ x.φ := Nat.le_trans hφ3 hΦ2
    have hS := PropIrrel.pp_slow (e := x.e) (k := K x.fe n x.e) (d := x.a.d) hm1 hn1 hm2 hn2 hns hm3
    xrun hk
    any_goals (
      rename_i hb
      have hv := resB_true hres3 hb
      subst hv
      xend
      exact dl_retB V K PI LDS LR true σ3 x3 φ3 hsp (by omega) rfl (by first | rfl | exact hdf)
        ⟨rfl, hsv.1, hsv.2.1, hsv.2.2, h14t, h15t⟩ hkept (hM'.trans (RM.ite_true hS)) rfl hrep3 hG3 hX3 hΦ3 hX3_pk
        (bw := bw) (dw := dw) (by simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell]; xsep hm))
    rename_i hb
    have hv := resB_false hres3 hb
    subst hv
    xcut (.spi0 σ3 x3 φ3 bw dw)
    · refine ⟨?_, hM'.trans (RM.ite_false hS), hbx, hbw, hia2.ext hext3, hib2.ext hext3⟩
      unfold InPre
      exact ⟨hsp, by first | rfl | exact hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
        Nat.le_trans hΨ3 hφn, Nat.le_trans hΨ3 hφt, hΦ3, hrep3, hacc, hG3, hX3, hX3_pk⟩
    · simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell]
      xsep hm)

end ConLecheX86.F2.Prove.F7.V13.DefeqLazy
