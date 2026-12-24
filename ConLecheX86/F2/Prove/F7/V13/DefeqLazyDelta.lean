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
/-- **The region at `defeq_lazy__q2c`**: `lazy_delta`, `rcx` and `r8` each 0 or the spine head of its side; a
verdict returns; on `.unknown a₁ b₁` (the spine heads in `r8`, `r9`) a head `a₁` that is not a projection node goes
to `defeq_lazy__np` with `defeq_proj_pair`'s answer `false` from its model; otherwise `defeq_proj_pair` is called:
`true` returns, `false` jumps to `defeq_lazy__full` (`a₁` is its own head, a projection). -/
theorem r_q2c {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (hld : (rmC V { regs := fun σ x t => HHD.regs σ x t ∧ ConLecheX86.F2.Prove.F7.Arm.HeadZ σ x.a t.regs.rcx.toBitVec ∧
        ConLecheX86.F2.Prove.F7.Arm.HeadZ σ x.b t.regs.r8.toBitVec, res := resLazyH2 }
      (fun x fe e => LR e (K fe n e) fe x.d x.a x.b) (min n (fuelTop - 1))).Meets 0 (Kraken.Labels.label! "lazy_delta"))
    (hpp : (armC V K (fun e k fe => M3c.defeqProjPairGHF2 k fe (LDS e k fe)) n).Meets 0
      (Kraken.Labels.label! "defeq_proj_pair"))
    (x : KArgs V HHD) (hxt : x.φ < fuelTop) (R : SepProp) (ra : Int64) (t : MachineData) (σ : RState) (xi : KImg V) (φ : Nat)
    (a b : Handle) (bw : BitVec 32) (dw : BitVec 64) :
    (cuts V K PI LDS LR n x R ra t).Region ((lazyNeC V K PI LDS LR n).Outcome 0 x R ra t) (.q2c σ xi φ a b bw dw) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim, hφn, hφt, hφx, hrep,
    hacc, hG, hX, hX_pk⟩, hM, hbx, hbw, hla, hlb, hzc, hz8⟩ := hpre
  have ha32 : a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  have hneed : x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
  simp only [InMemB, FrameB]
  xrun hk
  xcallK hld with (ConLecheX86.F2.Prove.F7.KArgs.next V x xi σ φ (⟨a, b, x.a.d⟩ : HHD)) (frame := F1)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨⟨zx32 hbx ha32, zx_cell hbw, h12, hla, hlb⟩, hzc, hz8⟩
  case hrep => exact hrep
  case hn => exact Nat.le_min.mpr ⟨hφn, Nat.le_sub_one_of_lt (Nat.lt_of_le_of_lt hφx hxt)⟩
  case htop => exact hφt
  case hlo => exact hlim
  case hneed => exact hneed
  case hacc => exact hacc.of_geom hG
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14t h15t hkept (by xanyL hm')))
  case hret =>
  intro s1 r1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
  simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
  have hG1 : KGeom V x.x x1 := hG.trans hgeo1
  have hX1 : x.σ.store.Ext σ1.store := hX.trans hext1
  have hX1_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hX hext1 hX_pk hext1_pk
  have hΨ1 : φ1 ≤ φ := hφ1
  have hΦ1 : φ1 ≤ x.φ := Nat.le_trans hφ1 hφx
  xrun hk
  any_goals (
    obtain ⟨v1, rfl, hrax1⟩ := lazy_verdict2 hres1 (by assumption)
    xend
    exact dl_retB V K PI LDS LR v1 σ1 x1 φ1 hsp (by omega) rfl (by first | rfl | exact hdf)
      ⟨rfl, hsv.1, hsv.2.1, hsv.2.2, h14t, h15t⟩ hkept (hM.trans (tailL_verdict hm1)) hrax1 hrep1 hG1 hX1 hΦ1 hX1_pk
        (bw := bw) (dw := dw) (by simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell]; xsep hm))
  obtain ⟨a₁, b₁, rfl, hrdi1, hrdx1, ha1, hb1, hla1, hlb1, hha1, hhb1⟩ := lazy_unknown2 hres1 (by assumption)
  have hM1 : LzM V K PI LDS LR n x x.σ = tailU x.e (K x.fe n x.e) x.fe (LDS x.e (K x.fe n x.e) x.fe) x.a.d a₁ b₁ σ1 :=
    hM.trans (tailL_unknown hm1)
  have hza1 : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rdi.toBitVec)).toNat = a₁ := zx32 hrdi1 ha1
  have hzb1 : (BitVec.setWidth 32 s1.regs.rdx.toBitVec).toNat = b₁ := cell_of hrdx1 hb1
  obtain ⟨va1, hva1⟩ := Option.isSome_iff_exists.mp hla1
  obtain ⟨vb1, hvb1⟩ := Option.isSome_iff_exists.mp hlb1
  have htna1 := viewE_tag8 hrep1.1 hva1
  have hwa1 := viewE_span hrep1.1 hva1
  have hB : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := by rw [h15]; exact (hacc.of_geom hG1).1.2.1
  simp only [handle_eq] at hwa1
  rw [kc_split]
  rw [← h15]
  xrun hk
  any_goals (
    rename_i htag
    first | rw [hza1] at htag | skip
    have hnp : tagOf (.e va1) ≠ 11 := tag_of_ne htna1 htag (by decide)
    xcut (.np σ1 x1 φ1 a₁ b₁ (BitVec.setWidth 32 s1.regs.rdx.toBitVec) dw)
    · refine ⟨?_, hM1.trans (RM.ite_false (ProjPair.dpp_na hva1 hvb1 hnp)), hza1, hzb1, hla1, hlb1, hha1, hhb1⟩
      unfold InPre
      exact ⟨hsp, by first | rfl | exact hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
        Nat.le_trans hΨ1 hφn, Nat.le_trans hΨ1 hφt, hΦ1, hrep1, hacc, hG1, hX1, hX1_pk⟩
    · rw [h15, ← kc_split] at hm
      simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell]
      xsep hm)
  rename_i htagP
  first | rw [hza1] at htagP | skip
  have hpa : tagOf (.e va1) = 11 := tag_of_eq htna1 htagP (by decide)
  xcallK hpp with (ConLecheX86.F2.Prove.F7.KArgs.next V x x1 σ1 φ1 (⟨a₁, b₁, x.a.d⟩ : HHD)) (frame := F2)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    rw [h15, ← kc_split]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨hza1, zx_cell hzb1, h12, hla1, hlb1⟩
  case hrep => exact hrep1
  case hn => exact Nat.le_trans hΨ1 hφn
  case htop => exact Nat.le_trans hΨ1 hφt
  case hlo => exact hlim
  case hneed => exact hneed
  case hacc => exact hacc.of_geom hG1
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14t h15t hkept (by xanyL hm')))
  case hret =>
  intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
  simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
  have hG2 : KGeom V x.x x2 := hG1.trans hgeo2
  have hX2 : x.σ.store.Ext σ2.store := hX1.trans hext2
  have hX2_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 hext2 hX1_pk hext2_pk
  have hΨ2 : φ2 ≤ φ := Nat.le_trans hφ2 hΨ1
  have hΦ2 : φ2 ≤ x.φ := Nat.le_trans hφ2 hΦ1
  xrun hk
  any_goals (
    rename_i hb
    have hv := resB_true hres2 hb
    subst hv
    xend
    exact dl_retB V K PI LDS LR true σ2 x2 φ2 hsp (by omega) rfl (by first | rfl | exact hdf)
      ⟨rfl, hsv.1, hsv.2.1, hsv.2.2, h14t, h15t⟩ hkept (hM1.trans (RM.ite_true hm2)) rfl hrep2 hG2 hX2 hΦ2 hX2_pk
        (bw := BitVec.setWidth 32 s1.regs.rdx.toBitVec) (dw := dw) (by simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell]; xsep hm))
  rename_i hb
  have hv := resB_false hres2 hb
  subst hv
  have hv2 : σ2.store.viewE? a₁ = some va1 := hext2.viewE? hva1
  have hapA : Red.appFnS σ2.store a₁ = some a₁ := by
    rw [Red.appFnS, hv2]; cases va1 <;> first | rfl | exact absurd hpa (by decide) | simp [tagOf] at hpa
  have hPa : headIsProjH a₁ σ2 = .ok (true, σ2) := by
    rw [headIsProj_run hapA hv2]; cases va1 <;> first | rfl | exact absurd hpa (by decide) | simp [tagOf] at hpa
  obtain ⟨hb2, hfb2, -, hlb2⟩ := ConLecheX86.F2.Prove.F7.Arm.HeadR.ext hext2 hhb1
  obtain ⟨vb2, hvb2⟩ := Option.isSome_iff_exists.mp hlb2
  have hPb := headIsProj_run hfb2 hvb2
  xcut (.full σ2 x2 φ2 a₁ b₁ (BitVec.setWidth 32 s1.regs.rdx.toBitVec) dw)
  · refine ⟨?_, (hM1.trans (RM.ite_false hm2)).trans (tailP_full hPa hPb (Or.inl rfl)), hza1, hzb1,
      hla1.ext hext2, hlb1.ext hext2⟩
    unfold InPre
    exact ⟨hsp, by first | rfl | exact hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
      Nat.le_trans hΨ2 hφn, Nat.le_trans hΨ2 hφt, hΦ2, hrep2, hacc, hG2, hX2, hX2_pk⟩
  · simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell]
    xsep hm

set_option maxHeartbeats 4000000 in
/-- **The region at `defeq_lazy__np`**: the head tests on `r8` (the spine head of `a₁`) and `r9` (that of `b₁`),
which `lazy_delta` answered: a projection head goes to `defeq_lazy__full`, neither to `defeq_lazy__stuck`. -/
theorem r_np {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (σ : RState) (xi : KImg V) (φ : Nat) (a b : Handle)
    (bw : BitVec 32) (dw : BitVec 64) :
    (cuts V K PI LDS LR n x R ra t).Region ((lazyNeC V K PI LDS LR n).Outcome 0 x R ra t) (.np σ xi φ a b bw dw) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim, hφn, hφt, hφx, hrep,
    hacc, hG, hX, hX_pk⟩, hM, hbx, hbw, hla, hlb, hha, hhb⟩ := hpre
  obtain ⟨ha', hfa, hr8, hla'⟩ := hha
  obtain ⟨hb', hfb, hr9, hlb'⟩ := hhb
  obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp hla'
  obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp hlb'
  have htna := viewE_tag8 hrep.1 hva
  have htnb := viewE_tag8 hrep.1 hvb
  have hwa := viewE_span hrep.1 hva
  have hwb := viewE_span hrep.1 hvb
  have hPa := headIsProj_run hfa hva
  have hPb := headIsProj_run hfb hvb
  have hB : RdOK s.regs.r15.toBitVec (4 * xi.img.us.length) := by rw [h15]; exact (hacc.of_geom hG).1.2.1
  simp only [handle_eq] at hwa hwb hr8 hr9
  simp only [InMemB, FrameB]
  rw [kc_split, ← h15]
  xrun hk
  all_goals first
    |
      (rename_i htag
       rw [hr8] at htag
       have hp := isProj_of_tag htna htag
       xcut (.full σ xi φ a b bw dw)
       · refine ⟨?_, hM.trans (tailP_full hPa hPb (Or.inl hp)), hbx, hbw, hla, hlb⟩
         unfold InPre
         exact ⟨hsp, by first | rfl | exact hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
           hφn, hφt, hφx, hrep, hacc, hG, hX, hX_pk⟩
       · simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell, kc_split]
         try simp only [KnotWords, LimitCell, FuelCell, TowerCell] at hm
         rw [← h15]
         xsep hm)
    |
      (rename_i hta htb
       rw [hr8] at hta
       rw [hr9] at htb
       have hpa := notProj_of_tag htna hta
       have hpb := notProj_of_tag htnb htb
       rw [hpa] at hPa
       rw [hpb] at hPb
       xcut (.stuck σ xi φ a b bw dw)
       · refine ⟨?_, hM.trans (tailP_stuck hPa hPb), hbx, hbw, hla, hlb⟩
         unfold InPre
         exact ⟨hsp, by first | rfl | exact hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
           hφn, hφt, hφx, hrep, hacc, hG, hX, hX_pk⟩
       · simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell, kc_split]
         try simp only [KnotWords, LimitCell, FuelCell, TowerCell] at hm
         rw [← h15]
         xsep hm)
    |
      (rename_i hta htb
       rw [hr9] at htb
       have hq := isProj_of_tag htnb htb
       xcut (.full σ xi φ a b bw dw)
       · refine ⟨?_, hM.trans (tailP_full hPa hPb (Or.inr hq)), hbx, hbw, hla, hlb⟩
         unfold InPre
         exact ⟨hsp, by first | rfl | exact hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
           hφn, hφt, hφx, hrep, hacc, hG, hX, hX_pk⟩
       · simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell, kc_split]
         try simp only [KnotWords, LimitCell, FuelCell, TowerCell] at hm
         rw [← h15]
         xsep hm)

end ConLecheX86.F2.Prove.F7.V13.DefeqLazy
