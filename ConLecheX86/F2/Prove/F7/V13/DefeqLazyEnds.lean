import ConLecheX86.F2.Prove.F7.V13.DefeqLazyCuts
import ConLecheX86.F2.Prove.F7.DefeqLazy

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
theorem r_full {k : Nat} (hk : XInfixAt code k) (n : Nat) (hK : KnotMeets V K n)
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (σ : RState) (xi : KImg V) (φ : Nat) (a b : Handle) (bw : BitVec 32) (dw : BitVec 64) :
    (cuts V K PI LDS LR n x R ra t).Region ((lazyNeC V K PI LDS LR n).Outcome 0 x R ra t) (.full σ xi φ a b bw dw) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim, hφn, hφt, hφx, hrep,
    hacc, hG, hX, hX_pk⟩, hM, hbx, hbw, hla, hlb⟩ := hpre
  have ha32 : a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  have hneed : x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
  simp only [InMemB, FrameB]
  xrun hk
  xcallK hK.whnfCore with (ConLecheX86.F2.Prove.F7.KArgs.next V x xi σ φ (⟨a, false, x.a.d⟩ : HFD)) (frame := F1)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨zx32 hbx ha32, rfl, h12, hla⟩
  case hrep => exact hrep
  case hn => exact hφn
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
  intro s1 a₂ σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
  simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
  have hG1 : KGeom V x.x x1 := hG.trans hgeo1
  have hX1 : x.σ.store.Ext σ1.store := hX.trans hext1
  have hX1_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hX hext1 hX_pk hext1_pk
  have hΦ1 : φ1 ≤ φ := hφ1
  have ha₂32 : a₂ < 2 ^ 32 := hres1.2.lt32 hrep1.1.wf
  xrun hk
  xcallK hK.whnfCore with (ConLecheX86.F2.Prove.F7.KArgs.next V x x1 σ1 φ1 (⟨b, false, x.a.d⟩ : HFD)) (frame := F2)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨zx_cell hbw, rfl, h12, hlb.ext hext1⟩
  case hrep => exact hrep1
  case hn => exact Nat.le_trans hΦ1 hφn
  case htop => exact Nat.le_trans hΦ1 hφt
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
  intro s2 b₂ σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
  simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
  have hG2 : KGeom V x.x x2 := hG1.trans hgeo2
  have hX2 : x.σ.store.Ext σ2.store := hX1.trans hext2
  have hX2_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 hext2 hX1_pk hext2_pk
  have hΦ2 : φ2 ≤ φ := Nat.le_trans hφ2 hΦ1
  have hb₂32 : b₂ < 2 ^ 32 := hres2.2.lt32 hrep2.1.wf
  have hla2 : LiveE σ2.store a₂ := hres1.2.ext hext2
  have hr1 : s1.regs.rax.toBitVec.toNat = a₂ := hres1.1
  have hr2 : s2.regs.rax.toBitVec.toNat = b₂ := hres2.1
  xrun hk
  ·
    rename_i hc
    have hne : a₂ ≠ a := ne_of_w32 hr1 hbx ha₂32 ha32 hc
    have hR : tailF x.e (K x.fe n x.e) x.fe x.a.d a b σ = (K x.fe n x.e).defeq x.a.d a₂ b₂ σ2 :=
      tailF_restart hm1 hm2 (Or.inl hne)
    xcut (.restart σ2 x2 φ2 a₂ b₂ (BitVec.setWidth 32 s1.regs.rax.toBitVec) bw dw)
    · refine ⟨?_, hM.trans hR, cell_of hr1 ha₂32, hr2, hla2, hres2.2⟩
      unfold InPre
      exact ⟨hsp, by first | rfl | exact hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
        Nat.le_trans hΦ2 hφn, Nat.le_trans hΦ2 hφt, Nat.le_trans hΦ2 hφx, hrep2, hacc, hG2, hX2, hX2_pk⟩
    · simp only [InMemR, KnotWords, LimitCell, FuelCell, TowerCell]
      xsep hm
  ·
    rename_i hc1 hc2
    have hea : a₂ = a := (w32_eq_iff hr1 hbx ha₂32 ha32).1 hc1
    have heb : b₂ = b := eq_of_cell hr2 hbw hb₂32 hc2
    rw [hea] at hm1
    rw [heb] at hm2
    have hS : tailF x.e (K x.fe n x.e) x.fe x.a.d a b σ = M3c.defeqStuckHF2 x.e (K x.fe n x.e) x.fe x.a.d a b σ2 :=
      tailF_stuck hm1 hm2
    xcut (.stuck σ2 x2 φ2 a b bw dw)
    · refine ⟨?_, hM.trans hS, hbx, hbw, hla.ext (hext1.trans hext2), hlb.ext (hext1.trans hext2)⟩
      unfold InPre
      exact ⟨hsp, by first | rfl | exact hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
        Nat.le_trans hΦ2 hφn, Nat.le_trans hΦ2 hφt, Nat.le_trans hΦ2 hφx, hrep2, hacc, hG2, hX2, hX2_pk⟩
    · simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell]
      xsep hm
  ·
    rename_i _ hc
    have hne : b₂ ≠ b := ne_of_cell hr2 hbw hb₂32 hc
    have hR : tailF x.e (K x.fe n x.e) x.fe x.a.d a b σ = (K x.fe n x.e).defeq x.a.d a₂ b₂ σ2 :=
      tailF_restart hm1 hm2 (Or.inr hne)
    xcut (.restart σ2 x2 φ2 a₂ b₂ (BitVec.setWidth 32 s1.regs.rax.toBitVec) bw dw)
    · refine ⟨?_, hM.trans hR, cell_of hr1 ha₂32, hr2, hla2, hres2.2⟩
      unfold InPre
      exact ⟨hsp, by first | rfl | exact hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
        Nat.le_trans hΦ2 hφn, Nat.le_trans hΦ2 hφt, Nat.le_trans hΦ2 hφx, hrep2, hacc, hG2, hX2, hX2_pk⟩
    · simp only [InMemR, KnotWords, LimitCell, FuelCell, TowerCell]
      xsep hm

set_option maxHeartbeats 4000000 in
/-- **The region at `defeq_lazy__restart`**: the arguments `(a, b, d)` set, the frame given back, the tail jump to
`defeq` (the knot's `defeq` at rank `n`), whose outcome is `defeq_lazy`'s. -/
theorem r_restart {k : Nat} (hk : XInfixAt code k) (n : Nat) (hK : KnotMeets V K n)
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (σ : RState) (xi : KImg V) (φ : Nat) (a b : Handle)
    (sw bw : BitVec 32) (dw : BitVec 64) :
    (cuts V K PI LDS LR n x R ra t).Region ((lazyNeC V K PI LDS LR n).Outcome 0 x R ra t) (.restart σ xi φ a b sw bw dw) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim, hφn, hφt, hφx, hrep,
    hacc, hG, hX, hX_pk⟩, hM, hsw', hax, hla, hlb⟩ := hpre
  have ha32 : a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  obtain ⟨ht, he40, hal40, h48⟩ := ConLecheX86.F2.Prove.F7.DefeqLazy.up40 hsp hal
  have hdq : (rmC V { regs := HHD.regs, res := resB } (fun x fe e => (K fe n e).defeq x.d x.a x.b) n).Meets 0
      (Kraken.Labels.label! "defeq") := hK.defeq
  simp only [InMemR]
  xrun hk
  refine ConLecheX86.Hand.Prove.F7.KTailNext.tail_exit_next V hdq x xi σ φ (⟨a, b, x.a.d⟩ : HHD)
    (fun st h => Or.inl h) ?tmem ?trsp ⟨rfl, hsv.1, hsv.2.1, hsv.2.2, h14t, h15t⟩ (by first | rfl | exact hdf) ?tal ?targs
    ?tacc hM hG hX hφx hX_pk rfl rfl rfl
  case tmem =>
    intro mm hmm
    refine frame_back V (bw := bw) (dw := dw) (t := t) (by omega) (by omega) ?_
    simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell] at hmm ⊢
    xsep hmm
  case trsp =>
    first | exact UInt64.toBitVec_inj.mp ht.symm | exact Int64.toBitVec_inj.mp ht.symm
  case tal => exact hal40
  case targs =>
    refine ⟨h14, h15, ⟨zx_cell hsw', zx32 hax hb32, h12, hla, hlb⟩, hrep, hφn, hφt, hlim, ?_⟩
    show x.lo.toNat + 0 ≤ (s.regs.rsp.toBitVec + 40#64).toNat
    omega
  case tacc =>
    exact ⟨hacc.of_geom hG, trivial, ConLecheX86.F2.Prove.F7.DefeqLazy.area_up hlo8 h48 harea hsw⟩

set_option maxHeartbeats 4000000 in
/-- **The region at `defeq_lazy__stuck`**: the arguments `(a, b, d)` set, the frame given back, the tail jump to
`defeq_stuck`, whose outcome is `defeq_lazy`'s. -/
theorem r_stuck {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (hst : (armC V K M3c.defeqStuckHF2 n).Meets 0 (Kraken.Labels.label! "defeq_stuck"))
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (σ : RState) (xi : KImg V) (φ : Nat) (a b : Handle) (bw : BitVec 32) (dw : BitVec 64) :
    (cuts V K PI LDS LR n x R ra t).Region ((lazyNeC V K PI LDS LR n).Outcome 0 x R ra t) (.stuck σ xi φ a b bw dw) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim, hφn, hφt, hφx, hrep,
    hacc, hG, hX, hX_pk⟩, hM, hbx, hbw, hla, hlb⟩ := hpre
  have ha32 : a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  obtain ⟨ht, he40, hal40, h48⟩ := ConLecheX86.F2.Prove.F7.DefeqLazy.up40 hsp hal
  simp only [InMemB, FrameB]
  xrun hk
  refine ConLecheX86.Hand.Prove.F7.KTailNext.tail_exit_next V hst x xi σ φ (⟨a, b, x.a.d⟩ : HHD)
    (fun st h => Or.inl h) ?tmem ?trsp ⟨rfl, hsv.1, hsv.2.1, hsv.2.2, h14t, h15t⟩ (by first | rfl | exact hdf) ?tal ?targs
    ?tacc hM hG hX hφx hX_pk rfl rfl rfl
  case tmem =>
    intro mm hmm
    refine frame_back V (bw := bw) (dw := dw) (t := t) (by omega) (by omega) ?_
    simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell] at hmm ⊢
    xsep hmm
  case trsp =>
    first | exact UInt64.toBitVec_inj.mp ht.symm | exact Int64.toBitVec_inj.mp ht.symm
  case tal => exact hal40
  case targs =>
    refine ⟨h14, h15, ⟨zx32 hbx ha32, zx_cell hbw, h12, hla, hlb⟩, hrep, hφn, hφt, hlim, ?_⟩
    show x.lo.toNat + 0 ≤ (s.regs.rsp.toBitVec + 40#64).toNat
    omega
  case tacc =>
    exact ⟨hacc.of_geom hG, trivial, ConLecheX86.F2.Prove.F7.DefeqLazy.area_up hlo8 h48 harea hsw⟩

end ConLecheX86.F2.Prove.F7.V13.DefeqLazy
