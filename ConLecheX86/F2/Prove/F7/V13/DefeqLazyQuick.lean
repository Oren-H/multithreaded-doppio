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
/-- **The region at `defeq_lazy__pz2_c`**: the cheap `whnf_core` of the second side, called, the first side's
answer `a` in `rbx`; an application and a node that is none, and two different application
nodes, go to `defeq_lazy__q2n` with `quick_defeq`'s answer `none` from its model; any other pair to `defeq_lazy__q2`. -/
theorem r_pz2c {k : Nat} (hk : XInfixAt code k) (n : Nat) (hK : KnotMeets V K n)
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (σ : RState) (xi : KImg V) (φ : Nat)
    (a : Handle) (bw : BitVec 32) (dw : BitVec 64) :
    (cuts V K PI LDS LR n x R ra t).Region ((lazyNeC V K PI LDS LR n).Outcome 0 x R ra t) (.pz2c σ xi φ a bw dw) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim, hφn, hφt, hφx, hrep,
    hacc, hG, hX, hX_pk⟩, hM, hbx, hbw, hla, hlb⟩ := hpre
  have ha32 : a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  have hneed : x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
  simp only [InMemB, FrameB]
  xrun hk
  xcallK hK.whnfCore with (ConLecheX86.F2.Prove.F7.KArgs.next V x xi σ φ (⟨x.a.b, true, x.a.d⟩ : HFD)) (frame := F2)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨zx_cell hbw, rfl, h12, hlb⟩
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
  intro s2 b' σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
  simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
  have hG2 : KGeom V x.x x2 := hG.trans hgeo2
  have hX2 : x.σ.store.Ext σ2.store := hX.trans hext2
  have hX2_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hX hext2 hX_pk hext2_pk
  have hΨ2 : φ2 ≤ φ := hφ2
  have hΦ2 : φ2 ≤ x.φ := Nat.le_trans hφ2 hφx
  have hb'32 : b' < 2 ^ 32 := hres2.2.lt32 hrep2.1.wf
  have hM3 : LzM V K PI LDS LR n x x.σ = st3 x.e (K x.fe n x.e) x.fe (LDS x.e (K x.fe n x.e) x.fe) (LR x.e (K x.fe n x.e) x.fe) x.a.d a b' σ2 :=
    hM.trans (st2b_run hm2)
  have hla' : LiveE σ2.store a := hla.ext hext2
  have hlb' : LiveE σ2.store b' := hres2.2
  have hcb : (BitVec.setWidth 32 s2.regs.rax.toBitVec).toNat = b' := cell_of hres2.1 hb'32
  obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp hla'
  obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp hlb'
  have htna := viewE_tag8 hrep2.1 hva
  have htnb := viewE_tag8 hrep2.1 hvb
  have hwa := viewE_span hrep2.1 hva
  have hwb := viewE_span hrep2.1 hvb
  have hB : WrOK s.regs.r15.toBitVec (4 * x2.img.us.length) := by rw [h15]; exact (hacc.of_geom hG2).1.2.1
  simp only [handle_eq] at hwa hwb
  have hr2 : s2.regs.rax.toBitVec.toNat = b' := hres2.1
  have hbR : s2.regs.rax.toBitVec.toNat < x2.img.us.length := by rw [hr2]; omega
  rw [kc_split]
  rw [← h15]
  xrun hk
  all_goals first
    |
      (rename_i hta htb hab
       rw [hbx] at hta
       rw [hr2] at htb
       have hne : a ≠ b' := ne_of_w32 hbx hr2 ha32 hb'32 hab
       have hqn := qd_apps (k := K x.fe n x.e) (d := x.a.d) hne hva hvb (tag_of_eq htna hta (by decide))
         (tag_of_eq htnb htb (by decide))
       xcut (.q2n σ2 x2 φ2 a b' (BitVec.setWidth 32 s2.regs.rax.toBitVec) dw)
       · refine ⟨?_, hM3.trans (RM.match_none hqn), hbx, hcb, hla', hlb'⟩
         unfold InPre
         exact ⟨hsp, by first | rfl | exact hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
           Nat.le_trans hΨ2 hφn, Nat.le_trans hΨ2 hφt, hΦ2, hrep2, hacc, hG2, hX2, hX2_pk⟩
       · rw [h15, ← kc_split] at hm
         simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell]
         xsep hm)
    |
      (rename_i hta htb
       rw [hbx] at hta
       rw [hr2] at htb
       have h5a : tagOf (.e va) = 5 := tag_of_eq htna hta (by decide)
       have h5b : tagOf (.e vb) ≠ 5 := tag_of_ne htnb htb (by decide)
       have hne : a ≠ b' := by
         rintro rfl
         rw [hva] at hvb
         cases hvb
         exact h5b h5a
       have hqn := QuickDefeq.qd_none (k := K x.fe n x.e) (d := x.a.d) hne hva hvb
         (Or.inr ⟨by rw [h5a]; exact fun h => h5b h.symm, by rw [h5a]; omega⟩)
       xcut (.q2n σ2 x2 φ2 a b' (BitVec.setWidth 32 s2.regs.rax.toBitVec) dw)
       · refine ⟨?_, hM3.trans (RM.match_none hqn), hbx, hcb, hla', hlb'⟩
         unfold InPre
         exact ⟨hsp, by first | rfl | exact hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
           Nat.le_trans hΨ2 hφn, Nat.le_trans hΨ2 hφt, hΦ2, hrep2, hacc, hG2, hX2, hX2_pk⟩
       · rw [h15, ← kc_split] at hm
         simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell]
         xsep hm)
    |
      (xcut (.q2 σ2 x2 φ2 a b' (BitVec.setWidth 32 s2.regs.rax.toBitVec) dw)
       · refine ⟨?_, hM3, hbx, hcb, hla', hlb'⟩
         unfold InPre
         exact ⟨hsp, by first | rfl | exact hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
           Nat.le_trans hΨ2 hφn, Nat.le_trans hΨ2 hφt, hΦ2, hrep2, hacc, hG2, hX2, hX2_pk⟩
       · rw [h15, ← kc_split] at hm
         simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell]
         xsep hm)

set_option maxHeartbeats 4000000 in
/-- **The region at `defeq_lazy__q2`**: the second `quick_defeq(a, b, d)`: an answer returns, `none` goes to
`defeq_lazy__q2n`. -/
theorem r_q2 {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (hq : (rmC V { regs := HHD.regs, res := resOB }
      (fun x fe e => quickDefEqHF2 (K fe n e) x.d x.a x.b) n).Meets 0 (Kraken.Labels.label! "quick_defeq"))
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (σ : RState) (xi : KImg V) (φ : Nat)
    (a b : Handle) (bw : BitVec 32) (dw : BitVec 64) :
    (cuts V K PI LDS LR n x R ra t).Region ((lazyNeC V K PI LDS LR n).Outcome 0 x R ra t) (.q2 σ xi φ a b bw dw) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim, hφn, hφt, hφx, hrep,
    hacc, hG, hX, hX_pk⟩, hM, hbx, hbw, hla, hlb⟩ := hpre
  have ha32 : a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  have hneed : x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
  simp only [InMemB, FrameB]
  xrun hk
  xcallK hq with (ConLecheX86.F2.Prove.F7.KArgs.next V x xi σ φ (⟨a, b, x.a.d⟩ : HHD)) (frame := F3)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨zx32 hbx ha32, zx_cell hbw, h12, hla, hlb⟩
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
  intro s3 q3 σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
  simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
  have hG3 : KGeom V x.x x3 := hG.trans hgeo3
  have hX3 : x.σ.store.Ext σ3.store := hX.trans hext3
  have hX3_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hX hext3 hX_pk hext3_pk
  have hΨ3 : φ3 ≤ φ := hφ3
  have hΦ3 : φ3 ≤ x.φ := Nat.le_trans hφ3 hφx
  xrun hk
  any_goals (
    rename_i hq3
    obtain ⟨v3, rfl, hrax3⟩ := rax_ob hres3 hq3
    xend
    exact dl_retB V K PI LDS LR v3 σ3 x3 φ3 hsp (by omega) rfl (by first | rfl | exact hdf)
      ⟨rfl, hsv.1, hsv.2.1, hsv.2.2, h14t, h15t⟩ hkept (hM.trans (RM.match_some hm3)) hrax3 hrep3 hG3 hX3 hΦ3 hX3_pk
        (bw := bw) (dw := dw) (by simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell]; xsep hm))
  rename_i hq3
  have hq3n := rax_ob2 hres3 hq3
  subst hq3n
  xcut (.q2n σ3 x3 φ3 a b bw dw)
  · refine ⟨?_, hM.trans (RM.match_none hm3), hbx, hbw, hla.ext hext3, hlb.ext hext3⟩
    unfold InPre
    exact ⟨hsp, by first | rfl | exact hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
      Nat.le_trans hΨ3 hφn, Nat.le_trans hΨ3 hφt, hΦ3, hrep3, hacc, hG3, hX3, hX3_pk⟩
  · simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell]
    xsep hm

set_option maxHeartbeats 4000000 in
/-- **The region at `defeq_lazy__q2n`**: no spine head is known: `rcx` and `r8` are cleared, on at
`defeq_lazy__q2c`. -/
theorem r_q2n {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (σ : RState) (xi : KImg V) (φ : Nat)
    (a b : Handle) (bw : BitVec 32) (dw : BitVec 64) :
    (cuts V K PI LDS LR n x R ra t).Region ((lazyNeC V K PI LDS LR n).Outcome 0 x R ra t) (.q2n σ xi φ a b bw dw) := by
  xenter hk
  obtain ⟨hin, hM, hbx, hbw, hla, hlb⟩ := hpre
  simp only [InMemB, FrameB]
  xrun hk
  xcut (.q2c σ xi φ a b bw dw)
  · exact ⟨hin, hM, hbx, hbw, hla, hlb, headZ_of_zero (by first | rfl | simp), headZ_of_zero (by first | rfl | simp)⟩
  · simp only [InMemB, FrameB]
    xsep hm

end ConLecheX86.F2.Prove.F7.V13.DefeqLazy
