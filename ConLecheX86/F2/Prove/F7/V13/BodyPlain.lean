import ConLecheX86.F2.Prove.F7.V13.BodyModel

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.DefeqC

namespace ConLecheX86.F2.Prove.F7.V13.BodyM.Plain
open_if_ns ConLecheX86.Prove
open ConLecheX86.F2.Prove.F7.DefeqBody (t1T t2T hitA hitB secT body_t1 body_sec t1_none t1_some t2_none t2_some sec_t2 sec_lazy hitA_true hitA_false hitA_none hitB_true hitB_false hitB_none fv_true2 fv_false2 tower_ne tower_eq on_none on_some ob_none eq32 ne32 sub40_add add40_lits MidPre MidMem mid_ret)
open ConLecheX86.F2.Prove.F7.V13.BodyM

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)
  (PI : KnotH → EnvV → Nat → H → H → RM Bool) (LDS : Bool → KnotH → EnvV → Nat → H → H → RM DeltaStepH)
  (LR : Bool → KnotH → EnvV → Nat → H → H → RM LazyResH)

set_option maxHeartbeats 4000000 in
theorem r_lazy {k : Nat} (hk : XInfixAt DefeqBody.code k) (n : Nat)
    (hlz : (armNeC V K (fun e k fe => M3c.defeqLazyLHF2 e k fe (PI k fe) (LDS e k fe) (LR e k fe)) n).Meets 0
      (Kraken.Labels.label! "defeq_lazy"))
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (x' : KImg V) (σ' : RState) (φ' : Nat)
    (a' b' : Handle) :
    (cuts V K PI LDS LR n x R ra t).Region
      ((armC V K (fun e k fe => M3c.defeqBodyLH e k fe (M3c.defeqLazyLHF2 e k fe (PI k fe) (LDS e k fe) (LR e k fe))) n).Outcome 0 x R ra t)
      (.lazy false x' σ' φ' a' b') := by
  xenter hk
  obtain ⟨⟨hrsp, hs14, hs15, hdf, hkept, h14, h15, hbx, hbp, h12, hrep, hG, hX, hΦ, hX_pk, hφn, hφt, hla, hlb, hM,
    hlim, hcn, hslk, hal, hacc, harea, hsr, hsw⟩, hne⟩ := hpre
  simp only [MidMem]
  have ha32 : a' < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : b' < 2 ^ 32 := hlb.lt32 hrep.1.wf
  have hacc' := hacc.of_geom hG
  xrun hk
  xcallK hlz with (ConLecheX86.F2.Prove.F7.KArgs.next V x x' σ' φ' (⟨a', b', x.a.d⟩ : HHD)) (frame := F1)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨⟨zx32 hbx ha32, zx32 hbp hb32, h12, hla, hlb⟩, hne⟩
  case hrep => exact hrep
  case hn => exact Nat.le_trans hΦ hφn
  case htop => exact Nat.le_trans hΦ hφt
  case hlo => exact hlim
  case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hslk; lia
  case hacc => exact hacc'
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a'' s'' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' hs14 hs15 hkept (by xanyR hm')))
  case hret =>
  intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
  simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
  have hr1 : s1.regs.rax.toBitVec.toNat = v1.toNat := hres1
  xrun hk
  xend
  refine mid_ret V K PI LDS LR v1 σ1 x1 φ1 hrsp hcn (by unfold cStackSlack at hslk; lia) (by first | rfl | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl, hs14, hs15⟩ hkept (hM.trans hm1) hr1 hrep1 (hG.trans hgeo1)
    (hX.trans hext1) (Nat.le_trans hφ1 hΦ) (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX hext1 hX_pk hext1_pk) ?_
  simp only [MidMem]
  xsep hm

set_option maxHeartbeats 4000000 in
theorem r_second {k : Nat} (hk : XInfixAt DefeqBody.code k) (n : Nat) (hK : KnotMeets V K n)
    {nt na : Nat} (hnt : nt + 512 ≤ cStackSlack) (hna : na + 512 ≤ cStackSlack)
    (hct : (CtorT.ctorTargetNK V nt).Meets 0 (Kraken.Labels.label! "defeq_ctor_target"))
    (hca : (ctorAgainstK V na).Meets 0 (Kraken.Labels.label! "defeq_ctor_against"))
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (x' : KImg V) (σ' : RState) (φ' : Nat) :
    (cuts V K PI LDS LR n x R ra t).Region
      ((armC V K (fun e k fe => M3c.defeqBodyLH e k fe (M3c.defeqLazyLHF2 e k fe (PI k fe) (LDS e k fe) (LR e k fe))) n).Outcome 0 x R ra t)
      (.second false x' σ' φ') := by
  xenter hk
  obtain ⟨⟨hrsp, hs14, hs15, hdf, hkept, h14, h15, hbx, hbp, h12, hrep, hG, hX, hΦ, hX_pk, hφn, hφt, hla, hlb, hM,
    hlim, hcn, hslk, hal, hacc, harea, hsr, hsw⟩, hgate, hne⟩ := hpre
  simp only [MidMem]
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  xrun hk
  xcallK hct with (ConLecheX86.F2.Prove.F7.KArgs.next V x x' σ' φ' (x.a.a : Handle)) (frame := F1)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨⟨zx32 hbx ha32, hla⟩, hgate.2.1⟩
  case hrep => exact hrep
  case hn => exact Nat.le_trans hΦ hφt
  case htop => exact Nat.le_trans hΦ hφt
  case hlo => exact hlim
  case hneed =>
    show x.lo.toNat + nt + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hslk hnt; lia
  case hacc => exact hacc.of_geom hG
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a'' s'' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' hs14 hs15 hkept (by xanyR hm')))
  case hret =>
  intro s1 oc σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
  simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
  have hct1 : ctorTargetH x.fe x.a.a σ' = .ok (oc, σ1) := hm1
  have hG1 : KGeom V x.x x1 := hG.trans hgeo1
  have hX1 : x.σ.store.Ext σ1.store := hX.trans hext1
  have hX1_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX hext1 hX_pk hext1_pk)
  have hΦ1 : φ1 ≤ x.φ := Nat.le_trans hφ1 hΦ
  xrun hk
  ·
    rename_i hz
    have hv1 := on_none (σ := σ1) hres1 hz
    subst hv1
    xcut (.lazy false x1 σ1 φ1 x.a.a x.a.b)
    · exact ⟨⟨hrsp, hs14, hs15, by first | rfl | exact hdf, hkept, h14, h15, hbx, hbp, h12, hrep1, hG1, hX1, hΦ1, hX1_pk,
        hφn, hφt, hla.ext hext1, hlb.ext hext1, hM.trans (t2_none hct1), hlim, hcn, hslk, hal, hacc, harea, hsr,
        hsw⟩, hne⟩
    · simp only [MidMem]
      xsep hm
  rename_i hz
  obtain ⟨c, rfl, hc1, hc32⟩ := on_some (σ := σ1) hres1 hz
  xcallK hK.whnf with (ConLecheX86.F2.Prove.F7.KArgs.next V x x1 σ1 φ1 (⟨x.a.b, x.a.d⟩ : HD)) (frame := F2)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨zx32 hbp hb32, h12, hlb.ext hext1⟩
  case hrep => exact hrep1
  case hn => exact Nat.le_trans hΦ1 (Nat.le_trans hφn (Nat.min_le_left _ _))
  case htop => exact Nat.le_trans hΦ1 hφt
  case hlo => exact hlim
  case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hslk; lia
  case hacc => exact hacc.of_geom hG1
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a'' s'' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' hs14 hs15 hkept (by xanyR hm')))
  case hret =>
  intro s2 w σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
  simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
  have hw2 : (K x.fe n x.e).whnf x.a.d x.a.b σ1 = .ok (w, σ2) := hm2
  have hG2 : KGeom V x.x x2 := hG1.trans hgeo2
  have hX2 : x.σ.store.Ext σ2.store := hX1.trans hext2
  have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 hext2 hX1_pk hext2_pk)
  have hΦ2 : φ2 ≤ x.φ := Nat.le_trans hφ2 hΦ1
  have hrw : s2.regs.rax.toBitVec.toNat = w := hres2.1
  have hlw : LiveE σ2.store w := hres2.2
  have hw32 : w < 2 ^ 32 := hlw.lt32 hrep2.1.wf
  xrun hk
  xcallK hca with (ConLecheX86.F2.Prove.F7.KArgs.next V x x2 σ2 φ2 (⟨c, w⟩ : CW)) (frame := F3)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs =>
    first
      | exact ⟨zx32 hc1 hc32, zx32 hrw hw32, hlw, hc32⟩
      | exact ⟨zx32 hc1 hc32, zx32 hrw hw32, hlw⟩
  case hrep => exact hrep2
  case hn => exact Nat.le_trans hΦ2 hφt
  case htop => exact Nat.le_trans hΦ2 hφt
  case hlo => exact hlim
  case hneed =>
    show x.lo.toNat + na + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hslk hna; lia
  case hacc => exact hacc.of_geom hG2
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a'' s'' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' hs14 hs15 hkept (by xanyR hm')))
  case hret =>
  intro s3 ob σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
  simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
  have hca3 : ctorHeadAgainstH x.fe c w σ2 = .ok (ob, σ3) := hm3
  have hG3 : KGeom V x.x x3 := hG2.trans hgeo3
  have hX3 : x.σ.store.Ext σ3.store := hX2.trans hext3
  have hX3_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hext3 hX2_pk hext3_pk)
  have hΦ3 : φ3 ≤ x.φ := Nat.le_trans hφ3 hΦ2
  have hr3 : s3.regs.rax.toBitVec.toNat = obCode ob := hres3
  have hX3' : σ1.store.Ext σ3.store := Store.Ext.trans hext2 hext3
  have hX3'_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2 hext3 hext2_pk hext3_pk)
  xrun hk
  ·
    rename_i h2
    have hv := ob_none hr3 h2
    subst hv
    xcut (.lazy false x3 σ3 φ3 x.a.a x.a.b)
    · exact ⟨⟨hrsp, hs14, hs15, by first | rfl | exact hdf, hkept, h14, h15, hbx, hbp, h12, hrep3, hG3, hX3, hΦ3, hX3_pk,
        hφn, hφt, (hla.ext hext1).ext hX3', (hlb.ext hext1).ext hX3', hM.trans ((t2_some hct1).trans
          (hitB_none hw2 hca3)), hlim, hcn, hslk, hal, hacc, harea, hsr, hsw⟩, hne⟩
    · simp only [MidMem]
      xsep hm
  ·
    rename_i h2 _ h0 heq
    obtain ⟨bb, rfl, hrb⟩ := ProofIrrel.rax_ob hr3 h2
    have hbb := resB_true hrb h0
    subst hbb
    have hnw : x.a.a ≠ w := ne32 hbx hrw heq
    xcut (.lazy false x3 σ3 φ3 x.a.a w)
    · exact ⟨⟨hrsp, hs14, hs15, by first | rfl | exact hdf, hkept, h14, h15, hbx, zx32 hrw hw32, h12, hrep3, hG3,
        hX3, hΦ3, hX3_pk, hφn, hφt, (hla.ext hext1).ext hX3', hlw.ext hext3, hM.trans ((t2_some hct1).trans
          (hitB_true hw2 hca3)), hlim, hcn, hslk, hal, hacc, harea, hsr, hsw⟩, hnw⟩
    · simp only [MidMem]
      xsep hm
  ·
    rename_i h2 _ h0
    obtain ⟨bb, rfl, hrb⟩ := ProofIrrel.rax_ob hr3 h2
    have hbb := resB_false hrb h0
    subst hbb
    xend
    refine mid_ret V K PI LDS LR false σ3 x3 φ3 hrsp hcn (by unfold cStackSlack at hslk; lia) (by first | rfl | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
      (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl, hs14, hs15⟩ hkept
      (hM.trans ((t2_some hct1).trans (hitB_false hw2 hca3))) hrb hrep3 hG3 hX3 hΦ3 hX3_pk ?_
    simp only [MidMem]
    xsep hm
  ·
    rename_i h2 _ h0 heq
    obtain ⟨bb, rfl, hrb⟩ := ProofIrrel.rax_ob hr3 h2
    have hbb := resB_true hrb h0
    subst hbb
    have hwa : x.a.a = w := eq32 hbx hrw ha32 hw32 heq
    subst hwa
    xend
    refine mid_ret V K PI LDS LR true σ3 x3 φ3 hrsp hcn (by unfold cStackSlack at hslk; lia) (by first | rfl | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
      (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl, hs14, hs15⟩ hkept
      (hM.trans ((t2_some hct1).trans ((hitB_true hw2 hca3).trans (lazy_refl σ3)))) (by first | rfl | decide) hrep3 hG3 hX3 hΦ3
      hX3_pk ?_
    simp only [MidMem]
    xsep hm

set_option maxHeartbeats 4000000 in
theorem r_full {k : Nat} (hk : XInfixAt DefeqBody.code k) (n : Nat) (hK : KnotMeets V K n)
    {nt na : Nat} (hnt : nt + 512 ≤ cStackSlack) (hna : na + 512 ≤ cStackSlack)
    (hct : (CtorT.ctorTargetNK V nt).Meets 0 (Kraken.Labels.label! "defeq_ctor_target"))
    (hca : (ctorAgainstK V na).Meets 0 (Kraken.Labels.label! "defeq_ctor_against"))
    (x : KArgs V HHD) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts V K PI LDS LR n x R ra t).Region
      ((armC V K (fun e k fe => M3c.defeqBodyLH e k fe (M3c.defeqLazyLHF2 e k fe (PI k fe) (LDS e k fe) (LR e k fe))) n).Outcome 0 x R ra t)
      (.full false) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨⟨hdi, hsi, hdx, hla, hlb⟩, hab⟩, hrep, hφn, hφt, hlim, -⟩,
    ⟨hacc, -, harea⟩⟩, hgate⟩ := hpre
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  simp only [EntMem]
  rw [← h14]
  xrun hk
  ·
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end V Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept (by xanyR hm)
  ·
    rename_i hg
    have hge : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hg; exact hg
    have h40 : x.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlim; lia
    have h48 : x.lo.toNat + 48 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlim; lia
    rw [memRegion_split_below (n := 40) h40]
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by lia)
    have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15]; exact hacc.1.2.1
    obtain ⟨nva, hnva⟩ := Option.isSome_iff_exists.mp hla
    have hwa := viewE_span hrep.1 hnva
    have hza : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.a.a := zx32 hdi ha32
    simp only [handle_eq] at hwa ha32 hb32
    have hBr : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := hB
    have hza' := hza
    have hzb : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat = x.a.b := zx32 hsi hb32
    have hr40 : (s.regs.rsp.toBitVec - 40#64).toNat = s.regs.rsp.toBitVec.toNat - 40 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 40#64 - 8#64) := by
      have := harea.below (n := 48) h48
      rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 40#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    have hrsp40 : s.regs.rsp.toBitVec - 40#64 + 40#64 = t.regs.rsp.toBitVec := by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hn40 : (s.regs.rsp.toBitVec - 40#64).toNat + 40 = t.regs.rsp.toBitVec.toNat := by
      rw [hr40, ← hsp]; lia
    have hslk : x.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat := by rw [← hsp]; lia
    have hal40 : (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0 := by rw [hr40]; lia
    obtain ⟨hbx, hbp, h12, h13, hs14, hs15⟩ := hsaved
    have hM : M3c.defeqBodyLH x.e (K x.fe n x.e) x.fe (M3c.defeqLazyLHF2 x.e (K x.fe n x.e) x.fe (PI (K x.fe n x.e) x.fe) (LDS x.e (K x.fe n x.e) x.fe) (LR x.e (K x.fe n x.e) x.fe)) x.a.d x.a.a
        x.a.b x.σ = t1T x.e (K x.fe n x.e) x.fe (PI (K x.fe n x.e) x.fe) (LDS x.e (K x.fe n x.e) x.fe) (LR x.e (K x.fe n x.e) x.fe) x.a.d x.a.a x.a.b x.σ :=
      body_t1 hab (by rw [hgate.1, hgate.2.1]; rfl)
    obtain ⟨e40, e32, e24, e16, e8⟩ := sub40_add s.regs.rsp.toBitVec
    xrun hk
    xcallK hct with (ConLecheX86.F2.Prove.F7.KArgs.next V x x.x x.σ x.φ (x.a.b : Handle)) (frame := F1)
    case hmem =>
      simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      rw [← h14, hr40]
      xent
    case h14 => exact h14
    case h15 => exact h15
    case hregs => exact ⟨⟨hzb, hlb⟩, hgate.2.2⟩
    case hrep => exact hrep
    case hn => exact hφt
    case htop => exact hφt
    case hlo => exact hlim
    case hneed =>
      show x.lo.toNat + nt + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat; rw [hr40]; unfold cStackSlack at hlim hnt; lia
    case hacc => exact hacc
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal40
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a'' s'' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' hs14 hs15 hkept (by xanyR hm')))
    case hret =>
    intro s1 oc σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    rw [← h14]
    have hct1 : ctorTargetH x.fe x.a.b x.σ = .ok (oc, σ1) := hm1
    have hG1 : KGeom V x.x x1 := hgeo1
    have hX1 : x.σ.store.Ext σ1.store := hext1
    have hX1_pk := hext1_pk
    have hΦ1 : φ1 ≤ x.φ := hφ1
    xrun hk
    ·
      rename_i hz
      have hv1 := on_none (σ := σ1) hres1 hz
      subst hv1
      xcut (.second false x1 σ1 φ1)
      · refine ⟨⟨hrsp40, hs14, hs15, by first | rfl | exact hdf, hkept, h14, h15, hza, hzb, hdx, hrep1, hG1, hX1, hΦ1, hX1_pk,
          hφn, hφt, hla.ext hX1, hlb.ext hX1, (hM.trans (t1_none hct1)).trans (sec_t2 (by rw [hgate.1, (gate_ext hX1 hla hlb hgate).2.2]; rfl)),
          hlim, hn40, hslk, hal40, hacc, harea', hsr, hsw⟩, gate_ext hX1 hla hlb hgate, hab⟩
      · simp only [MidMem]
        rw [← hbx, ← hbp, ← h12, ← h13, ← h14, e40, e32, e24, e16, e8]
        xsep hm
    rename_i hz
    obtain ⟨c, rfl, hc1, hc32⟩ := on_some (σ := σ1) hres1 hz
    xcallK hK.whnf with (ConLecheX86.F2.Prove.F7.KArgs.next V x x1 σ1 φ1 (⟨x.a.a, x.a.d⟩ : HD)) (frame := F2)
    case hmem =>
      simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      rw [← h14, hr40]
      xent
    case h14 => exact h14
    case h15 => exact h15
    case hregs => exact ⟨hza, hdx, hla.ext hX1⟩
    case hrep => exact hrep1
    case hn => exact Nat.le_trans hΦ1 (Nat.le_trans hφn (Nat.min_le_left _ _))
    case htop => exact Nat.le_trans hΦ1 hφt
    case hlo => exact hlim
    case hneed => show x.lo.toNat + 0 + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat; rw [hr40]; unfold cStackSlack at hlim; lia
    case hacc => exact hacc.of_geom hG1
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal40
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a'' s'' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' hs14 hs15 hkept (by xanyR hm')))
    case hret =>
    intro s2 w σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
    simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    rw [← h14]
    have hw2 : (K x.fe n x.e).whnf x.a.d x.a.a σ1 = .ok (w, σ2) := hm2
    have hG2 : KGeom V x.x x2 := hG1.trans hgeo2
    have hX2 : x.σ.store.Ext σ2.store := hX1.trans hext2
    have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 hext2 hX1_pk hext2_pk)
    have hΦ2 : φ2 ≤ x.φ := Nat.le_trans hφ2 hΦ1
    have hrw : s2.regs.rax.toBitVec.toNat = w := hres2.1
    have hlw : LiveE σ2.store w := hres2.2
    have hw32 : w < 2 ^ 32 := hlw.lt32 hrep2.1.wf
    xrun hk
    xcallK hca with (ConLecheX86.F2.Prove.F7.KArgs.next V x x2 σ2 φ2 (⟨c, w⟩ : CW)) (frame := F3)
    case hmem =>
      simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      rw [← h14, hr40]
      xent
    case h14 => exact h14
    case h15 => exact h15
    case hregs =>
      first
        | exact ⟨zx32 hc1 hc32, zx32 hrw hw32, hlw, hc32⟩
        | exact ⟨zx32 hc1 hc32, zx32 hrw hw32, hlw⟩
    case hrep => exact hrep2
    case hn => exact Nat.le_trans hΦ2 hφt
    case htop => exact Nat.le_trans hΦ2 hφt
    case hlo => exact hlim
    case hneed =>
      show x.lo.toNat + na + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat; rw [hr40]; unfold cStackSlack at hlim hna; lia
    case hacc => exact hacc.of_geom hG2
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal40
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a'' s'' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' hs14 hs15 hkept (by xanyR hm')))
    case hret =>
    intro s3 ob σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
    simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    rw [← h14]
    have hca3 : ctorHeadAgainstH x.fe c w σ2 = .ok (ob, σ3) := hm3
    have hG3 : KGeom V x.x x3 := hG2.trans hgeo3
    have hX3 : x.σ.store.Ext σ3.store := hX2.trans hext3
    have hX3_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hext3 hX2_pk hext3_pk)
    have hΦ3 : φ3 ≤ x.φ := Nat.le_trans hφ3 hΦ2
    have hr3 : s3.regs.rax.toBitVec.toNat = obCode ob := hres3
    xrun hk
    ·
      rename_i h2
      have hv := ob_none hr3 h2
      subst hv
      xcut (.lazy false x3 σ3 φ3 x.a.a x.a.b)
      · exact ⟨⟨hrsp40, hs14, hs15, by first | rfl | exact hdf, hkept, h14, h15, hza, hzb, hdx, hrep3, hG3, hX3, hΦ3, hX3_pk,
          hφn, hφt, hla.ext hX3, hlb.ext hX3, hM.trans ((t1_some hct1).trans (hitA_none hw2 hca3)),
          hlim, hn40, hslk, hal40, hacc, harea', hsr, hsw⟩, hab⟩
      · simp only [MidMem]
        rw [← hbx, ← hbp, ← h12, ← h13, ← h14, e40, e32, e24, e16, e8]
        xsep hm
    ·
      rename_i h2 _ h0 heq
      obtain ⟨bb, rfl, hrb⟩ := ProofIrrel.rax_ob hr3 h2
      have hbb := resB_true hrb h0
      subst hbb
      have hnw : w ≠ x.a.b := ne32 hrw hsi heq
      xcut (.lazy false x3 σ3 φ3 w x.a.b)
      · exact ⟨⟨hrsp40, hs14, hs15, by first | rfl | exact hdf, hkept, h14, h15, zx32 hrw hw32, hzb, hdx, hrep3, hG3, hX3, hΦ3, hX3_pk,
          hφn, hφt, hlw.ext hext3, hlb.ext hX3, hM.trans ((t1_some hct1).trans (hitA_true hw2 hca3)),
          hlim, hn40, hslk, hal40, hacc, harea', hsr, hsw⟩, hnw⟩
      · simp only [MidMem]
        rw [← hbx, ← hbp, ← h12, ← h13, ← h14, e40, e32, e24, e16, e8]
        xsep hm
    ·
      rename_i h2 _ h0
      obtain ⟨bb, rfl, hrb⟩ := ProofIrrel.rax_ob hr3 h2
      have hbb := resB_false hrb h0
      subst hbb
      xend
      refine mid_ret V K PI LDS LR false σ3 x3 φ3 hrsp40 hn40 (by unfold cStackSlack at hslk; lia)
        (by first | rfl | exact sub40_ret _)
        (by first | rfl | exact hdf) ⟨hbx, hbp, h12, h13, hs14, hs15⟩ hkept
        (hM.trans ((t1_some hct1).trans (hitA_false hw2 hca3))) hrb hrep3 hG3 hX3 hΦ3 hX3_pk ?_
      simp only [MidMem]
      rw [← hbx, ← hbp, ← h12, ← h13, ← h14, e40, e32, e24, e16, e8]
      xsep hm
    ·
      rename_i h2 _ h0 heq
      obtain ⟨bb, rfl, hrb⟩ := ProofIrrel.rax_ob hr3 h2
      have hbb := resB_true hrb h0
      subst hbb
      have hwb : w = x.a.b := eq32 hrw hsi hw32 hb32 heq
      subst hwb
      xend
      refine mid_ret V K PI LDS LR true σ3 x3 φ3 hrsp40 hn40 (by unfold cStackSlack at hslk; lia)
        (by first | rfl | exact sub40_ret _)
        (by first | rfl | exact hdf) ⟨hbx, hbp, h12, h13, hs14, hs15⟩ hkept
        (hM.trans ((t1_some hct1).trans ((hitA_true hw2 hca3).trans (lazy_refl σ3)))) (by first | rfl | decide) hrep3 hG3 hX3 hΦ3
        hX3_pk ?_
      simp only [MidMem]
      rw [← hbx, ← hbp, ← h12, ← h13, ← h14, e40, e32, e24, e16, e8]
      xsep hm

end ConLecheX86.F2.Prove.F7.V13.BodyM.Plain
