import ConLecheX86.F2.Prove.F7.V13.TwoTypesFacts
import ConLecheX86.F2.Prove.F7.PropPwHead

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.DefeqC
open ConLeche

namespace ConLecheX86.F2.Prove.F7.V13.DefeqLazy
open_if_ns ConLecheX86.Prove

open ConLecheX86.F2.Prove.F7.DefeqLazy (st1 stT stT_no stT_yes IndApp PairInd pairInd_no pairInd_yes st2 st2b st3 tailL tailU tailP tailF LzM kc_split RM.match_some RM.match_none st2_first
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
    hacc, hG, hX, hX_pk⟩, hM, hbx, hbw, hla, hlb, hroom, hno⟩ := hpre
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  have hneedW : x.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat := by
    unfold cStackSlack at hlim hnd; lia
  have hneedA : x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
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
    · have hno1 := noApps_ext hext1 hla hlb hno
      refine ⟨?_, (hM'.trans (RM.ite_false (PropIrrel.pp_false1 hm1 hca))).trans (stT_no (pairInd_no hrep1.1.wf (hla.ext hext1) (hlb.ext hext1) (notPair_app hno1))),
        hbx, hbw, hla.ext hext1, hlb.ext hext1, hno1⟩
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
    · have hno2 := noApps_ext (hext1.trans hext2) hla hlb hno
      refine ⟨?_, (hM'.trans (RM.ite_false (PropIrrel.pp_false2 hm1 hn1 hm2 hcb))).trans (stT_no (pairInd_no hrep2.1.wf hla2 hlb2 (notPair_app hno2))),
        hbx, hbw, hla2, hlb2, hno2⟩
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
    exact dl_retB V K PI LDS LR true σ2 x2 φ2 hsp (by lia) rfl (by first | rfl | exact hdf)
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
      exact dl_retB V K PI LDS LR true σ3 x3 φ3 hsp (by lia) rfl (by first | rfl | exact hdf)
        ⟨rfl, hsv.1, hsv.2.1, hsv.2.2, h14t, h15t⟩ hkept (hM'.trans (RM.ite_true hS)) rfl hrep3 hG3 hX3 hΦ3 hX3_pk
        (bw := bw) (dw := dw) (by simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell]; xsep hm))
    rename_i hb
    have hv := resB_false hres3 hb
    subst hv
    xcut (.pi0 σ3 x3 φ3 bw dw)
    · have hno3 := noApps_ext ((hext1.trans hext2).trans hext3) hla hlb hno
      refine ⟨?_, (hM'.trans (RM.ite_false hS)).trans (stT_no (pairInd_no hrep3.1.wf (hla2.ext hext3) (hlb2.ext hext3) (notPair_app hno3))),
        hbx, hbw, hla2.ext hext3, hlb2.ext hext3, hno3⟩
      unfold InPre
      exact ⟨hsp, by first | rfl | exact hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
        Nat.le_trans hΨ3 hφn, Nat.le_trans hΨ3 hφt, hΦ3, hrep3, hacc, hG3, hX3, hX3_pk⟩
    · simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell]
      xsep hm)

/-- A block from weaker cells. -/
theorem wk_cells {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P P' : SepProp} (he : P ⊢ P')
    (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) := fun m hm => h m (SepProp.Satisfies.mono he hm)

/-- The head's cell given back. -/
theorem inH_inB {x : KArgs V HHD} {R : SepProp} {ra : Int64} {t : MachineData} {xi : KImg V} {φ : Nat} {hw bw : BitVec 32} {dw b : BitVec 64} :
    InMemH V x R ra t xi φ hw bw dw b ⊢ InMemB V x R ra t xi φ bw dw b := by
  unfold InMemH InMemB FrameB
  rw [region8_44 (b + 24#64), show b + 24#64 + 4#64 = b + 28#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  have h := pointsToBytes_memRegion (b + 24#64) (unpack32 hw)
  rw [← pointsTo32_eq_pointsToBytes] at h
  exact sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (sepConj_mono_left h))))

set_option maxHeartbeats 1000000 in
/-- **The region at `defeq_lazy__s_q1n`**: the walk to the first side's head begins at the first side. -/
theorem r_sq1n {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (σ : RState) (xi : KImg V) (φ : Nat) (bw : BitVec 32)
    (dw : BitVec 64) :
    (cuts V K PI LDS LR n x R ra t).Region ((lazyNeC V K PI LDS LR n).Outcome 0 x R ra t) (.sq1n σ xi φ bw dw) := by
  xenter hk
  obtain ⟨hin, hM, hbx, hbw, hia, hib, hroom⟩ := hpre
  have hin0 := hin
  obtain ⟨hsp, hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim, hφn, hφt, hφx, hrep,
    hacc, hG, hX, hX_pk⟩ := hin
  have ha32 : x.a.a < 2 ^ 32 := hia.live.lt32 hrep.1.wf
  xrun hk
  xcut (.sha σ xi φ x.a.a bw dw)
  · exact ⟨hin0, hM, hbx, hbw, hia, hib, hroom, zx32 hbx ha32, hia, rfl⟩
  · exact hm
  · show 21 + x.a.a < 2 ^ 33
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left ha32 21) (by decide)

set_option maxHeartbeats 4000000 in
/-- **The region at `defeq_lazy__s_ha`**: a round of the walk to the first side's head; from the head on `prop_irrel`'s steps in `defeq_lazy`'s frame, at the model
`PropIrrel.propIrrelP pw` of `PI`: `prop_pw(a)`, asked by the head (`hhd`: the question about an application is the question about its head), `prop_pw(b)` (through `prop_pw`'s form at the stack need `nd`),
`proof_irrel(a, b, d)`; `true` returns, `false` goes to `defeq_lazy__s_pi0`. -/
theorem r_sha {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (pw : EnvV → Handle → RM (Option PropWhen)) (hPI : ∀ e k fe, PI k fe = PropIrrel.propIrrelP pw e k fe)
    (hhd : ∀ fe (σ : RState) a h, Red.appFnS σ.store a = some h → pw fe a σ = pw fe h σ)
    {nd : Nat} (hpw : (PropIrrel.propPwF V pw nd).Meets 0 (Kraken.Labels.label! "prop_pw"))
    (hnd : nd + 48 ≤ cStackSlack)
    (hpiA : (armC V K ProofIrrel.proofIrrelA n).Meets 0 (Kraken.Labels.label! "proof_irrel"))
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (σ : RState) (xi : KImg V) (φ : Nat) (c : Handle) (bw : BitVec 32)
    (dw : BitVec 64) :
    (cuts V K PI LDS LR n x R ra t).Region ((lazyNeC V K PI LDS LR n).Outcome 0 x R ra t) (.sha σ xi φ c bw dw) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim, hφn, hφt, hφx, hrep,
    hacc, hG, hX, hX_pk⟩, hM, hbx, hbw, hia, hib, hroom, hdi, ⟨f, a1, hvc⟩, hfn⟩ := hpre
  have hla := hia.live
  have hlb := hib.live
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  have hneedW : x.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat := by
    unfold cStackSlack at hlim hnd; lia
  have hneedA : x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hM' : LzM V K PI LDS LR n x x.σ = st1 x.e (K x.fe n x.e) x.fe
      (PropIrrel.propIrrelP pw x.e (K x.fe n x.e) x.fe) (LDS x.e (K x.fe n x.e) x.fe) (LR x.e (K x.fe n x.e) x.fe) x.a.d x.a.a x.a.b σ := by
    rw [hM, hPI x.e]
  have hBack : ∀ {m : DataMem} {xj : KImg V} {φj : Nat} {h' : BitVec 32}, (m ⊨ InMemH V x R ra t xj φj h' bw dw s.regs.rsp.toBitVec) → (m ⊨ InMemB V x R ra t xj φj bw dw s.regs.rsp.toBitVec) :=
    fun h => SepProp.Satisfies.mono (inH_inB V) h
  have hin0 : InPre V n x t σ xi φ dw s := by
    unfold InPre
    exact ⟨hsp, hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim, hφn, hφt, hφx, hrep, hacc, hG, hX, hX_pk⟩
  have hok := hrep.1
  obtain ⟨-, ⟨hu1, -⟩, -, hc3, hc32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvc
  obtain ⟨hfc, -, hlf, -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hvc
  obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.mp hlf
  obtain ⟨htagf, -, -, hf3, hf32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvf
  have hB : RdOK s.regs.r15.toBitVec (4 * xi.img.us.length) := by rw [h15]; exact (hacc.of_geom hG).1.2.1
  have hdi1 : s.regs.rdi.toBitVec.toNat + 1 < xi.img.us.length := by lia
  obtain ⟨hw, hhw⟩ : ∃ w, xi.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32 = w := ⟨_, rfl⟩
  have hwn : hw.toNat = f := by
    rw [← hhw, hdi, show xi.img.us.getD (c + 1) 0#32 = BitVec.ofNat 32 f from hu1, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hf32
  have hwz : (BitVec.setWidth 64 hw).toNat = f := zx_cell hwn
  have hwl : (BitVec.setWidth 64 hw).toNat < xi.img.us.length := by lia
  have e28 : s.regs.rsp.toBitVec + 24#64 + 4#64 = s.regs.rsp.toBitVec + 28#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hfnf : Red.appFnS σ.store x.a.a = Red.appFnS σ.store f := by rw [hfn, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hvc hfc]
  simp only [InMemB, FrameB]
  rw [kc_split, ← h15, region8_44 (s.regs.rsp.toBitVec + 24#64), e28]
  xstep 2
  rw [hhw]
  xstep 2
  case ht =>
    have hb : BitVec.setWidth 8 (xi.img.us.getD (BitVec.setWidth 64 hw).toNat 0#32) = 5#8 := by with_reducible assumption
    rw [hwz] at hb
    obtain ⟨f', a', rfl⟩ := ConLecheX86.F2.Prove.F5.Spine.app_of_tag htagf hb
    xcut (.sha σ xi φ f bw dw)
    · exact ⟨hin0, hM, hbx, hbw, hia, hib, hroom, hwz, ⟨f', a', hvf⟩, hfnf⟩
    · simp only [InMemB, FrameB]
      rw [kc_split, ← h15, region8_44 (s.regs.rsp.toBitVec + 24#64), e28]
      xsep hm
    · show 21 + f < 21 + c
      exact Nat.add_lt_add_left hfc 21
  have hb : (BitVec.setWidth 8 (xi.img.us.getD (BitVec.setWidth 64 hw).toNat 0#32) == 5#8) = false := by with_reducible assumption
  rw [hwz] at hb
  have hhead : Red.appFnS σ.store x.a.a = some f := by
    rw [hfnf, ConLecheX86.F2.Prove.F5.Spine.appFnS_other hvf (ConLecheX86.F2.Prove.F5.Spine.not_app_of_tag htagf hb)]
  clear hb
  xrun hk
  xcallK hpw with (ConLecheX86.F2.Prove.F7.KArgs.next V x xi σ φ (⟨f⟩ : ConLecheX86.F2.Prove.F7.HE)) (frame := F1)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    rw [kc_split, ← h15]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨hwz, hlf⟩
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
  intro s1 pa σ1 x1 φ1 hm1' hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
  have hm1 : pw x.fe x.a.a σ = .ok (pa, σ1) := (hhd x.fe σ x.a.a f hhead).trans hm1'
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
    xcut (.spi0 σ1 x1 φ1 hw bw dw)
    · refine ⟨?_, hM'.trans (RM.ite_false (PropIrrel.pp_false1 hm1 hca)), hbx, hbw, hia.ext hext1,
        hib.ext hext1, by rw [hwn]; exact ConLecheX86.F2.Prove.F7.appFnS_ext hext1 _ _ _ (Nat.lt_succ_self _) hhead⟩
      unfold InPre
      exact ⟨hsp, by first | rfl | exact hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
        Nat.le_trans hΨ1 hφn, Nat.le_trans hΨ1 hφt, hΦ1, hrep1, hacc, hG1, hX1, hX1_pk⟩
    · simp only [InMemH, KnotWords, LimitCell, FuelCell, TowerCell]
      xsep hm
    · show 18 < 21 + c
      exact Nat.lt_of_lt_of_le (by decide : 18 < 21) (Nat.le_add_right _ _))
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
    xcut (.spi0 σ2 x2 φ2 hw bw dw)
    · refine ⟨?_, hM'.trans (RM.ite_false (PropIrrel.pp_false2 hm1 hn1 hm2 hcb)), hbx, hbw, hia2, hib2,
        by rw [hwn]; exact ConLecheX86.F2.Prove.F7.appFnS_ext (hext1.trans hext2) _ _ _ (Nat.lt_succ_self _) hhead⟩
      unfold InPre
      exact ⟨hsp, by first | rfl | exact hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
        Nat.le_trans hΨ2 hφn, Nat.le_trans hΨ2 hφt, hΦ2, hrep2, hacc, hG2, hX2, hX2_pk⟩
    · simp only [InMemH, KnotWords, LimitCell, FuelCell, TowerCell]
      xsep hm
    · show 18 < 21 + c
      exact Nat.lt_of_lt_of_le (by decide : 18 < 21) (Nat.le_add_right _ _))
  any_goals (
    have hca : pwCode pa = 2 :=
      PropIrrel.code_eq hpa 2 ‹BitVec.setWidth 32 s1.regs.rax.toBitVec = 2#32› (by decide)
    have hcb : pwCode pb = 2 :=
      PropIrrel.code_eq hpb 2 ‹BitVec.setWidth 32 s2.regs.rax.toBitVec = 2#32› (by decide)
    xend
    exact dl_retB V K PI LDS LR true σ2 x2 φ2 hsp (by lia) rfl (by first | rfl | exact hdf)
      ⟨rfl, hsv.1, hsv.2.1, hsv.2.2, h14t, h15t⟩ hkept (hM'.trans (RM.ite_true (PropIrrel.pp_true hm1 hm2 ⟨hca, hcb⟩))) rfl
      hrep2 hG2 hX2 hΦ2 hX2_pk
        (bw := bw) (dw := dw) (hBack (by simp only [InMemH, KnotWords, LimitCell, FuelCell, TowerCell]; xsep hm)))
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
      exact dl_retB V K PI LDS LR true σ3 x3 φ3 hsp (by lia) rfl (by first | rfl | exact hdf)
        ⟨rfl, hsv.1, hsv.2.1, hsv.2.2, h14t, h15t⟩ hkept (hM'.trans (RM.ite_true hS)) rfl hrep3 hG3 hX3 hΦ3 hX3_pk
        (bw := bw) (dw := dw) (hBack (by simp only [InMemH, KnotWords, LimitCell, FuelCell, TowerCell]; xsep hm)))
    rename_i hb
    have hv := resB_false hres3 hb
    subst hv
    xcut (.spi0 σ3 x3 φ3 hw bw dw)
    · refine ⟨?_, hM'.trans (RM.ite_false hS), hbx, hbw, hia2.ext hext3, hib2.ext hext3,
        by rw [hwn]; exact ConLecheX86.F2.Prove.F7.appFnS_ext ((hext1.trans hext2).trans hext3) _ _ _ (Nat.lt_succ_self _) hhead⟩
      unfold InPre
      exact ⟨hsp, by first | rfl | exact hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
        Nat.le_trans hΨ3 hφn, Nat.le_trans hΨ3 hφt, hΦ3, hrep3, hacc, hG3, hX3, hX3_pk⟩
    · simp only [InMemH, KnotWords, LimitCell, FuelCell, TowerCell]
      xsep hm
    · show 18 < 21 + c
      exact Nat.lt_of_lt_of_le (by decide : 18 < 21) (Nat.le_add_right _ _))

end ConLecheX86.F2.Prove.F7.V13.DefeqLazy
