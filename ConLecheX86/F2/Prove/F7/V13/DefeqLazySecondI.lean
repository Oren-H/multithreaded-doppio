import ConLecheX86.F2.Prove.F7.V13.TwoTypesFacts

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

set_option maxHeartbeats 16000000 in
/-- **The region at `defeq_lazy__pz2i_l`**: the walk of the second side, an application, the first side an application that is
its own answer. When `whnf_core`'s frame-less exit applies, the two different application nodes go on through
`defeq_lazy__q2h` to `defeq_lazy__q2c` with `quick_defeq`'s answer `none` from its model; else to `defeq_lazy__pz2_c`. -/
theorem r_pz2i {k : Nat} (hk : XInfixAt code k) (n : Nat) (hn1 : 1 ≤ n)
    (W : KView) (hV : V = ConLecheX86.F2.Prove.F7.KView.withEnv W) (hKC : WcSlot K)
    (x : KArgs V HHD) (hab : x.a.a ≠ x.a.b) (R : SepProp) (ra : Int64) (t : MachineData) (σ : RState) (xi : KImg V) (φ : Nat)
    (bw : BitVec 32) (dw : BitVec 64) :
    (cuts V K PI LDS LR n x R ra t).Region ((lazyNeC V K PI LDS LR n).Outcome 0 x R ra t) (.pz2i σ xi φ bw dw) := by
  subst hV
  intro s hpre
  show ExitS (fun a s' => Runs a s' _) (Kraken.Labels.label! "defeq_lazy__pz2i_l") s
    (SepProp.Satisfies (InMemB _ x R ra t xi φ bw dw s.regs.rsp.toBitVec))
  obtain ⟨hin, hM, hbx, hbw, hia, hib, hwA, ⟨na, hLa⟩, hdx0⟩ := hpre
  have hla := hia.live
  have hlb := hib.live
  have hin0 := hin
  obtain ⟨hsp, hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim, hφn, hφt, hφx, hrep,
    hacc, hG, hX, hX_pk⟩ := hin
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  have hacc' := hacc.of_geom hG
  have hok := hrep.1
  have hB : RdOK s.regs.r15.toBitVec (4 * xi.img.us.length) := by rw [h15]; exact hacc'.1.2.1
  have hB1 : RdOK s.regs.r15.toBitVec (4 * xi.img.us.length) := hB
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc'.1.1
  have hS1 : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hSw
  have hE1 : RdOK xi.env.eb (8 * xi.env.ews.length) := RdOK.of_wr hacc'.2.2.1.1
  have htop' : φ < 2 ^ 64 := by unfold fuelTop at hφt; lia
  simp only [InMemB, FrameB]
  rw [kc_split, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B xi.env =
      ConLecheX86.Prove.Env.EnvCells x.S xi.env from rfl]
  simp only [ConLecheX86.Prove.Env.EnvCells, KnotWords, LimitCell, FuelCell, TowerCell]
  rw [← h15, ← h14]
  refine walk_at_to (at_b_pz2i_l hk) (at_b_pz2i_l_t hk) (end_b_pz2i_l_t k) ⟨σ.store, xi.img, x.a.b⟩ _ hdx0 hib hok
    (RdOK.within hB (by simp)) (by xent) ?_
  ·
    intro s' f0 a0 hh hvc hfh hlh hdxh
    try dsimp only at hvc hfh hlh
    obtain ⟨vh, hvh⟩ := Option.isSome_iff_exists.mp hlh
    obtain ⟨htag, hfld, hh2, hh3, hh32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvh
    have hdx : s'.regs.rdx.toBitVec.toNat = hh := hdxh
    have hb0 : s'.regs.rdx.toBitVec.toNat < xi.img.us.length := by lia
    have hb2 : s'.regs.rdx.toBitVec.toNat + 2 < xi.img.us.length := by lia
    xstep 3
    all_goals try
      xcut (.pz2c σ xi φ x.a.a bw dw)
      · have h4n : (BitVec.setWidth 8 (xi.img.us.getD hh 0#32) == 4#8) = false := by rw [← hdx]; assumption
        exact ⟨hin0, hM.trans ((stT_no (pairInd_no hok.wf hla hlb fun hp => notInd_tag hfh hvh (tag_of_ne (viewE_tag8 hok hvh) h4n (by decide)) hp.2)).trans (st2_first hwA)), hbx, hbw, hla, hlb⟩
      · simp only [InMemB, FrameB]
        rw [kc_split, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B xi.env =
            ConLecheX86.Prove.Env.EnvCells x.S xi.env from rfl]
        simp only [ConLecheX86.Prove.Env.EnvCells, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [← h15, ← h14]
        xsep hm
    rename_i h4
    rw [hdx] at h4
    have h4' : tagOf (.e vh) = 4 := by rw [← htag, ← ConLecheX86.F2.Prove.F5.Spine.tag_byte, h4]; rfl
    obtain ⟨cn, us', rfl⟩ := ConLecheX86.Prove.F7.WhnfCore.R3Aux.r3_const_tag h4'
    have hfld' : u64At xi.img.us (hh + 2) = pack cn us' := hfld
    obtain ⟨vn, hvn⟩ := ConLecheX86.Prove.F7.WhnfCore.R3Aux.const_name' hok.wf hvh
    obtain ⟨Ls, hL⟩ := ConLecheX86.Prove.F7.WhnfCore.R3Aux.const_us hok.wf hvh
    obtain ⟨-, hus2, hus32⟩ := ls_word hok hL
    obtain ⟨hcn2, hcn32⟩ := node_lt hok hvn
    simp only [Handle] at hus32 hus2 hcn32 hcn2 hfld'
    obtain ⟨hcnu0, -⟩ := u64At_pack hfld' hcn32 hus32
    have hcnu : xi.img.us.getD (hh + 2) 0#32 = BitVec.ofNat 32 cn := hcnu0
    have hcnv : (BitVec.setWidth 64 (xi.img.us.getD (s'.regs.rdx.toBitVec.toNat + 2) 0#32)).toNat = cn := by
      rw [hdx, hcnu]; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext hcn32
    have hnwl := ConLecheX86.F2.Prove.Env.name_word_lt_nat hok hvn
    have hb4 : (BitVec.setWidth 64 (xi.img.us.getD (s'.regs.rdx.toBitVec.toNat + 2) 0#32)).toNat + 4 <
        xi.img.us.length := by lia
    xstep 4
    all_goals try
      xcut (.pz2c σ xi φ x.a.a bw dw)
      · have hz0 : xi.img.us.getD (cn + 4) 0#32 = 0#32 := by rw [← hcnv]; assumption
        have hn0 : ConLecheX86.F2.Prove.Env.nw xi.img.us cn = 0 := by rw [ConLecheX86.F2.Prove.Env.nw_toNat, hz0]; rfl
        exact ⟨hin0, hM.trans ((stT_no (pairInd_no hok.wf hla hlb fun hp => notInd_far hfh hvh (link_none hrep.2.2.1.1 hvn hn0) hp.2)).trans (st2_first hwA)), hbx, hbw, hla, hlb⟩
      · simp only [InMemB, FrameB]
        rw [kc_split, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B xi.env =
            ConLecheX86.Prove.Env.EnvCells x.S xi.env from rfl]
        simp only [ConLecheX86.Prove.Env.EnvCells, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [← h15, ← h14]
        xsep hm
    rename_i hnz
    rw [hcnv] at hnz ⊢
    have hw0 : (xi.img.us.getD (cn + 4) 0#32).toNat ≠ 0 := ConLecheX86.F2.Prove.Env.u32_ne_zero hnz
    have hnwv := ConLecheX86.F2.Prove.Env.nw_toNat xi.img.us cn
    have hw : ConLecheX86.F2.Prove.Env.nw xi.img.us cn ≠ 0 := by rw [hnwv]; exact hw0
    obtain ⟨c, hfindH, hfind, hcrec⟩ := link_some hrep.2.2.1.1 hvn hw
    have hol := hcrec.1
    have het := hrep.2.2.1.1.et_le
    have hgeo := hrep.2.2.1.1.eb_geom
    have hu32 := (xi.img.us.getD (cn + 4) 0#32).isLt
    have hix : (BitVec.setWidth 64 (xi.img.us.getD (cn + 4) 0#32) * 8#64).toNat / 8 =
        ConLecheX86.F2.Prove.Env.nw xi.img.us cn := by
      rw [ConLecheX86.F2.Prove.Env.sw64_u32_mul8, BitVec.toNat_ofNat, hnwv]; lia
    xrun hk
    all_goals try
      xcut (.two σ xi φ na cn bw dw)
      · refine ⟨hin0, hM, hbx, hbw, hia, hib, hwA, hLa, ⟨hh, us', hfh, hdx, hvh, hw⟩, ?_, fun h => ?_⟩
        · show (BitVec.setWidth 64 (xi.img.us.getD (cn + 4) 0#32)).toNat = _
          rw [hnwv, BitVec.toNat_setWidth]; lia
        · rfl
      · simp only [InMemB, FrameB]
        rw [kc_split, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B xi.env =
            ConLecheX86.Prove.Env.EnvCells x.S xi.env from rfl]
        simp only [ConLecheX86.Prove.Env.EnvCells, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [← h15, ← h14]
        xsep hm
    all_goals
      have hk4 : (BitVec.setWidth 8 (xi.env.ews.getD (ConLecheX86.F2.Prove.Env.nw xi.img.us cn) 0#64)).toNat < 4 := by
        rw [← hix]; exact kind_lt4 (by assumption)
    all_goals have hk6 := kind_ne6 hk4
    all_goals
      have hnr : ∀ cv mI rP isK rules, x.fe.findV σ.store cn ≠ some (.recInfo cv mI rP isK rules) := by
        intro cv mI rP isK rules h
        rw [hfind] at h
        cases h
        exact ConLecheX86.Prove.F7.WhnfCore.R3Aux.r3_kind_ne hcrec hk6 cv mI rP isK rules rfl
    all_goals have hwc := hKC (f := n - 1) (e := x.e) (d := x.a.d) hvc hfh hvh hnr
    all_goals rw [show n - 1 + 1 = n by lia] at hwc
    all_goals have hM3 := (hM.trans ((stT_no (pairInd_no hok.wf hla hlb fun hp => notInd_kind hfh hvh hfindH hcrec (kind_ne4 hk4) hp.2)).trans
      (st2_first hwA))).trans (st2b_run hwc)
    all_goals obtain ⟨ha', usa, hfa, hra, hva', -⟩ := hLa
    obtain ⟨f1, b1, hva1⟩ := hia
    have hqn := qd_apps (k := K x.fe n x.e) (d := x.a.d) hab hva1 hvc rfl rfl
    xcut (.q2h σ xi φ x.a.a x.a.b bw dw)
    · refine ⟨?_, hM3.trans (RM.match_none hqn), hbx, hbw, hla, hlb,
        headZ_of hfa hra (Option.isSome_iff_exists.mpr ⟨_, hva'⟩), ⟨hh, hfh, hdx, hlh⟩⟩
      unfold InPre
      exact ⟨hsp, by first | rfl | exact hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
        by lia, by lia, by lia, hrep, hacc, hG, hX, hX_pk⟩
    · simp only [InMemB, FrameB]
      rw [kc_split, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B xi.env =
          ConLecheX86.Prove.Env.EnvCells x.S xi.env from rfl]
      simp only [ConLecheX86.Prove.Env.EnvCells, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [← h15, ← h14]
      xsep hm

end ConLecheX86.F2.Prove.F7.V13.DefeqLazy
