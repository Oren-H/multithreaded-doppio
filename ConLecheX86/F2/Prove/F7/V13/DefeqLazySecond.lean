import ConLecheX86.F2.Prove.F7.V13.DefeqLazyWalk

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

set_option maxHeartbeats 16000000 in
/-- **The region at `defeq_lazy__pz2`**: `whnf_core`'s frame-less exit of the second side, inline, the first
side's answer `a` in `rbx`, 0 or its spine head in `rcx`. When it applies the second side is its own answer: an `a` that is not an application goes to `defeq_lazy__q2`; two different
application nodes go through `defeq_lazy__q2h` (the second side's spine head into `r8`) to `defeq_lazy__q2c` with
`quick_defeq`'s answer `none` from its model (`qd_apps`); the same node to `defeq_lazy__q2`. Any other second side
goes to `defeq_lazy__pz2_c`, the call. -/
theorem r_pz2 {k : Nat} (hk : XInfixAt code k) (n : Nat) (hn1 : 1 ≤ n)
    (W : KView) (hV : V = ConLecheX86.F2.Prove.F7.KView.withEnv W) (hKC : WcSlot K)
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (σ : RState) (xi : KImg V) (φ : Nat)
    (a : Handle) (bw : BitVec 32) (dw : BitVec 64) :
    (cuts V K PI LDS LR n x R ra t).Region ((lazyNeC V K PI LDS LR n).Outcome 0 x R ra t) (.pz2 σ xi φ a bw dw) := by
  subst hV
  xenter hk
  obtain ⟨hin, hM, hbx, hbw, hla, hlb, hz⟩ := hpre
  have hin0 := hin
  obtain ⟨hsp, hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim, hφn, hφt, hφx, hrep,
    hacc, hG, hX, hX_pk⟩ := hin
  have ha32 : a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  have hacc' := hacc.of_geom hG
  have hok := hrep.1
  have hcap0 : xi.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf2.cap_le
  have hB : RdOK s.regs.r15.toBitVec (4 * xi.img.us.length) := by rw [h15]; exact hacc'.1.2.1
  have hB1 : RdOK s.regs.r15.toBitVec (4 * xi.img.us.length) := hB
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc'.1.1
  have hS1 : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hSw
  have hE1 : RdOK xi.env.eb (8 * xi.env.ews.length) := RdOK.of_wr hacc'.2.2.1.1
  have htop' : φ < 2 ^ 64 := by unfold fuelTop at hφt; omega
  obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp hla
  have htna := viewE_tag8 hok hva
  have hwa := viewE_span hok hva
  simp only [handle_eq] at hwa
  have hbx0 : s.regs.rbx.toBitVec.toNat < xi.img.us.length := by omega
  simp only [InMemB, FrameB]
  rw [kc_split, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B xi.env =
      ConLecheX86.Prove.Env.EnvCells x.S xi.env from rfl]
  simp only [ConLecheX86.Prove.Env.EnvCells, KnotWords, LimitCell, FuelCell, TowerCell]
  rw [← h15, ← h14]
  xstep 2
  refine ConLecheX86.F2.Prove.F7.DefeqLazy.walk_tail_to (at_b_pz2_l hk) (at_b_pz2_l_t hk) (end_b_pz2_l_t k) ⟨σ.store, xi.img, x.a.b⟩ _ (zx_cell hbw) hlb hok
    (RdOK.within hB (by simp)) (by xent) ?_ ?_
  ·
    intro s1 hK1
    have ebx : s1.regs.rbx = s.regs.rbx := hK1.2.1
    have esp : s1.regs.rsp = s.regs.rsp := hK1.2.2.2.2.1
    xcut (.pz2c σ xi φ a bw dw)
    · exact ⟨inPre_keptD _ (by exact hin0) hK1, hM, by rw [ebx]; exact hbx, hbw, hla, hlb⟩
    · rw [esp]
      simp only [InMemB, FrameB]
      rw [kc_split, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B xi.env =
          ConLecheX86.Prove.Env.EnvCells x.S xi.env from rfl]
      simp only [ConLecheX86.Prove.Env.EnvCells, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [← h15, ← h14]
      xsep hm
  ·
    intro s' f0 a0 hh hvc hfh hlh hdxh
    try dsimp only at hvc hfh hlh
    obtain ⟨vh, hvh⟩ := Option.isSome_iff_exists.mp hlh
    obtain ⟨htag, hfld, hh2, hh3, hh32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvh
    have hdx : s'.regs.rdx.toBitVec.toNat = hh := hdxh
    have hb0 : s'.regs.rdx.toBitVec.toNat < xi.img.us.length := by omega
    have hb2 : s'.regs.rdx.toBitVec.toNat + 2 < xi.img.us.length := by omega
    have E1 := fun (_ : Unit) => (⟨⟨hM, hbx, hbw, hsp, hdf, h14t, h15t, h12, h14⟩, ⟨h15, hal, hlo8, hlim, hφn, hφt,
        hφx, ha32, hb32⟩, ⟨htop', hva, htna, hwa, hbx0, hvc, hfh, hlh, hdxh⟩, ⟨hvh, htag, hh2, hh3, hdx⟩⟩ :
        (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _))
    clear hM hbx hbw hsp hdf h14t h15t h12 h14 h15 hal hlo8 hlim hφn hφt hφx ha32 hb32 htop' hva htna hwa hbx0 hvc hfh
      hlh hdxh hvh htag hh2 hh3 hdx
    xstep 3
    all_goals obtain ⟨⟨hM, hbx, hbw, hsp, hdf, h14t, h15t, h12, h14⟩, ⟨h15, hal, hlo8, hlim, hφn, hφt, hφx, ha32,
                hb32⟩, ⟨htop', hva, htna, hwa, hbx0, hvc, hfh, hlh, hdxh⟩, ⟨hvh, htag, hh2, hh3, hdx⟩⟩ := E1 ()
    all_goals try
      xcut (.pz2c σ xi φ a bw dw)
      · exact ⟨hin0, hM, hbx, hbw, hla, hlb⟩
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
        xi.img.us.length := by omega
    have E2 := fun (_ : Unit) => (⟨⟨hM, hbx, hbw, hsp, hdf, h14t, h15t, h12, h14⟩, ⟨h15, hal, hlo8, hlim, hφn, hφt,
        hφx, ha32, hb32⟩, ⟨htop', hva, htna, hwa, hbx0, hvc, hfh, hlh, hdxh⟩, ⟨hh2, hh3, hh32, hdx, hb2, h4, hvh,
        htag, h4'⟩, ⟨hfld', hvn, hL, hus2, hus32, hcn2, hcnu0, hcnu, hnwl⟩⟩ :
        (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
    clear hM hbx hbw hsp hdf h14t h15t h12 h14 h15 hal hlo8 hlim hφn hφt hφx ha32 hb32 htop' hva htna hwa hbx0 hvc hfh
      hlh hdxh hh2 hh3 hh32 hdx hb2 h4 hvh htag h4' hfld' hvn hL hus2 hus32 hcn2 hcnu0 hcnu hnwl
    xstep 4
    all_goals obtain ⟨⟨hM, hbx, hbw, hsp, hdf, h14t, h15t, h12, h14⟩, ⟨h15, hal, hlo8, hlim, hφn, hφt, hφx, ha32,
                hb32⟩, ⟨htop', hva, htna, hwa, hbx0, hvc, hfh, hlh, hdxh⟩, ⟨hh2, hh3, hh32, hdx, hb2, h4, hvh, htag,
                h4'⟩, ⟨hfld', hvn, hL, hus2, hus32, hcn2, hcnu0, hcnu, hnwl⟩⟩ := E2 ()
    all_goals try
      xcut (.pz2c σ xi φ a bw dw)
      · exact ⟨hin0, hM, hbx, hbw, hla, hlb⟩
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
    obtain ⟨c, hfind, hcrec⟩ := ConLecheX86.F2.Prove.Env.findV_P hrep.2.2.1.1 hvn hw
    have hol := hcrec.1
    have het := hrep.2.2.1.1.et_le
    have hgeo := hrep.2.2.1.1.eb_geom
    have hu32 := (xi.img.us.getD (cn + 4) 0#32).isLt
    have hix : (BitVec.setWidth 64 (xi.img.us.getD (cn + 4) 0#32) * 8#64).toNat / 8 =
        ConLecheX86.F2.Prove.Env.nw xi.img.us cn := by
      rw [ConLecheX86.F2.Prove.Env.sw64_u32_mul8, BitVec.toNat_ofNat, hnwv]; omega
    have E3 := fun (_ : Unit) => (⟨⟨hM, hbx, hbw, hsp, hdf, h14t, h15t, h12, h14⟩, ⟨h15, hal, hlo8, hlim, hφn, hφt,
        hφx, ha32, hb32⟩, ⟨htop', hva, htna, hvc, hfh, hlh, hdxh, hh2, hh3⟩, ⟨hh32, hdx, hb0, hb2, h4, hvh, htag, h4',
        hfld'⟩, ⟨hvn, hL, hus2, hus32, hcn2, hcn32, hcnu0, hcnu, hcnv⟩, ⟨hnwl, hb4, hnz, hw0, hw, hfind⟩⟩ :
        (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
    clear hM hbx hbw hsp hdf h14t h15t h12 h14 h15 hal hlo8 hlim hφn hφt hφx ha32 hb32 htop' hva htna hvc hfh hlh hdxh
      hh2 hh3 hh32 hdx hb0 hb2 h4 hvh htag h4' hfld' hvn hL hus2 hus32 hcn2 hcn32 hcnu0 hcnu hcnv hnwl hb4 hnz hw0 hw
      hfind
    xrun hk
    all_goals obtain ⟨⟨hM, hbx, hbw, hsp, hdf, h14t, h15t, h12, h14⟩, ⟨h15, hal, hlo8, hlim, hφn, hφt, hφx, ha32,
                hb32⟩, ⟨htop', hva, htna, hvc, hfh, hlh, hdxh, hh2, hh3⟩, ⟨hh32, hdx, hb0, hb2, h4, hvh, htag, h4',
                hfld'⟩, ⟨hvn, hL, hus2, hus32, hcn2, hcn32, hcnu0, hcnu, hcnv⟩, ⟨hnwl, hb4, hnz, hw0, hw, hfind⟩⟩
                := E3 ()
    all_goals try
      xcut (.pz2c σ xi φ a bw dw)
      · exact ⟨hin0, hM, hbx, hbw, hla, hlb⟩
      · simp only [InMemB, FrameB]
        rw [kc_split, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B xi.env =
            ConLecheX86.Prove.Env.EnvCells x.S xi.env from rfl]
        simp only [ConLecheX86.Prove.Env.EnvCells, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [← h15, ← h14]
        xsep hm
    all_goals have hk6 := kind6_ne (by assumption)
    all_goals rw [hix] at hk6
    all_goals
      have hnr : ∀ cv mI rP isK rules, x.fe.findV σ.store cn ≠ some (.recInfo cv mI rP isK rules) := by
        intro cv mI rP isK rules h
        rw [hfind] at h
        cases h
        exact ConLecheX86.Prove.F7.WhnfCore.R3Aux.r3_kind_ne hcrec hk6 cv mI rP isK rules rfl
    all_goals have hwc := hKC (f := n - 1) (e := x.e) (d := x.a.d) hvc hfh hvh hnr
    all_goals rw [show n - 1 + 1 = n by omega] at hwc
    all_goals have hM3 := hM.trans (st2b_run hwc)
    any_goals (
      rename_i hta hab
      first | rw [hbx] at hta | skip
      have hne : a ≠ x.a.b := ne_of_cell hbx hbw ha32 hab
      have hqn := qd_apps (k := K x.fe n x.e) (d := x.a.d) hne hva hvc (tag_of_eq htna hta (by decide)) rfl
      xcut (.q2c σ xi φ a x.a.b bw dw)
      · refine ⟨?_, hM3.trans (RM.match_none hqn), hbx, hbw, hla, hlb, hz, headZ_of hfh (zx32 hdx hh32) hlh⟩
        unfold InPre
        exact ⟨hsp, by first | rfl | exact hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
          by omega, by omega, by omega, hrep, hacc, hG, hX, hX_pk⟩
      · simp only [InMemB, FrameB]
        rw [kc_split, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B xi.env =
            ConLecheX86.Prove.Env.EnvCells x.S xi.env from rfl]
        simp only [ConLecheX86.Prove.Env.EnvCells, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [← h15, ← h14]
        xsep hm)
    all_goals (
      xcut (.q2 σ xi φ a x.a.b bw dw)
      · refine ⟨?_, hM3, hbx, hbw, hla, hlb⟩
        unfold InPre
        exact ⟨hsp, by first | rfl | exact hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
          by omega, by omega, by omega, hrep, hacc, hG, hX, hX_pk⟩
      · simp only [InMemB, FrameB]
        rw [kc_split, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B xi.env =
            ConLecheX86.Prove.Env.EnvCells x.S xi.env from rfl]
        simp only [ConLecheX86.Prove.Env.EnvCells, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [← h15, ← h14]
        xsep hm)

set_option maxHeartbeats 16000000 in
/-- **The region at `defeq_lazy__s_pz2`**: `whnf_core`'s frame-less exit of the second side, inline, the first
side's answer `a` in `rbx`, 0 or its spine head in `rcx`. When it applies the second side is its own answer: an `a` that is not an application goes to `defeq_lazy__q2`; two different
application nodes go through `defeq_lazy__q2h` (the second side's spine head into `r8`) to `defeq_lazy__q2c` with
`quick_defeq`'s answer `none` from its model (`qd_apps`); the same node to `defeq_lazy__q2`. Any other second side
goes to `defeq_lazy__pz2_c`, the call. -/
theorem r_spz2 {k : Nat} (hk : XInfixAt code k) (n : Nat) (hn1 : 1 ≤ n)
    (W : KView) (hV : V = ConLecheX86.F2.Prove.F7.KView.withEnv W) (hKC : WcSlot K)
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (σ : RState) (xi : KImg V) (φ : Nat)
    (a : Handle) (bw : BitVec 32) (dw : BitVec 64) :
    (cuts V K PI LDS LR n x R ra t).Region ((lazyNeC V K PI LDS LR n).Outcome 0 x R ra t) (.spz2 σ xi φ a bw dw) := by
  subst hV
  xenter hk
  obtain ⟨hin, hM, hbx, hbw, hla, hib, hz⟩ := hpre
  have hlb := hib.live
  have hin0 := hin
  obtain ⟨hsp, hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim, hφn, hφt, hφx, hrep,
    hacc, hG, hX, hX_pk⟩ := hin
  have ha32 : a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  have hacc' := hacc.of_geom hG
  have hok := hrep.1
  have hcap0 : xi.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf2.cap_le
  have hB : RdOK s.regs.r15.toBitVec (4 * xi.img.us.length) := by rw [h15]; exact hacc'.1.2.1
  have hB1 : RdOK s.regs.r15.toBitVec (4 * xi.img.us.length) := hB
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc'.1.1
  have hS1 : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hSw
  have hE1 : RdOK xi.env.eb (8 * xi.env.ews.length) := RdOK.of_wr hacc'.2.2.1.1
  have htop' : φ < 2 ^ 64 := by unfold fuelTop at hφt; omega
  obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp hla
  have htna := viewE_tag8 hok hva
  have hwa := viewE_span hok hva
  simp only [handle_eq] at hwa
  have hbx0 : s.regs.rbx.toBitVec.toNat < xi.img.us.length := by omega
  simp only [InMemB, FrameB]
  rw [kc_split, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B xi.env =
      ConLecheX86.Prove.Env.EnvCells x.S xi.env from rfl]
  simp only [ConLecheX86.Prove.Env.EnvCells, KnotWords, LimitCell, FuelCell, TowerCell]
  rw [← h15, ← h14]
  xrun hk stops ["defeq_lazy__s_pz2_l"]
  refine walk_at_to (at_b_s_pz2_l hk) (at_b_s_pz2_l_t hk) (end_b_s_pz2_l_t k) ⟨σ.store, xi.img, x.a.b⟩ _ (zx_cell hbw) hib hok
    (RdOK.within hB (by simp)) (by xent) ?_
  ·
    intro s' f0 a0 hh hvc hfh hlh hdxh
    try dsimp only at hvc hfh hlh
    obtain ⟨vh, hvh⟩ := Option.isSome_iff_exists.mp hlh
    obtain ⟨htag, hfld, hh2, hh3, hh32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvh
    have hdx : s'.regs.rdx.toBitVec.toNat = hh := hdxh
    have hb0 : s'.regs.rdx.toBitVec.toNat < xi.img.us.length := by omega
    have hb2 : s'.regs.rdx.toBitVec.toNat + 2 < xi.img.us.length := by omega
    have E5 := fun (_ : Unit) => (⟨⟨hM, hbx, hbw, hsp, hdf, h14t, h15t, h12, h14⟩, ⟨h15, hal, hlo8, hlim, hφn, hφt,
        hφx, ha32, hb32⟩, ⟨htop', hva, htna, hwa, hbx0, hvc, hfh, hlh, hdxh⟩, ⟨hvh, htag, hh2, hh3, hdx⟩⟩ :
        (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _))
    clear hM hbx hbw hsp hdf h14t h15t h12 h14 h15 hal hlo8 hlim hφn hφt hφx ha32 hb32 htop' hva htna hwa hbx0 hvc hfh
      hlh hdxh hvh htag hh2 hh3 hdx
    xstep 3
    all_goals obtain ⟨⟨hM, hbx, hbw, hsp, hdf, h14t, h15t, h12, h14⟩, ⟨h15, hal, hlo8, hlim, hφn, hφt, hφx, ha32,
                hb32⟩, ⟨htop', hva, htna, hwa, hbx0, hvc, hfh, hlh, hdxh⟩, ⟨hvh, htag, hh2, hh3, hdx⟩⟩ := E5 ()
    all_goals try
      xcut (.pz2c σ xi φ a bw dw)
      · exact ⟨hin0, hM, hbx, hbw, hla, hlb⟩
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
        xi.img.us.length := by omega
    have E6 := fun (_ : Unit) => (⟨⟨hM, hbx, hbw, hsp, hdf, h14t, h15t, h12, h14⟩, ⟨h15, hal, hlo8, hlim, hφn, hφt,
        hφx, ha32, hb32⟩, ⟨htop', hva, htna, hwa, hbx0, hvc, hfh, hlh, hdxh⟩, ⟨hh2, hh3, hh32, hdx, hb2, h4, hvh,
        htag, h4'⟩, ⟨hfld', hvn, hL, hus2, hus32, hcn2, hcnu0, hcnu, hnwl⟩⟩ :
        (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
    clear hM hbx hbw hsp hdf h14t h15t h12 h14 h15 hal hlo8 hlim hφn hφt hφx ha32 hb32 htop' hva htna hwa hbx0 hvc hfh
      hlh hdxh hh2 hh3 hh32 hdx hb2 h4 hvh htag h4' hfld' hvn hL hus2 hus32 hcn2 hcnu0 hcnu hnwl
    xstep 4
    all_goals obtain ⟨⟨hM, hbx, hbw, hsp, hdf, h14t, h15t, h12, h14⟩, ⟨h15, hal, hlo8, hlim, hφn, hφt, hφx, ha32,
                hb32⟩, ⟨htop', hva, htna, hwa, hbx0, hvc, hfh, hlh, hdxh⟩, ⟨hh2, hh3, hh32, hdx, hb2, h4, hvh, htag,
                h4'⟩, ⟨hfld', hvn, hL, hus2, hus32, hcn2, hcnu0, hcnu, hnwl⟩⟩ := E6 ()
    all_goals try
      xcut (.pz2c σ xi φ a bw dw)
      · exact ⟨hin0, hM, hbx, hbw, hla, hlb⟩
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
    obtain ⟨c, hfind, hcrec⟩ := ConLecheX86.F2.Prove.Env.findV_P hrep.2.2.1.1 hvn hw
    have hol := hcrec.1
    have het := hrep.2.2.1.1.et_le
    have hgeo := hrep.2.2.1.1.eb_geom
    have hu32 := (xi.img.us.getD (cn + 4) 0#32).isLt
    have hix : (BitVec.setWidth 64 (xi.img.us.getD (cn + 4) 0#32) * 8#64).toNat / 8 =
        ConLecheX86.F2.Prove.Env.nw xi.img.us cn := by
      rw [ConLecheX86.F2.Prove.Env.sw64_u32_mul8, BitVec.toNat_ofNat, hnwv]; omega
    have E7 := fun (_ : Unit) => (⟨⟨hM, hbx, hbw, hsp, hdf, h14t, h15t, h12, h14⟩, ⟨h15, hal, hlo8, hlim, hφn, hφt,
        hφx, ha32, hb32⟩, ⟨htop', hva, htna, hvc, hfh, hlh, hdxh, hh2, hh3⟩, ⟨hh32, hdx, hb0, hb2, h4, hvh, htag, h4',
        hfld'⟩, ⟨hvn, hL, hus2, hus32, hcn2, hcn32, hcnu0, hcnu, hcnv⟩, ⟨hnwl, hb4, hnz, hw0, hw, hfind⟩⟩ :
        (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
    clear hM hbx hbw hsp hdf h14t h15t h12 h14 h15 hal hlo8 hlim hφn hφt hφx ha32 hb32 htop' hva htna hvc hfh hlh hdxh
      hh2 hh3 hh32 hdx hb0 hb2 h4 hvh htag h4' hfld' hvn hL hus2 hus32 hcn2 hcn32 hcnu0 hcnu hcnv hnwl hb4 hnz hw0 hw
      hfind
    xrun hk
    all_goals obtain ⟨⟨hM, hbx, hbw, hsp, hdf, h14t, h15t, h12, h14⟩, ⟨h15, hal, hlo8, hlim, hφn, hφt, hφx, ha32,
                hb32⟩, ⟨htop', hva, htna, hvc, hfh, hlh, hdxh, hh2, hh3⟩, ⟨hh32, hdx, hb0, hb2, h4, hvh, htag, h4',
                hfld'⟩, ⟨hvn, hL, hus2, hus32, hcn2, hcn32, hcnu0, hcnu, hcnv⟩, ⟨hnwl, hb4, hnz, hw0, hw, hfind⟩⟩
                := E7 ()
    all_goals try
      xcut (.pz2c σ xi φ a bw dw)
      · exact ⟨hin0, hM, hbx, hbw, hla, hlb⟩
      · simp only [InMemB, FrameB]
        rw [kc_split, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B xi.env =
            ConLecheX86.Prove.Env.EnvCells x.S xi.env from rfl]
        simp only [ConLecheX86.Prove.Env.EnvCells, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [← h15, ← h14]
        xsep hm
    all_goals have hk6 := kind6_ne (by assumption)
    all_goals rw [hix] at hk6
    all_goals
      have hnr : ∀ cv mI rP isK rules, x.fe.findV σ.store cn ≠ some (.recInfo cv mI rP isK rules) := by
        intro cv mI rP isK rules h
        rw [hfind] at h
        cases h
        exact ConLecheX86.Prove.F7.WhnfCore.R3Aux.r3_kind_ne hcrec hk6 cv mI rP isK rules rfl
    all_goals have hwc := hKC (f := n - 1) (e := x.e) (d := x.a.d) hvc hfh hvh hnr
    all_goals rw [show n - 1 + 1 = n by omega] at hwc
    all_goals have hM3 := hM.trans (st2b_run hwc)
    any_goals (
      rename_i hta hab
      first | rw [hbx] at hta | skip
      have hne : a ≠ x.a.b := ne_of_cell hbx hbw ha32 hab
      have hqn := qd_apps (k := K x.fe n x.e) (d := x.a.d) hne hva hvc (tag_of_eq htna hta (by decide)) rfl
      xcut (.q2c σ xi φ a x.a.b bw dw)
      · refine ⟨?_, hM3.trans (RM.match_none hqn), hbx, hbw, hla, hlb, hz, headZ_of hfh (zx32 hdx hh32) hlh⟩
        unfold InPre
        exact ⟨hsp, by first | rfl | exact hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
          by omega, by omega, by omega, hrep, hacc, hG, hX, hX_pk⟩
      · simp only [InMemB, FrameB]
        rw [kc_split, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B xi.env =
            ConLecheX86.Prove.Env.EnvCells x.S xi.env from rfl]
        simp only [ConLecheX86.Prove.Env.EnvCells, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [← h15, ← h14]
        xsep hm)
    all_goals (
      xcut (.q2 σ xi φ a x.a.b bw dw)
      · refine ⟨?_, hM3, hbx, hbw, hla, hlb⟩
        unfold InPre
        exact ⟨hsp, by first | rfl | exact hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
          by omega, by omega, by omega, hrep, hacc, hG, hX, hX_pk⟩
      · simp only [InMemB, FrameB]
        rw [kc_split, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B xi.env =
            ConLecheX86.Prove.Env.EnvCells x.S xi.env from rfl]
        simp only [ConLecheX86.Prove.Env.EnvCells, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [← h15, ← h14]
        xsep hm)

end ConLecheX86.F2.Prove.F7.V13.DefeqLazy
