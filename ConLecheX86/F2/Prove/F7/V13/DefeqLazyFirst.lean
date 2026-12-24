import ConLecheX86.F2.Prove.F7.V13.DefeqLazyWalk
import ConLecheX86.F2.Prove.F7.V13.DefeqLazyPi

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
/-- **The region at `defeq_lazy__pi0`**: `whnf_core`'s frame-less exit of the first side, inline. An application
whose spine head is a constant with a nonzero name word whose record is not a recursor's is its own cheap
`whnf_core` answer (`WcSlot`), its spine head in `rcx`; on at the second
side's walk (`defeq_lazy__pz2i_l`) when that is an application, at the call `defeq_lazy__pz2_c` when it is none. Any other first side goes to `defeq_lazy__pz1_c`, the call. -/
theorem r_pi0 {k : Nat} (hk : XInfixAt code k) (n : Nat) (hn1 : 1 ≤ n)
    (W : KView) (hV : V = ConLecheX86.F2.Prove.F7.KView.withEnv W) (hKC : WcSlot K)
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (σ : RState) (xi : KImg V) (φ : Nat) (bw : BitVec 32)
    (dw : BitVec 64) :
    (cuts V K PI LDS LR n x R ra t).Region ((lazyNeC V K PI LDS LR n).Outcome 0 x R ra t) (.pi0 σ xi φ bw dw) := by
  subst hV
  xenter hk
  obtain ⟨hin, hM, hbx, hbw, hla, hlb, hno⟩ := hpre
  have hin0 := hin
  obtain ⟨hsp, hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim, hφn, hφt, hφx, hrep,
    hacc, hG, hX, hX_pk⟩ := hin
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hacc' := hacc.of_geom hG
  have hok := hrep.1
  have hcap0 : xi.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf2.cap_le
  have hB : RdOK s.regs.r15.toBitVec (4 * xi.img.us.length) := by rw [h15]; exact hacc'.1.2.1
  have hB1 : RdOK s.regs.r15.toBitVec (4 * xi.img.us.length) := hB
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc'.1.1
  have hS1 : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hSw
  have hE1 : RdOK xi.env.eb (8 * xi.env.ews.length) := RdOK.of_wr hacc'.2.2.1.1
  have htop' : φ < 2 ^ 64 := by unfold fuelTop at hφt; lia
  obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp hlb
  have htnb := viewE_tag8 hok hvb
  have hwb := viewE_span hok hvb
  simp only [handle_eq] at hwb
  have hzb : (BitVec.setWidth 64 bw).toNat = x.a.b := zx_cell hbw
  have hbw0 : (BitVec.setWidth 64 bw).toNat < xi.img.us.length := by lia
  simp only [InMemB, FrameB]
  rw [kc_split, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B xi.env =
      ConLecheX86.Prove.Env.EnvCells x.S xi.env from rfl]
  simp only [ConLecheX86.Prove.Env.EnvCells, KnotWords, LimitCell, FuelCell, TowerCell]
  rw [← h15, ← h14]
  xstep 2
  refine ConLecheX86.F2.Prove.F7.DefeqLazy.walk_tail_to (at_b_pz1_l hk) (at_b_pz1_l_t hk) (end_b_pz1_l_t k) ⟨σ.store, xi.img, x.a.a⟩ _ (zx32 hbx ha32) hla hok
    (RdOK.within hB (by simp)) (by xent) ?_ ?_
  ·
    intro s1 hK1
    have ebx : s1.regs.rbx = s.regs.rbx := hK1.2.1
    have esp : s1.regs.rsp = s.regs.rsp := hK1.2.2.2.2.1
    xcut (.pz1c σ xi φ bw dw)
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
    have hb0 : s'.regs.rdx.toBitVec.toNat < xi.img.us.length := by lia
    have hb2 : s'.regs.rdx.toBitVec.toNat + 2 < xi.img.us.length := by lia
    have E1 := fun (_ : Unit) => (⟨⟨hM, hbx, hbw, hsp, hdf, h14t, h15t, h12, h14⟩, ⟨h15, hal, hlo8, hlim, hφn, hφt,
        hφx, ha32, htop'⟩, ⟨hvb, htnb, hwb, hzb, hbw0, hvc, hfh, hlh, hdxh⟩, ⟨hvh, htag, hh2, hh3, hdx⟩⟩ :
        (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _))
    clear hM hbx hbw hsp hdf h14t h15t h12 h14 h15 hal hlo8 hlim hφn hφt hφx ha32 htop' hvb htnb hwb hzb hbw0 hvc hfh
      hlh hdxh hvh htag hh2 hh3 hdx
    xstep 3
    all_goals obtain ⟨⟨hM, hbx, hbw, hsp, hdf, h14t, h15t, h12, h14⟩, ⟨h15, hal, hlo8, hlim, hφn, hφt, hφx, ha32,
                htop'⟩, ⟨hvb, htnb, hwb, hzb, hbw0, hvc, hfh, hlh, hdxh⟩, ⟨hvh, htag, hh2, hh3, hdx⟩⟩ := E1 ()
    all_goals try
      xcut (.pz1c σ xi φ bw dw)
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
        xi.img.us.length := by lia
    have E2 := fun (_ : Unit) => (⟨⟨hM, hbx, hbw, hsp, hdf, h14t, h15t, h12, h14⟩, ⟨h15, hal, hlo8, hlim, hφn, hφt,
        hφx, ha32, htop'⟩, ⟨hvb, htnb, hwb, hzb, hbw0, hvc, hfh, hlh, hdxh⟩, ⟨hh2, hh3, hh32, hdx, hb2, h4, hvh, htag,
        h4'⟩, ⟨hfld', hvn, hL, hus2, hus32, hcn2, hcnu0, hcnu, hnwl⟩⟩ :
        (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
    clear hM hbx hbw hsp hdf h14t h15t h12 h14 h15 hal hlo8 hlim hφn hφt hφx ha32 htop' hvb htnb hwb hzb hbw0 hvc hfh
      hlh hdxh hh2 hh3 hh32 hdx hb2 h4 hvh htag h4' hfld' hvn hL hus2 hus32 hcn2 hcnu0 hcnu hnwl
    xstep 4
    all_goals obtain ⟨⟨hM, hbx, hbw, hsp, hdf, h14t, h15t, h12, h14⟩, ⟨h15, hal, hlo8, hlim, hφn, hφt, hφx, ha32,
                htop'⟩, ⟨hvb, htnb, hwb, hzb, hbw0, hvc, hfh, hlh, hdxh⟩, ⟨hh2, hh3, hh32, hdx, hb2, h4, hvh, htag,
                h4'⟩, ⟨hfld', hvn, hL, hus2, hus32, hcn2, hcnu0, hcnu, hnwl⟩⟩ := E2 ()
    all_goals try
      xcut (.pz1c σ xi φ bw dw)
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
      rw [ConLecheX86.F2.Prove.Env.sw64_u32_mul8, BitVec.toNat_ofNat, hnwv]; lia
    have E3 := fun (_ : Unit) => (⟨⟨hM, hbx, hbw, hsp, hdf, h14t, h15t, h12, h14⟩, ⟨h15, hal, hlo8, hlim, hφn, hφt,
        hφx, ha32, htop'⟩, ⟨hvb, htnb, hwb, hzb, hvc, hfh, hlh, hdxh, hh2⟩, ⟨hh3, hh32, hdx, hb0, hb2, h4, hvh, htag,
        h4'⟩, ⟨hfld', hvn, hL, hus2, hus32, hcn2, hcn32, hcnu0, hcnu⟩, ⟨hcnv, hnwl, hb4, hnz, hw0, hw, hfind⟩⟩ :
        (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
    clear hM hbx hbw hsp hdf h14t h15t h12 h14 h15 hal hlo8 hlim hφn hφt hφx ha32 htop' hvb htnb hwb hzb hvc hfh hlh
      hdxh hh2 hh3 hh32 hdx hb0 hb2 h4 hvh htag h4' hfld' hvn hL hus2 hus32 hcn2 hcn32 hcnu0 hcnu hcnv hnwl hb4 hnz
      hw0 hw hfind
    xrun hk
    all_goals obtain ⟨⟨hM, hbx, hbw, hsp, hdf, h14t, h15t, h12, h14⟩, ⟨h15, hal, hlo8, hlim, hφn, hφt, hφx, ha32,
                htop'⟩, ⟨hvb, htnb, hwb, hzb, hvc, hfh, hlh, hdxh, hh2⟩, ⟨hh3, hh32, hdx, hb0, hb2, h4, hvh, htag,
                h4'⟩, ⟨hfld', hvn, hL, hus2, hus32, hcn2, hcn32, hcnu0, hcnu⟩, ⟨hcnv, hnwl, hb4, hnz, hw0, hw, hfind⟩⟩
                := E3 ()
    all_goals try
      xcut (.pz1c σ xi φ bw dw)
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
    all_goals rw [show n - 1 + 1 = n by lia] at hwc
    all_goals first
     | (
      have htn : (BitVec.setWidth 8 (xi.img.us.getD (BitVec.setWidth 64 bw).toNat 0#32) == 5#8) = false := by assumption
      xcut (.pz2c σ xi φ x.a.a bw dw)
      · refine ⟨?_, hM.trans (st2_first hwc), hbx, hbw, hla, hlb⟩
        unfold InPre
        exact ⟨hsp, by first | rfl | exact hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
          by lia, by lia, by lia, hrep, hacc, hG, hX, hX_pk⟩
      · simp only [InMemB, FrameB]
        rw [kc_split, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B xi.env =
            ConLecheX86.Prove.Env.EnvCells x.S xi.env from rfl]
        simp only [ConLecheX86.Prove.Env.EnvCells, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [← h15, ← h14]
        xsep hm)
     | (
      have htb : BitVec.setWidth 8 (xi.img.us.getD (BitVec.setWidth 64 bw).toNat 0#32) = 5#8 := by assumption
      rw [hzb] at htb
      obtain ⟨f1, b1, rfl⟩ := app_of_tag5 (tag_of_eq htnb htb (by decide))
      exact (hno ⟨⟨f0, a0, hvc⟩, ⟨f1, b1, hvb⟩⟩).elim)

set_option maxHeartbeats 16000000 in
/-- **The region at `defeq_lazy__s_pi0`**: `whnf_core`'s frame-less exit of the first side, inline. An application
whose spine head is a constant with a nonzero name word whose record is not a recursor's is its own cheap
`whnf_core` answer (`WcSlot`), its spine head in `rcx`; on at the second
side's walk (`defeq_lazy__pz2i_l`) when that is an application, at the call `defeq_lazy__pz2_c` when it is none. Any other first side goes to `defeq_lazy__pz1_c`, the call. -/
theorem r_spi0 {k : Nat} (hk : XInfixAt code k) (n : Nat) (hn1 : 1 ≤ n)
    (W : KView) (hV : V = ConLecheX86.F2.Prove.F7.KView.withEnv W) (hKC : WcSlot K)
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (σ : RState) (xi : KImg V) (φ : Nat) (hw bw : BitVec 32)
    (dw : BitVec 64) :
    (cuts V K PI LDS LR n x R ra t).Region ((lazyNeC V K PI LDS LR n).Outcome 0 x R ra t) (.spi0 σ xi φ hw bw dw) := by
  subst hV
  xenter hk
  obtain ⟨hin, hM, hbx, hbw, hia, hib, hfh⟩ := hpre
  have hla := hia.live
  have hlb := hib.live
  have hin0 := hin
  obtain ⟨hsp, hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim, hφn, hφt, hφx, hrep,
    hacc, hG, hX, hX_pk⟩ := hin
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hacc' := hacc.of_geom hG
  have hok := hrep.1
  have hcap0 : xi.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf2.cap_le
  have hB : RdOK s.regs.r15.toBitVec (4 * xi.img.us.length) := by rw [h15]; exact hacc'.1.2.1
  have hB1 : RdOK s.regs.r15.toBitVec (4 * xi.img.us.length) := hB
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc'.1.1
  have hS1 : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hSw
  have hE1 : RdOK xi.env.eb (8 * xi.env.ews.length) := RdOK.of_wr hacc'.2.2.1.1
  have htop' : φ < 2 ^ 64 := by unfold fuelTop at hφt; lia
  obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp hlb
  have htnb := viewE_tag8 hok hvb
  have hwb := viewE_span hok hvb
  simp only [handle_eq] at hwb
  have hzb : (BitVec.setWidth 64 bw).toNat = x.a.b := zx_cell hbw
  have hbw0 : (BitVec.setWidth 64 bw).toNat < xi.img.us.length := by lia
  obtain ⟨f0, a0, hvc⟩ := hia
  obtain ⟨hh, hhe⟩ : ∃ h, hw.toNat = h := ⟨_, rfl⟩
  rw [hhe] at hfh
  have hdxh : (BitVec.setWidth 64 hw).toNat = hh := zx_cell hhe
  have hlh : (σ.store.viewE? hh).isSome := appFnS_end _ _ _ (Nat.lt_succ_self _) hfh
  simp only [InMemH]
  xstep 2
  refine wk_cells (P' := InMemH _ x R ra t xi φ hw bw dw s.regs.rsp.toBitVec) (by unfold InMemH; xent) (wk_cells (inH_inB _) ?_)
  simp only [InMemB, FrameB]
  rw [kc_split, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B xi.env =
      ConLecheX86.Prove.Env.EnvCells x.S xi.env from rfl]
  simp only [ConLecheX86.Prove.Env.EnvCells, KnotWords, LimitCell, FuelCell, TowerCell]
  rw [← h15, ← h14]
  ·
    obtain ⟨vh, hvh⟩ := Option.isSome_iff_exists.mp hlh
    obtain ⟨htag, hfld, hh2, hh3, hh32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvh
    have hdx : (BitVec.setWidth 64 hw).toNat = hh := hdxh
    have hb0 : (BitVec.setWidth 64 hw).toNat < xi.img.us.length := by lia
    have hb2 : (BitVec.setWidth 64 hw).toNat + 2 < xi.img.us.length := by lia
    have E5 := fun (_ : Unit) => (⟨⟨hM, hbx, hbw, hsp, hdf, h14t, h15t, h12, h14⟩, ⟨h15, hal, hlo8, hlim, hφn, hφt,
        hφx, ha32, htop'⟩, ⟨hvb, htnb, hwb, hzb, hbw0, hvc, hfh, hlh, hdxh⟩, ⟨hvh, htag, hh2, hh3, hdx⟩⟩ :
        (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _))
    clear hM hbx hbw hsp hdf h14t h15t h12 h14 h15 hal hlo8 hlim hφn hφt hφx ha32 htop' hvb htnb hwb hzb hbw0 hvc hfh
      hlh hdxh hvh htag hh2 hh3 hdx
    xstep 3
    all_goals obtain ⟨⟨hM, hbx, hbw, hsp, hdf, h14t, h15t, h12, h14⟩, ⟨h15, hal, hlo8, hlim, hφn, hφt, hφx, ha32,
                htop'⟩, ⟨hvb, htnb, hwb, hzb, hbw0, hvc, hfh, hlh, hdxh⟩, ⟨hvh, htag, hh2, hh3, hdx⟩⟩ := E5 ()
    all_goals try
      xcut (.spz1c σ xi φ bw dw)
      · have h4n : (BitVec.setWidth 8 (xi.img.us.getD hh 0#32) == 4#8) = false := by rw [← hdx]; assumption
        exact ⟨hin0, hM.trans (stT_no (pairInd_no hok.wf hla hlb fun hp => notInd_tag hfh hvh (tag_of_ne (viewE_tag8 hok hvh) h4n (by decide)) hp.1)), hbx, hbw, hla, hib⟩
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
    have hcnv : (BitVec.setWidth 64 (xi.img.us.getD ((BitVec.setWidth 64 hw).toNat + 2) 0#32)).toNat = cn := by
      rw [hdx, hcnu]; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext hcn32
    have hnwl := ConLecheX86.F2.Prove.Env.name_word_lt_nat hok hvn
    have hb4 : (BitVec.setWidth 64 (xi.img.us.getD ((BitVec.setWidth 64 hw).toNat + 2) 0#32)).toNat + 4 <
        xi.img.us.length := by lia
    have E6 := fun (_ : Unit) => (⟨⟨hM, hbx, hbw, hsp, hdf, h14t, h15t, h12, h14⟩, ⟨h15, hal, hlo8, hlim, hφn, hφt,
        hφx, ha32, htop'⟩, ⟨hvb, htnb, hwb, hzb, hbw0, hvc, hfh, hlh, hdxh⟩, ⟨hh2, hh3, hh32, hdx, hb2, h4, hvh, htag,
        h4'⟩, ⟨hfld', hvn, hL, hus2, hus32, hcn2, hcnu0, hcnu, hnwl⟩⟩ :
        (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
    clear hM hbx hbw hsp hdf h14t h15t h12 h14 h15 hal hlo8 hlim hφn hφt hφx ha32 htop' hvb htnb hwb hzb hbw0 hvc hfh
      hlh hdxh hh2 hh3 hh32 hdx hb2 h4 hvh htag h4' hfld' hvn hL hus2 hus32 hcn2 hcnu0 hcnu hnwl
    xstep 4
    all_goals obtain ⟨⟨hM, hbx, hbw, hsp, hdf, h14t, h15t, h12, h14⟩, ⟨h15, hal, hlo8, hlim, hφn, hφt, hφx, ha32,
                htop'⟩, ⟨hvb, htnb, hwb, hzb, hbw0, hvc, hfh, hlh, hdxh⟩, ⟨hh2, hh3, hh32, hdx, hb2, h4, hvh, htag,
                h4'⟩, ⟨hfld', hvn, hL, hus2, hus32, hcn2, hcnu0, hcnu, hnwl⟩⟩ := E6 ()
    all_goals try
      xcut (.spz1c σ xi φ bw dw)
      · have hz0 : xi.img.us.getD (cn + 4) 0#32 = 0#32 := by rw [← hcnv]; assumption
        have hn0 : ConLecheX86.F2.Prove.Env.nw xi.img.us cn = 0 := by rw [ConLecheX86.F2.Prove.Env.nw_toNat, hz0]; rfl
        exact ⟨hin0, hM.trans (stT_no (pairInd_no hok.wf hla hlb fun hp => notInd_far hfh hvh (link_none hrep.2.2.1.1 hvn hn0) hp.1)), hbx, hbw, hla, hib⟩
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
    have E7 := fun (_ : Unit) => (⟨⟨hM, hbx, hbw, hsp, hdf, h14t, h15t, h12, h14⟩, ⟨h15, hal, hlo8, hlim, hφn, hφt,
        hφx, ha32, htop'⟩, ⟨hvb, htnb, hwb, hzb, hvc, hfh, hlh, hdxh, hh2⟩, ⟨hh3, hh32, hdx, hb0, hb2, h4, hvh, htag,
        h4'⟩, ⟨hfld', hvn, hL, hus2, hus32, hcn2, hcn32, hcnu0, hcnu⟩, ⟨hcnv, hnwl, hb4, hnz, hw0, hw, hfind⟩⟩ :
        (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
    clear hM hbx hbw hsp hdf h14t h15t h12 h14 h15 hal hlo8 hlim hφn hφt hφx ha32 htop' hvb htnb hwb hzb hvc hfh hlh
      hdxh hh2 hh3 hh32 hdx hb0 hb2 h4 hvh htag h4' hfld' hvn hL hus2 hus32 hcn2 hcn32 hcnu0 hcnu hcnv hnwl hb4 hnz
      hw0 hw hfind
    xrun hk
    all_goals obtain ⟨⟨hM, hbx, hbw, hsp, hdf, h14t, h15t, h12, h14⟩, ⟨h15, hal, hlo8, hlim, hφn, hφt, hφx, ha32,
                htop'⟩, ⟨hvb, htnb, hwb, hzb, hvc, hfh, hlh, hdxh, hh2⟩, ⟨hh3, hh32, hdx, hb0, hb2, h4, hvh, htag,
                h4'⟩, ⟨hfld', hvn, hL, hus2, hus32, hcn2, hcn32, hcnu0, hcnu⟩, ⟨hcnv, hnwl, hb4, hnz, hw0, hw, hfind⟩⟩
                := E7 ()
    all_goals try
      xcut (.spz1c σ xi φ bw dw)
      · have hk6 : BitVec.setWidth 8 (xi.env.ews.getD (ConLecheX86.F2.Prove.Env.nw xi.img.us cn) 0#64) = 6#8 := by rw [← hix]; assumption
        exact ⟨hin0, hM.trans (stT_no (pairInd_no hok.wf hla hlb fun hp => notInd_kind hfh hvh hfindH hcrec (fun h => absurd (hk6.symm.trans h) (by decide)) hp.1)), hbx, hbw, hla, hib⟩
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
    all_goals rw [show n - 1 + 1 = n by lia] at hwc
    xcut (.pz2i σ xi φ bw dw)
    · refine ⟨?_, hM, hbx, hbw, ⟨f0, a0, hvc⟩, hib, hwc, ⟨cn, hh, us', hfh, hdx, hvh, hw⟩, hzb⟩
      unfold InPre
      exact ⟨hsp, by first | rfl | exact hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
        by lia, by lia, by lia, hrep, hacc, hG, hX, hX_pk⟩
    · simp only [InMemB, FrameB]
      rw [kc_split, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B xi.env =
          ConLecheX86.Prove.Env.EnvCells x.S xi.env from rfl]
      simp only [ConLecheX86.Prove.Env.EnvCells, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [← h15, ← h14]
      xsep hm

set_option maxHeartbeats 4000000 in
/-- **The region at `defeq_lazy__pz1_c`**: the cheap `whnf_core` of the first side, called; on at
`defeq_lazy__pz2` with its answer, `rcx` cleared. -/
theorem r_pz1c {k : Nat} (hk : XInfixAt code k) (n : Nat) (hK : KnotMeets V K n)
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (σ : RState) (xi : KImg V) (φ : Nat) (bw : BitVec 32)
    (dw : BitVec 64) :
    (cuts V K PI LDS LR n x R ra t).Region ((lazyNeC V K PI LDS LR n).Outcome 0 x R ra t) (.pz1c σ xi φ bw dw) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim, hφn, hφt, hφx, hrep,
    hacc, hG, hX, hX_pk⟩, hM, hbx, hbw, hla, hlb⟩ := hpre
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hneed : x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  simp only [InMemB, FrameB]
  xrun hk
  xcallK hK.whnfCore with (ConLecheX86.F2.Prove.F7.KArgs.next V x xi σ φ (⟨x.a.a, true, x.a.d⟩ : HFD)) (frame := F1)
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
  intro s1 a' σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
  simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
  have hG1 : KGeom V x.x x1 := hG.trans hgeo1
  have hX1 : x.σ.store.Ext σ1.store := hX.trans hext1
  have hX1_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hX hext1 hX_pk hext1_pk
  have hΨ1 : φ1 ≤ φ := hφ1
  have hΦ1 : φ1 ≤ x.φ := Nat.le_trans hφ1 hφx
  have ha'32 : a' < 2 ^ 32 := hres1.2.lt32 hrep1.1.wf
  have hza : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = a' := zx32 hres1.1 ha'32
  xrun hk
  xcut (.pz2 σ1 x1 φ1 a' bw dw)
  · refine ⟨?_, hM.trans (st2_first hm1), hza, hbw, hres1.2, hlb.ext hext1, headZ_of_zero (by first | rfl | simp)⟩
    unfold InPre
    exact ⟨hsp, by first | rfl | exact hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
      Nat.le_trans hΨ1 hφn, Nat.le_trans hΨ1 hφt, hΦ1, hrep1, hacc, hG1, hX1, hX1_pk⟩
  · simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell]
    xsep hm

set_option maxHeartbeats 4000000 in
/-- **The region at `defeq_lazy__s_pz1_c`**: the cheap `whnf_core` of the first side, called; on at
`defeq_lazy__s_pz2` with its answer, `rcx` cleared. -/
theorem r_spz1c {k : Nat} (hk : XInfixAt code k) (n : Nat) (hK : KnotMeets V K n)
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (σ : RState) (xi : KImg V) (φ : Nat) (bw : BitVec 32)
    (dw : BitVec 64) :
    (cuts V K PI LDS LR n x R ra t).Region ((lazyNeC V K PI LDS LR n).Outcome 0 x R ra t) (.spz1c σ xi φ bw dw) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim, hφn, hφt, hφx, hrep,
    hacc, hG, hX, hX_pk⟩, hM, hbx, hbw, hla, hib⟩ := hpre
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hneed : x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  simp only [InMemB, FrameB]
  xrun hk
  xcallK hK.whnfCore with (ConLecheX86.F2.Prove.F7.KArgs.next V x xi σ φ (⟨x.a.a, true, x.a.d⟩ : HFD)) (frame := F1)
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
  intro s1 a' σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
  simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
  have hG1 : KGeom V x.x x1 := hG.trans hgeo1
  have hX1 : x.σ.store.Ext σ1.store := hX.trans hext1
  have hX1_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hX hext1 hX_pk hext1_pk
  have hΨ1 : φ1 ≤ φ := hφ1
  have hΦ1 : φ1 ≤ x.φ := Nat.le_trans hφ1 hφx
  have ha'32 : a' < 2 ^ 32 := hres1.2.lt32 hrep1.1.wf
  have hza : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = a' := zx32 hres1.1 ha'32
  xrun hk
  xcut (.spz2 σ1 x1 φ1 a' bw dw)
  · refine ⟨?_, hM.trans (st2_first hm1), hza, hbw, hres1.2, hib.ext hext1, headZ_of_zero (by first | rfl | simp)⟩
    unfold InPre
    exact ⟨hsp, by first | rfl | exact hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
      Nat.le_trans hΨ1 hφn, Nat.le_trans hΨ1 hφt, hΦ1, hrep1, hacc, hG1, hX1, hX1_pk⟩
  · simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell]
    xsep hm

end ConLecheX86.F2.Prove.F7.V13.DefeqLazy
