import ConLecheX86.F2.Prove.F7.V13.TwoTypesFacts
import ConLecheX86.F2.Prove.F7.V13.TwoPairsCuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.DefeqC
open ConLeche

namespace ConLecheX86.F2.Prove.F7.V13.DefeqLazy
open_if_ns ConLecheX86.Prove

open ConLecheX86.F2.Prove.F7.DefeqLazy (st1 stT stT_no stT_yes IndApp PairInd pairInd_no pairInd_yes st2 st2b st3 tailL tailU tailP tailF LzM kc_split RM.match_some
  RM.match_none st2_first st2b_run tailL_verdict tailL_unknown headIsProj_run tailP_stuck rax_ob rax_ob2 isProj_of_tag notProj_of_tag tag_of_eq tag_of_ne qd_apps
  WcSlot ls_word node_lt kind6_ne headZ_of headZ_of_zero)

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH) (PI : KnotH → EnvV → Nat → H → H → RM Bool)
  (LDS : Bool → KnotH → EnvV → Nat → H → H → RM DeltaStepH)
  (LR : Bool → KnotH → EnvV → Nat → H → H → RM LazyResH)

set_option maxHeartbeats 4000000 in
theorem r_q2h {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (σ : RState) (xi : KImg V) (φ : Nat) (a b : Handle) (bw : BitVec 32) (dw : BitVec 64) :
    (cuts V K PI LDS LR n x R ra t).Region ((lazyNeC V K PI LDS LR n).Outcome 0 x R ra t) (.q2h σ xi φ a b bw dw) := by
  xenter hk
  obtain ⟨hin, hM, hbx, hbw, hla, hlb, hz, ⟨hb, hfb, hrb, hlb'⟩⟩ := hpre
  have hin0 := hin
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrep, -⟩ := hin
  have hb32 : hb < 2 ^ 32 := hlb'.lt32 hrep.1.wf
  xrun hk
  xcut (.q2c σ xi φ a b bw dw)
  · exact ⟨hin0, hM, hbx, hbw, hla, hlb, hz, headZ_of hfb (zx32 hrb hb32) hlb'⟩
  · exact hm

set_option maxHeartbeats 16000000 in
theorem r_two {k2 : Nat} (hk2 : XInfixAt TwoTypes.code k2) (n : Nat) (hn1 : 1 ≤ n)
    (W : KView) (hV : V = ConLecheX86.F2.Prove.F7.KView.withEnv W) (hKC : WcSlot K)
    (x : KArgs V HHD) (hab : x.a.a ≠ x.a.b) (R : SepProp) (ra : Int64) (t : MachineData) (σ : RState) (xi : KImg V) (φ : Nat) (na nb : Handle)
    (bw : BitVec 32) (dw : BitVec 64)
    (hpairs : ∀ (s : MachineData) (aw : BitVec 32) (b0 : BitVec 64) (h : Handle) (T : MachineState → Prop), TwoPairs.Fix V x t dw b0 → TwoPairs.Now V n x t b0 σ xi φ s →
      s.regs.rsp.toBitVec = b0 → s.regs.rdi.toBitVec.toNat = x.a.a → s.regs.rsi.toBitVec.toNat = x.a.b → (s.dmem ⊨ InMemR V x R ra t xi φ aw bw dw b0) → aw.toNat = x.a.a → bw.toNat = x.a.b →
      IsApp σ x.a.a → IsApp σ x.a.b → Red.appFnS σ.store x.a.a = some h → Red.appFnS σ.store x.a.b = some h → LzM V K PI LDS LR n x x.σ = TwoPairs.Dst V K n x σ →
      (∀ st, (lazyNeC V K PI LDS LR n).Outcome 0 x R ra t st → T st) → Runs (Kraken.Labels.label! "defeq_two_types__walk") s T) :
    (cuts V K PI LDS LR n x R ra t).Region ((lazyNeC V K PI LDS LR n).Outcome 0 x R ra t) (.two σ xi φ na nb bw dw) := by
  subst hV
  xenter hk2
  obtain ⟨hin, hM, hbx, hbw, hia, hib, hwA, ⟨ha, usa, hfa, hra, hva, hwa⟩, ⟨hb, usb, hfb, hrb, hvb, hwb⟩, hr10, hr11⟩ := hpre
  have hla := hia.live
  have hlb := hib.live
  have hin0 := hin
  obtain ⟨hsp, hdf, hkept, hsv, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim, hφn, hφt, hφx, hrep,
    hacc, hG, hX, hX_pk⟩ := hin
  have he11 : s.regs.r11.toBitVec = xi.env.eb := hr11 rfl
  have hacc' := hacc.of_geom hG
  have hok := hrep.1
  have hB : RdOK s.regs.r15.toBitVec (4 * xi.img.us.length) := by rw [h15]; exact hacc'.1.2.1
  have hE1 : RdOK s.regs.r11.toBitVec (8 * xi.env.ews.length) := by rw [he11]; exact RdOK.of_wr hacc'.2.2.1.1
  obtain ⟨va, hna⟩ := ConLecheX86.Prove.F7.WhnfCore.R3Aux.const_name' hok.wf hva
  obtain ⟨vb, hnb⟩ := ConLecheX86.Prove.F7.WhnfCore.R3Aux.const_name' hok.wf hvb
  obtain ⟨ca, hHa, hFa, hRa⟩ := link_some hrep.2.2.1.1 hna hwa
  obtain ⟨cb, hHb, hFb, hRb⟩ := link_some hrep.2.2.1.1 hnb hwb
  have hoa := hRa.1
  have hob := hRb.1
  have het := hrep.2.2.1.1.et_le
  have hgeo := hrep.2.2.1.1.eb_geom
  obtain ⟨htaga, hflda, hha2, hha3, hha32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hva
  obtain ⟨-, -, -, -, hhb32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvb
  have hfld' : u64At xi.img.us (ha + 2) = pack na usa := hflda
  obtain ⟨Ls, hL⟩ := ConLecheX86.Prove.F7.WhnfCore.R3Aux.const_us hok.wf hva
  obtain ⟨-, hus2, hus32⟩ := ls_word hok hL
  obtain ⟨hcn2, hcn32⟩ := node_lt hok hna
  simp only [Handle] at hus32 hus2 hcn32 hcn2 hfld'
  obtain ⟨hcnu0, -⟩ := u64At_pack hfld' hcn32 hus32
  have hcnu : xi.img.us.getD (ha + 2) 0#32 = BitVec.ofNat 32 na := hcnu0
  have hcnv : (BitVec.setWidth 64 (xi.img.us.getD (s.regs.rcx.toBitVec.toNat + 2) 0#32)).toNat = na := by
    rw [hra, hcnu]; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext hcn32
  have hnwl := ConLecheX86.F2.Prove.Env.name_word_lt_nat hok hna
  have hc2 : s.regs.rcx.toBitVec.toNat + 2 < xi.img.us.length := by lia
  have hb4 : (BitVec.setWidth 64 (xi.img.us.getD (s.regs.rcx.toBitVec.toNat + 2) 0#32)).toNat + 4 < xi.img.us.length := by lia
  have hnwa := ConLecheX86.F2.Prove.Env.nw_toNat xi.img.us na
  have hu32 := (xi.img.us.getD (na + 4) 0#32).isLt
  have hixa : (BitVec.setWidth 64 (xi.img.us.getD (na + 4) 0#32) * 8#64).toNat / 8 = ConLecheX86.F2.Prove.Env.nw xi.img.us na := by
    rw [ConLecheX86.F2.Prove.Env.sw64_u32_mul8, BitVec.toNat_ofNat, hnwa]; lia
  have hr10' : s.regs.r10.toBitVec = BitVec.ofNat 64 (ConLecheX86.F2.Prove.Env.nw xi.img.us nb) := by
    rw [← hr10, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hnb32 : ConLecheX86.F2.Prove.Env.nw xi.img.us nb < 2 ^ 32 := by
    rw [ConLecheX86.F2.Prove.Env.nw_toNat]; exact (xi.img.us.getD (nb + 4) 0#32).isLt
  have hixb : (s.regs.r10.toBitVec * 8#64).toNat / 8 = ConLecheX86.F2.Prove.Env.nw xi.img.us nb := by
    rw [BitVec.toNat_mul, hr10]; simp only [BitVec.toNat_ofNat]; lia
  simp only [InMemB, FrameB]
  rw [kc_split, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B xi.env =
      ConLecheX86.Prove.Env.EnvCells x.S xi.env from rfl]
  simp only [ConLecheX86.Prove.Env.EnvCells, KnotWords, LimitCell, FuelCell, TowerCell]
  rw [← h15, ← he11]
  obtain ⟨f0, a0, hvA⟩ := id hia
  obtain ⟨f1, b1, hvB⟩ := id hib
  have hqn := qd_apps (k := K x.fe n x.e) (d := x.a.d) hab hvA hvB rfl rfl
  have hwB : (BitVec.setWidth 8 (xi.env.ews.getD (ConLecheX86.F2.Prove.Env.nw xi.img.us nb) 0#64) == 6#8) = false →
      (K x.fe n x.e).whnfCore true x.a.d x.a.b σ = .ok (x.a.b, σ) := by
    intro h6
    have hnr : ∀ cv mI rP isK rules, x.fe.findV σ.store nb ≠ some (.recInfo cv mI rP isK rules) := by
      intro cv mI rP isK rules h
      rw [hFb] at h
      cases h
      exact ConLecheX86.Prove.F7.WhnfCore.R3Aux.r3_kind_ne hRb h6 cv mI rP isK rules rfl
    have hwc := hKC (f := n - 1) (e := x.e) (d := x.a.d) hvB hfb hvb hnr
    rwa [show n - 1 + 1 = n by lia] at hwc
  have hZa : ConLecheX86.F2.Prove.F7.Arm.HeadZ σ x.a.a s.regs.rcx.toBitVec := headZ_of hfa hra (Option.isSome_iff_exists.mpr ⟨_, hva⟩)
  have hRbh : ConLecheX86.F2.Prove.F7.Arm.HeadR σ x.a.b s.regs.rdx.toBitVec := ⟨hb, hfb, hrb, Option.isSome_iff_exists.mpr ⟨_, hvb⟩⟩
  have hNo : ¬ PairInd x.fe σ x.a.a x.a.b → (BitVec.setWidth 8 (xi.env.ews.getD (ConLecheX86.F2.Prove.Env.nw xi.img.us nb) 0#64) == 6#8) = false →
      LzM (ConLecheX86.F2.Prove.F7.KView.withEnv W) K PI LDS LR n x x.σ =
        tailL x.e (K x.fe n x.e) x.fe (LDS x.e (K x.fe n x.e) x.fe) (LR x.e (K x.fe n x.e) x.fe) x.a.d x.a.a x.a.b σ := fun hp h6 =>
    (((hM.trans (stT_no (pairInd_no hok.wf hla hlb hp))).trans (st2_first hwA)).trans (st2b_run (hwB h6))).trans (RM.match_none hqn)
  clear hsp hdf hkept hsv h14t h15t h12 h14 hal hlo8 harea hsr hsw hlim hφn hφt hφx hG hX hX_pk hfld' hflda hcnu0 hL hus2 hus32 hr10' hnb32 hacc
  xstep 3
  next =>
    have h6 : BitVec.setWidth 8 (xi.env.ews.getD (ConLecheX86.F2.Prove.Env.nw xi.img.us nb) 0#64) = 6#8 := by rw [← hixb]; assumption
    xcut (.pz2c σ xi φ x.a.a bw dw)
    · exact ⟨hin0, hM.trans ((stT_no (pairInd_no hok.wf hla hlb fun hp => notInd_kind hfb hvb hHb hRb (fun h => absurd (h6.symm.trans h) (by decide)) hp.2)).trans
        (st2_first hwA)), hbx, hbw, hla, hlb⟩
    · simp only [InMemB, FrameB]
      rw [kc_split, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B xi.env =
          ConLecheX86.Prove.Env.EnvCells x.S xi.env from rfl]
      simp only [ConLecheX86.Prove.Env.EnvCells, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [← h15, ← he11]
      xsep hm
  have h6 : (BitVec.setWidth 8 (xi.env.ews.getD (ConLecheX86.F2.Prove.Env.nw xi.img.us nb) 0#64) == 6#8) = false := by rw [← hixb]; assumption
  xstep 2
  next =>
    have h4 : (BitVec.setWidth 8 (xi.env.ews.getD (ConLecheX86.F2.Prove.Env.nw xi.img.us nb) 0#64) == 4#8) = false := by rw [← hixb]; assumption
    xcut (.q2h σ xi φ x.a.a x.a.b bw dw)
    · exact ⟨hin0, hNo (fun hp => notInd_kind hfb hvb hHb hRb (beq_eq_false_iff_ne.mp h4) hp.2) h6, hbx, hbw, hla, hlb, hZa, hRbh⟩
    · simp only [InMemB, FrameB]
      rw [kc_split, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B xi.env =
          ConLecheX86.Prove.Env.EnvCells x.S xi.env from rfl]
      simp only [ConLecheX86.Prove.Env.EnvCells, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [← h15, ← he11]
      xsep hm
  have h4b : BitVec.setWidth 8 (xi.env.ews.getD (ConLecheX86.F2.Prove.Env.nw xi.img.us nb) 0#64) = 4#8 := by rw [← hixb]; assumption
  xstep 2
  rw [hcnv]
  xstep 2
  next =>
    have h4 : (BitVec.setWidth 8 (xi.env.ews.getD (ConLecheX86.F2.Prove.Env.nw xi.img.us na) 0#64) == 4#8) = false := by rw [← hixa]; assumption
    xcut (.q2h σ xi φ x.a.a x.a.b bw dw)
    · exact ⟨hin0, hNo (fun hp => notInd_kind hfa hva hHa hRa (beq_eq_false_iff_ne.mp h4) hp.1) h6, hbx, hbw, hla, hlb, hZa, hRbh⟩
    · simp only [InMemB, FrameB]
      rw [kc_split, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B xi.env =
          ConLecheX86.Prove.Env.EnvCells x.S xi.env from rfl]
      simp only [ConLecheX86.Prove.Env.EnvCells, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [← h15, ← he11]
      xsep hm
  have h4a : BitVec.setWidth 8 (xi.env.ews.getD (ConLecheX86.F2.Prove.Env.nw xi.img.us na) 0#64) = 4#8 := by rw [← hixa]; assumption
  have hP : PairInd x.fe σ x.a.a x.a.b := ⟨ind_yes hia hfa hva hHa hRa h4a, ind_yes hib hfb hvb hHb hRb h4b⟩
  have hU : LzM (ConLecheX86.F2.Prove.F7.KView.withEnv W) K PI LDS LR n x x.σ =
      tailU x.e (K x.fe n x.e) x.fe (LDS x.e (K x.fe n x.e) x.fe) x.a.d x.a.a x.a.b σ := hM.trans (stT_yes (pairInd_yes hP) hwA (hwB h6) hqn)
  have hU2 : LzM (ConLecheX86.F2.Prove.F7.KView.withEnv W) K PI LDS LR n x x.σ = tailP x.e (K x.fe n x.e) x.fe x.a.d x.a.a x.a.b σ :=
    hU.trans (RM.ite_false (ProjPair.dpp_na hvA hvB (by simp only [tagOf]; decide)))
  have hPa : headIsProjH x.a.a σ = .ok (false, σ) := headIsProj_run hfa hva
  have hPb : headIsProjH x.a.b σ = .ok (false, σ) := headIsProj_run hfb hvb
  have hT : LzM (ConLecheX86.F2.Prove.F7.KView.withEnv W) K PI LDS LR n x x.σ = M3c.defeqStuckHF2 x.e (K x.fe n x.e) x.fe x.a.d x.a.a x.a.b σ :=
    hU2.trans (tailP_stuck hPa hPb)
  xstep 2
  next =>
    xcut (.stuck σ xi φ x.a.a x.a.b bw dw)
    · exact ⟨hin0, hT, hbx, hbw, hla, hlb⟩
    · simp only [InMemB, FrameB]
      rw [kc_split, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B xi.env =
          ConLecheX86.Prove.Env.EnvCells x.S xi.env from rfl]
      simp only [ConLecheX86.Prove.Env.EnvCells, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [← h15, ← he11]
      xsep hm
  have hcd : ha = hb := by
    have hq : BitVec.setWidth 32 s.regs.rcx.toBitVec = BitVec.setWidth 32 s.regs.rdx.toBitVec := by assumption
    have hq' := congrArg BitVec.toNat hq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hra, hrb] at hq'
    exact (Nat.mod_eq_of_lt hha32).symm.trans (hq'.trans (Nat.mod_eq_of_lt hhb32))
  subst hcd
  obtain ⟨hsp, hdf, hkept, hsv, h14t, h15t, h12, h14, -, hal, hlo8, harea, hsr, hsw, hlim, hφn, hφt, hφx, -, hacc, hG, hX, hX_pk⟩ := id hin0
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep.1.wf
  xstep 4
  refine nil_exit (l := "defeq_two_types__walk") (label_head (b := TwoPairs.code) hk2.append_right rfl) ?_
  refine exit_runs fun mm hmm => ?_
  refine hpairs _ (BitVec.setWidth 32 s.regs.rbx.toBitVec) s.regs.rsp.toBitVec ha _ ?fix ?now rfl ?rdi ?rsi ?mem (cell_of hbx ha32) hbw hia hib hfa hfb hT
    fun st h => Or.inl h
  case fix => exact ⟨hsp, h12, hal, hlo8, harea, hsr, hsw, hlim, ⟨by rw [← h14t]; exact h14, by rw [← h15t]; exact h15⟩, hacc⟩
  case now =>
    exact ⟨rfl, by first | rfl | exact hdf, hkept, hsv.1, hsv.2.1, hsv.2.2, h14t, h15t, hφn, hφt, hφx, hrep, hG, hX, hX_pk, hla, hlb⟩
  case rdi => exact zx32 hbx ha32
  case rsi => exact zx_cell hbw
  case mem =>
    simp only [InMemR]
    rw [kc_split, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B xi.env =
        ConLecheX86.Prove.Env.EnvCells x.S xi.env from rfl]
    simp only [ConLecheX86.Prove.Env.EnvCells, KnotWords, LimitCell, FuelCell, TowerCell]
    rw [← h15, ← he11]
    xsep hmm

end ConLecheX86.F2.Prove.F7.V13.DefeqLazy
