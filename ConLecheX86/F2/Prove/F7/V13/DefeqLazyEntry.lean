import ConLecheX86.F2.Prove.F7.V13.TwoTypesFacts
import ConLecheX86.F2.Prove.F7.V13.ArmNe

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

/-- The 40-byte frame below `r`, cut from the stack area: the caller's `rbx`, 8 bytes, the answer cell and the 4 bytes above
it, the depth, the second side and the 4 bytes above it. -/
theorem frame40E {lo r : BitVec 64} (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗
      ((memRegion (r - 24#64) 4 ∗ memRegion (r - 20#64) 4) ∗ (memRegion (r - 32#64) 8 ∗
        ((memRegion (r - 40#64) 4 ∗ memRegion (r - 36#64) 4) ∗ memRegion lo ((r - 40#64).toNat - lo.toNat))))) := by
  have hlt := r.isLt
  have hb : (r - 40#64).toNat = r.toNat - 40 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have f := frame40 (lo := lo) (b := r - 40#64) (by lia) (by lia)
  rw [show r - 40#64 + 40#64 = r by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show r - 40#64 + 32#64 = r - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 40#64 + 24#64 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show r - 40#64 + 16#64 = r - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 40#64 + 20#64 = r - 20#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show r - 40#64 + 8#64 = r - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 40#64 + 4#64 = r - 36#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at f
  exact f

omit [XHost] in
/-- The memory behind the frame's stores, as an inner cut's. -/
theorem entry_to_inB {x : KArgs V HHD} {R : SepProp} {ra : Int64} {t s : MachineData} {x' : KImg V} {φ' : Nat}
    {bw : BitVec 32} {dw : BitVec 64} {m : DataMem} (hsaved : Kraken.X64.SysV.SavedRegs t s)
    (hm : m ⊨ (KCells V x.S x.B x' ∗ ((x.S + 56#64) ↦₆₄ x.lim ∗ (x.S + 64#64) ↦₆₄ BitVec.ofNat 64 φ' ∗
        (x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat) ∗
      memRegion x.lo ((s.regs.rsp.toBitVec - 40#64).toNat - x.lo.toNat) ∗
      ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗
      memRegion (s.regs.rsp.toBitVec - 24#64) 4 ∗ memRegion (s.regs.rsp.toBitVec - 20#64) 4 ∗
      ((s.regs.rsp.toBitVec - 32#64) ↦₆₄ dw) ∗ memRegion (s.regs.rsp.toBitVec - 36#64) 4 ∗
      ((s.regs.rsp.toBitVec - 40#64) ↦₃₂ bw) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R)) :
    m ⊨ InMemB V x R ra t x' φ' bw dw (s.regs.rsp.toBitVec - 40#64) := by
  obtain ⟨e1, -⟩ := hsaved
  rw [e1] at hm
  have a40 : s.regs.rsp.toBitVec - 40#64 + 40#64 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a32 : s.regs.rsp.toBitVec - 40#64 + 32#64 = s.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a24 : s.regs.rsp.toBitVec - 40#64 + 24#64 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a20 : s.regs.rsp.toBitVec - 40#64 + 20#64 = s.regs.rsp.toBitVec - 20#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a16 : s.regs.rsp.toBitVec - 40#64 + 16#64 = s.regs.rsp.toBitVec - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a8 : s.regs.rsp.toBitVec - 40#64 + 8#64 = s.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a4 : s.regs.rsp.toBitVec - 40#64 + 4#64 = s.regs.rsp.toBitVec - 36#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell, a40, a32, a24, a20, a16, a8, a4]
  xsep hm

set_option maxHeartbeats 4000000 in
/-- **The region at `defeq_lazy`**: the stack guard (a give-up below the limit); the frame (`rbx` pushed, 32 bytes), `a` into
`rbx`, `b` and `d` into the frame; the two header reads. A first side that is no application node calls `quick_defeq_ne`: an
answer returns, `none` goes to `defeq_lazy__q1n`. An application and a node that is none go to `defeq_lazy__q1n`, two
different application nodes to `defeq_lazy__s_q1n`, `quick_defeq`'s answer `none` from its model. Equal sides are excluded by
the contract. -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (hq : (quickNeC V K n).Meets 0 (Kraken.Labels.label! "quick_defeq_ne"))
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V K PI LDS LR n x R ra t).Region ((lazyNeC V K PI LDS LR n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨⟨hdi, hsi, hdx, hla, hlb⟩, hab⟩, hrep, hφn, hφt, hlim, -⟩,
    ⟨hacc, -, harea⟩⟩ := hpre
  replace hφn : x.φ ≤ n := Nat.le_trans hφn (Nat.min_le_left _ _)
  have hsv : s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 :=
    ⟨hsaved.2.1, hsaved.2.2.1, hsaved.2.2.2.1⟩
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  rw [← h14]
  xrun hk
  case ht =>
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end V Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
      (any_absorb (any_frame hm))
  case h.hf =>
    rename_i hg
    have hge : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hg; exact hg
    have h40 : x.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by
      have hl' : x.lo.toNat + 331776 ≤ x.lim.toNat := hlim; lia
    have h48 : x.lo.toNat + 48 ≤ s.regs.rsp.toBitVec.toNat := by
      have hl' : x.lo.toNat + 331776 ≤ x.lim.toNat := hlim; lia
    rw [frame40E h40]
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by lia)
    have hr40 : (s.regs.rsp.toBitVec - 40#64).toNat = s.regs.rsp.toBitVec.toNat - 40 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 40#64 - 8#64) := by
      have := harea.below (n := 48) h48
      rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 40#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    have hal' : (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0 := by lia
    have hneed' : x.lo.toNat + 0 + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat := by lia
    have hsp' : (s.regs.rsp.toBitVec - 40#64).toNat + 40 = t.regs.rsp.toBitVec.toNat := by
      rw [hr40, ← hsp]; lia
    have hlo8' : x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat := by lia
    have hroom : x.lim.toNat ≤ (s.regs.rsp.toBitVec - 40#64).toNat + 40 := by lia
    have hbx := zx32 hdi ha32
    have hbw : (BitVec.setWidth 32 s.regs.rsi.toBitVec).toNat = x.a.b := cell_of hsi hb32
    obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp hla
    obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp hlb
    have htna := viewE_tag8 hrep.1 hva
    have htnb := viewE_tag8 hrep.1 hvb
    have hwa := viewE_span hrep.1 hva
    have hwb := viewE_span hrep.1 hvb
    have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15]; exact hacc.1.2.1
    simp only [handle_eq] at hwa hwb
    rw [kc_split]
    rw [← h15]
    xrun hk
    any_goals (
      rename_i hta htb hne'
      first | rw [hbx] at hta | rw [hdi] at hta
      first | rw [hsi] at htb | rw [zx_cell hbw] at htb
      obtain ⟨f1, b1, rfl⟩ := app_of_tag5 (tag_of_eq htna hta (by decide))
      obtain ⟨f2, b2, rfl⟩ := app_of_tag5 (tag_of_eq htnb htb (by decide))
      have hqn := qd_apps (k := K x.fe n x.e) (d := x.a.d) hab hva hvb rfl rfl
      xcut (.sq1n x.σ x.x x.φ (BitVec.setWidth 32 s.regs.rsi.toBitVec) s.regs.rdx.toBitVec)
      · refine ⟨?_, (congrFun (ConLecheX86.F2.Prove.F7.DefeqLazy.lazy_eq ..) x.σ).trans (RM.match_none hqn), hbx, hbw,
          ⟨f1, b1, hva⟩, ⟨f2, b2, hvb⟩, hroom⟩
        unfold InPre
        exact ⟨hsp', by first | rfl | exact hdf, hkept, hsv, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2,
          hdx, h14, h15, hal', hlo8', harea', hsr, hsw, hlim, hφn, hφt, Nat.le_refl _,
          hrep, hacc, KGeom.refl _, Store.Ext.refl _, ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _⟩
      · rw [h15, ← kc_split, h14] at hm
        exact entry_to_inB V hsaved (by xsep hm))
    any_goals (
      rename_i hta htb
      first | rw [hbx] at hta | rw [hdi] at hta
      first | rw [hsi] at htb | rw [zx_cell hbw] at htb
      have h5a : tagOf (.e va) = 5 := tag_of_eq htna hta (by decide)
      have h5b : tagOf (.e vb) ≠ 5 := tag_of_ne htnb htb (by decide)
      have hqn := QuickDefeq.qd_none (k := K x.fe n x.e) (d := x.a.d) hab hva hvb
        (Or.inr ⟨by rw [h5a]; exact fun h => h5b h.symm, by rw [h5a]; lia⟩)
      xcut (.q1n x.σ x.x x.φ (BitVec.setWidth 32 s.regs.rsi.toBitVec) s.regs.rdx.toBitVec)
      · refine ⟨?_, (congrFun (ConLecheX86.F2.Prove.F7.DefeqLazy.lazy_eq ..) x.σ).trans (RM.match_none hqn), hbx, hbw, hla, hlb, hroom,
          fun hh => h5b (by obtain ⟨f2, b2, hv2⟩ := hh.2; obtain rfl := Option.some.inj (hvb.symm.trans hv2); rfl)⟩
        unfold InPre
        exact ⟨hsp', by first | rfl | exact hdf, hkept, hsv, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2,
          hdx, h14, h15, hal', hlo8', harea', hsr, hsw, hlim, hφn, hφt, Nat.le_refl _,
          hrep, hacc, KGeom.refl _, Store.Ext.refl _, ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _⟩
      · rw [h15, ← kc_split, h14] at hm
        exact entry_to_inB V hsaved (by xsep hm))
    all_goals (
      have hno0 : ¬ (IsApp x.σ x.a.a ∧ IsApp x.σ x.a.b) := by
        first
          | exact fun _ => hab (eq_of_cell hdi hbw ha32 (by assumption))
          | (have hta0 : (BitVec.setWidth 8 (x.x.img.us.getD x.a.a 0#32) == 5#8) = false := by
               first | (rw [← hbx]; assumption) | (rw [← hdi]; assumption)
             rintro ⟨⟨f2, b2, hv2⟩, -⟩
             obtain rfl := Option.some.inj (hva.symm.trans hv2)
             exact tag_of_ne htna hta0 (by decide) rfl)
      xcallK hq with x (frame := F1)
      case hmem =>
        simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [h15, ← kc_split]
        (try rw [← h14])
        (try rw [hr40])
        xent
      case h14 => exact h14
      case h15 => exact h15
      case hregs => exact ⟨⟨hdi, hsi, hdx, hla, hlb⟩, hab⟩
      case hrep => exact hrep
      case hn => exact hφn
      case htop => exact hφt
      case hlo => exact hlim
      case hneed => exact hneed'
      case hacc => exact hacc
      case hxacc => trivial
      case harea => exact harea'
      case hal => exact hal'
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2
          hkept (by xanyL hm')))
      case hret =>
      intro s1 q1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
      have hG1 : KGeom V x.x x1 := hgeo1
      have hX1 : x.σ.store.Ext σ1.store := hext1
      have hX1_pk := hext1_pk
      have hΦ1 : φ1 ≤ x.φ := hφ1
      xrun hk
      any_goals (
        rename_i hq1
        obtain ⟨v1, rfl, hrax1⟩ := rax_ob hres1 hq1
        xend
        exact dl_retB V K PI LDS LR v1 σ1 x1 φ1 (b := s.regs.rsp.toBitVec - 40#64) hsp' (Nat.le_trans (Nat.le_add_right _ 8) hlo8')
          (show s.regs.rsp.toBitVec + 8#64 = s.regs.rsp.toBitVec - 40#64 + 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
          (by first | rfl | exact hdf) hsaved hkept
          ((congrFun (ConLecheX86.F2.Prove.F7.DefeqLazy.lazy_eq ..) x.σ).trans (RM.match_some hm1)) hrax1 hrep1 hG1 hX1 hΦ1 hX1_pk
          (entry_to_inB V (bw := BitVec.setWidth 32 s.regs.rsi.toBitVec) (dw := s.regs.rdx.toBitVec) hsaved (by xsep hm)))
      rename_i hq1
      have hq1n := rax_ob2 hres1 hq1
      subst hq1n
      xcut (.q1n σ1 x1 φ1 (BitVec.setWidth 32 s.regs.rsi.toBitVec) s.regs.rdx.toBitVec)
      · refine ⟨?_, (congrFun (ConLecheX86.F2.Prove.F7.DefeqLazy.lazy_eq ..) x.σ).trans (RM.match_none hm1), hbx, hbw, hla.ext hext1,
          hlb.ext hext1, hroom, noApps_ext hext1 hla hlb hno0⟩
        unfold InPre
        exact ⟨hsp', by first | rfl | exact hdf, hkept, hsv, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2,
          hdx, h14, h15, hal', hlo8', harea', hsr, hsw, hlim, Nat.le_trans hΦ1 hφn, Nat.le_trans hΦ1 hφt, hΦ1,
          hrep1, hacc, hG1, hX1, hX1_pk⟩
      · first
          | exact entry_to_inB V hsaved (by xsep hm)
          | (rw [h15, ← kc_split] at hm; exact entry_to_inB V hsaved (by xsep hm))
          | (rw [← hr40] at hm; exact entry_to_inB V hsaved (by xsep hm)))

end ConLecheX86.F2.Prove.F7.V13.DefeqLazy
