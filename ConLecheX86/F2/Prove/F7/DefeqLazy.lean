import ConLecheX86Text.Version9
import ConLecheX86.Hand.Prove.F7.DefeqLazyCuts
import ConLecheX86.Hand.Prove.F7.DefeqLazyMid
import ConLecheX86.Hand.Prove.F7.KTailNext
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.DefeqC
import ConLecheX86.F2.Prove.F7.DefeqTie
import ConLecheX86.F2.Prove.F7.G7eCode
import ConLecheX86.Prove.F5.SpineC
import ConLecheX86.M3c.Defeq
import ConLecheX86Text.F2
import ConLecheX86.M3b.Runs
import ConLecheX86.M3a.RedLink
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F7.LeafGuardC
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.DefeqArms
import ConLecheX86.F2.Model2.U5
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.Hand.Prove.F5.HeadWalk

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.DefeqC
open ConLeche

namespace ConLecheX86.F2.Prove.F7.DefeqLazy
open_if_ns ConLecheX86.Prove

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH) (PI : KnotH → EnvV → Nat → H → H → RM Bool)
  (LDS : Bool → KnotH → EnvV → Nat → H → H → RM DeltaStepH)

/-- The writes of a stack area below a point and of the bytes above it, as one stack area. -/
theorem wrOK_join {lo r : BitVec 64} {m : Nat} (hlo : lo.toNat ≤ r.toNat) (h1 : WrOK lo (r.toNat - lo.toNat))
    (h2 : WrOK r m) : WrOK lo (r.toNat + m - lo.toNat) := by
  intro j hj
  by_cases hc : j < r.toNat - lo.toNat
  · exact h1 j hc
  · have h := h2 (j - (r.toNat - lo.toNat)) (by omega)
    have e : r.toNat + (j - (r.toNat - lo.toNat)) = lo.toNat + j := by omega
    rwa [e] at h

theorem area_up {lo b : BitVec 64} (h8 : lo.toNat + 8 ≤ b.toNat) (hb : b.toNat + 48 ≤ 2 ^ 64)
    (harea : StackArea lo (b - 8#64)) (hsw : WrOK b 48) : StackArea lo (b + 40#64) := by
  have e : (b + 40#64).toNat = b.toNat + 40 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e8 : (b - 8#64).toNat = b.toNat - 8 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  obtain ⟨-, -, hw⟩ := harea
  rw [e8, show b.toNat - 8 + 8 - lo.toNat = b.toNat - lo.toNat by omega] at hw
  refine ⟨by rw [e]; omega, by rw [e]; omega, ?_⟩
  rw [e, show b.toNat + 40 + 8 - lo.toNat = b.toNat + 48 - lo.toNat by omega]
  exact wrOK_join (by omega) hw hsw

set_option maxHeartbeats 4000000 in
/-- **The region at `defeq_lazy`**: the stack guard (a give-up below the limit); the frame (four pushed registers
and the pad of `subq $8`), `a`, `b`, `d` into `rbx`, `rbp`, `r12`; the two header reads: two different application
nodes go to `defeq_lazy__q1n` with `quick_defeq`'s answer `none` from its model (`qd_apps`); any other pair calls
`quick_defeq`: an answer returns, `none` goes to `defeq_lazy__q1n`. -/
theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.DefeqLazy.code k) (n : Nat) (hK : KnotMeets V K n)
    (hq : (rmC V { regs := HHD.regs, res := resOB }
      (fun x fe e => quickDefEqHF2 (K fe n e) x.d x.a x.b) n).Meets 0 (Kraken.Labels.label! "quick_defeq"))
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V K PI LDS n x R ra t).Region ((armC V K (fun e k fe => M3c.defeqLazyGHF2 e k fe (PI k fe) (LDS e k fe)) n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hdx, hla, hlb⟩, hrep, hφn, hφt, hlim, -⟩,
    ⟨hacc, -, harea⟩⟩ := hpre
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
      have hl' : x.lo.toNat + 1048576 ≤ x.lim.toNat := hlim; omega
    have h48 : x.lo.toNat + 48 ≤ s.regs.rsp.toBitVec.toNat := by
      have hl' : x.lo.toNat + 1048576 ≤ x.lim.toNat := hlim; omega
    rw [memRegion_split_below (n := 40) h40]
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by omega)
    have hr40 : (s.regs.rsp.toBitVec - 40#64).toNat = s.regs.rsp.toBitVec.toNat - 40 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 40#64 - 8#64) := by
      have := harea.below (n := 48) h48
      rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 40#64 - 8#64 by bv_omega] at this
    have hal' : (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0 := by omega
    have hneed' : x.lo.toNat + 0 + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat := by omega
    have hsp' : (s.regs.rsp.toBitVec - 40#64).toNat + 40 = t.regs.rsp.toBitVec.toNat := by
      rw [hr40, ← hsp]; omega
    have hlo8' : x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat := by omega
    have hroom : x.lim.toNat ≤ (s.regs.rsp.toBitVec - 40#64).toNat + 40 := by omega
    have hbx := zx32 hdi ha32
    have hbp := zx32 hsi hb32
    obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp hla
    obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp hlb
    have htna := viewE_tag8 hrep.1 hva
    have htnb := viewE_tag8 hrep.1 hvb
    have hwa := viewE_span hrep.1 hva
    have hwb := viewE_span hrep.1 hvb
    have hB : WrOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15]; exact hacc.1.2.1
    simp only [handle_eq] at hwa hwb
    rw [kc_split]
    rw [← h15]
    xrun hk
    any_goals (
      rename_i hta htb hab
      first | rw [hbx] at hta | rw [hdi] at hta | skip
      first | rw [hbp] at htb | rw [hsi] at htb | skip
      have hne : x.a.a ≠ x.a.b := by
        first | exact ne_of_w32 hbx hbp ha32 hb32 hab | exact ne_of_w32 hdi hsi ha32 hb32 hab
      have hqn := qd_apps (k := K x.fe n x.e) (d := x.a.d) hne hva hvb (tag_of_eq htna hta (by decide))
        (tag_of_eq htnb htb (by decide))
      xcut (.q1n x.σ x.x x.φ)
      · refine ⟨?_, (congrFun (lazy_eq ..) x.σ).trans (RM.match_none hqn), hbx, hbp, hla, hlb, hroom⟩
        unfold InPre
        exact ⟨hsp', by first | rfl | exact hdf, hkept, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2,
          hdx, h14, h15, hal', hlo8', harea', hsr, hsw, hlim, hφn, hφt, Nat.le_refl _,
          hrep, hacc, KGeom.refl _, Store.Ext.refl _, ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _⟩
      · rw [h15, ← kc_split, h14, ← hr40] at hm
        exact entry_to_in V hsaved (by xsep hm))
    all_goals (
      xcallK hq with x (frame := F1)
      case hmem =>
        simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [h15, ← kc_split]
        (try rw [← h14])
        (try rw [hr40])
        xent
      case h14 => exact h14
      case h15 => exact h15
      case hregs => exact ⟨hdi, hsi, hdx, hla, hlb⟩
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
        exact dl_ret V K PI LDS v1 σ1 x1 φ1 hsp h40 (by first | rfl | bv_omega) (by first | rfl | exact hdf) hsaved
          hkept ((congrFun (lazy_eq ..) x.σ).trans (RM.match_some hm1)) hrax1 hrep1 hG1 hX1 hΦ1 hX1_pk hm)
      rename_i hq1
      have hq1n := rax_ob2 hres1 hq1
      subst hq1n
      xcut (.q1n σ1 x1 φ1)
      · refine ⟨?_, (congrFun (lazy_eq ..) x.σ).trans (RM.match_none hm1), hbx, hbp, hla.ext hext1,
          hlb.ext hext1, hroom⟩
        unfold InPre
        exact ⟨hsp', by first | rfl | exact hdf, hkept, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2,
          hdx, h14, h15, hal', hlo8', harea', hsr, hsw, hlim, Nat.le_trans hΦ1 hφn, Nat.le_trans hΦ1 hφt, hΦ1,
          hrep1, hacc, hG1, hX1, hX1_pk⟩
      · first
          | exact entry_to_in V hsaved hm
          | (rw [h15, ← kc_split] at hm; exact entry_to_in V hsaved hm)
          | (rw [← hr40] at hm; exact entry_to_in V hsaved (by xsep hm))
          | (simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell]; rw [hr40]; xsep hm))
/-- The frame of an inner cut at `b` given back for a tail jump: the four saved-register cells and the pad become
stack area again, the return cell stays (it is the callee's). -/
theorem tail_mem {x : KArgs V HHD} {R : SepProp} {ra : Int64} {t : MachineData} {xi : KImg V} {φ : Nat}
    {b : BitVec 64} {mm : DataMem} (hlo : x.lo.toNat ≤ b.toNat) (hb : b.toNat + 40 < 2 ^ 64)
    (hm : mm ⊨ FrameB ra t b ∗ ((KCells V x.S x.B xi ∗ KnotWords x.S x.lim φ x.e ∗
      memRegion x.lo (b.toNat - x.lo.toNat)) ∗ R)) :
    mm ⊨ ((b + 40#64) ↦₆₄ ra.toBitVec) ∗ ((KCells V x.S x.B xi ∗ KnotWords x.S x.lim φ x.e ∗
      memRegion x.lo ((b + 40#64).toNat - x.lo.toNat)) ∗ R) := by
  rw [frame5B hlo hb]
  have hfc := sepConj_mono_right (P := (b + 40#64) ↦₆₄ ra.toBitVec)
    (sepConj_mono (pointsTo64_memRegion (b + 32#64) t.regs.rbx.toBitVec)
      (sepConj_mono (pointsTo64_memRegion (b + 24#64) t.regs.rbp.toBitVec)
        (sepConj_mono (pointsTo64_memRegion (b + 16#64) t.regs.r12.toBitVec)
          (sepConj_mono_left (Q := memRegion b 8) (pointsTo64_memRegion (b + 8#64) t.regs.r13.toBitVec)))))
  have hm' := Satisfies.mono (sepConj_mono_left hfc) hm
  simp only [KnotWords, LimitCell, FuelCell, TowerCell] at hm' ⊢
  xsep hm'

theorem up40 {b r : BitVec 64} (hsp : b.toNat + 40 = r.toNat) (hal : b.toNat % 16 = 0) :
    r = b + 40#64 ∧ (b + 40#64).toNat = b.toNat + 40 ∧ (b + 40#64).toNat % 16 = 8 ∧ b.toNat + 48 ≤ 2 ^ 64 := by
  have hlt := r.isLt
  have e : (b + 40#64).toNat = b.toNat + 40 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  exact ⟨BitVec.eq_of_toNat_eq (by rw [e]; omega), e, by rw [e]; omega, by omega⟩

set_option maxHeartbeats 4000000 in
/-- **The region at `defeq_lazy__restart`**: the arguments `(a, b, d)` set, the frame given back, the tail jump to
`defeq` (the knot's `defeq` at rank `n`), whose outcome is `defeq_lazy`'s. -/
theorem r_restart {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.DefeqLazy.code k) (n : Nat) (hK : KnotMeets V K n)
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (σ : RState) (xi : KImg V) (φ : Nat) (a b : Handle) :
    (cuts V K PI LDS n x R ra t).Region ((armC V K (fun e k fe => M3c.defeqLazyGHF2 e k fe (PI k fe) (LDS e k fe)) n).Outcome 0 x R ra t) (.restart σ xi φ a b) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim, hφn, hφt, hφx, hrep,
    hacc, hG, hX, hX_pk⟩, hM, h13, hax, hla, hlb⟩ := hpre
  have ha32 : a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  obtain ⟨ht, he40, hal40, h48⟩ := up40 hsp hal
  have hdq : (rmC V { regs := HHD.regs, res := resB } (fun x fe e => (K fe n e).defeq x.d x.a x.b) n).Meets 0
      (Kraken.Labels.label! "defeq") := hK.defeq
  simp only [InMemB, FrameB]
  xrun hk
  refine ConLecheX86.Hand.Prove.F7.KTailNext.tail_exit_next V hdq x xi σ φ (⟨a, b, x.a.d⟩ : HHD)
    (fun st h => Or.inl h) ?tmem ?trsp ⟨rfl, rfl, rfl, rfl, h14t, h15t⟩ (by first | rfl | exact hdf) ?tal ?targs
    ?tacc hM hG hX hφx hX_pk rfl rfl rfl
  case tmem =>
    intro mm hmm
    exact tail_mem V (by omega) (by omega) hmm
  case trsp =>
    first | exact UInt64.toBitVec_inj.mp ht.symm | exact Int64.toBitVec_inj.mp ht.symm
  case tal => exact hal40
  case targs =>
    refine ⟨h14, h15, ⟨zx32 h13 ha32, zx32 hax hb32, h12, hla, hlb⟩, hrep, hφn, hφt, hlim, ?_⟩
    show x.lo.toNat + 0 ≤ (s.regs.rsp.toBitVec + 40#64).toNat
    omega
  case tacc =>
    exact ⟨hacc.of_geom hG, trivial, area_up hlo8 h48 harea hsw⟩

set_option maxHeartbeats 4000000 in
/-- **The region at `defeq_lazy__stuck`**: the arguments `(a, b, d)` set, the frame given back, the tail jump to
`defeq_stuck`, whose outcome is `defeq_lazy`'s. -/
theorem r_stuck {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.DefeqLazy.code k) (n : Nat)
    (hst : (armC V K M3c.defeqStuckHF2 n).Meets 0 (Kraken.Labels.label! "defeq_stuck"))
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (σ : RState) (xi : KImg V) (φ : Nat) (a b : Handle) :
    (cuts V K PI LDS n x R ra t).Region ((armC V K (fun e k fe => M3c.defeqLazyGHF2 e k fe (PI k fe) (LDS e k fe)) n).Outcome 0 x R ra t) (.stuck σ xi φ a b) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim, hφn, hφt, hφx, hrep,
    hacc, hG, hX, hX_pk⟩, hM, hbx, hbp, hla, hlb⟩ := hpre
  have ha32 : a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  obtain ⟨ht, he40, hal40, h48⟩ := up40 hsp hal
  simp only [InMemB, FrameB]
  xrun hk
  refine ConLecheX86.Hand.Prove.F7.KTailNext.tail_exit_next V hst x xi σ φ (⟨a, b, x.a.d⟩ : HHD)
    (fun st h => Or.inl h) ?tmem ?trsp ⟨rfl, rfl, rfl, rfl, h14t, h15t⟩ (by first | rfl | exact hdf) ?tal ?targs
    ?tacc hM hG hX hφx hX_pk rfl rfl rfl
  case tmem =>
    intro mm hmm
    exact tail_mem V (by omega) (by omega) hmm
  case trsp =>
    first | exact UInt64.toBitVec_inj.mp ht.symm | exact Int64.toBitVec_inj.mp ht.symm
  case tal => exact hal40
  case targs =>
    refine ⟨h14, h15, ⟨zx32 hbx ha32, zx32 hbp hb32, h12, hla, hlb⟩, hrep, hφn, hφt, hlim, ?_⟩
    show x.lo.toNat + 0 ≤ (s.regs.rsp.toBitVec + 40#64).toNat
    omega
  case tacc =>
    exact ⟨hacc.of_geom hG, trivial, area_up hlo8 h48 harea hsw⟩
set_option maxHeartbeats 4000000 in
/-- **The region at `defeq_lazy__full`**: the full `whnf_core` of both sides, then `defeq_lazy__stuck` or `defeq_lazy__restart`. -/
theorem r_full {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.DefeqLazy.code k) (n : Nat) (hK : KnotMeets V K n)
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (σ : RState) (xi : KImg V) (φ : Nat) (a b : Handle) :
    (cuts V K PI LDS n x R ra t).Region ((armC V K (fun e k fe => M3c.defeqLazyGHF2 e k fe (PI k fe) (LDS e k fe)) n).Outcome 0 x R ra t) (.full σ xi φ a b) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim, hφn, hφt, hφx, hrep,
    hacc, hG, hX, hX_pk⟩, hM, hbx, hbp, hla, hlb⟩ := hpre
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
  case hregs => exact ⟨zx32 hbp hb32, rfl, h12, hlb.ext hext1⟩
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
    xcut (.restart σ2 x2 φ2 a₂ b₂)
    · refine ⟨?_, hM.trans hR, zx32 hr1 ha₂32, hr2, hla2, hres2.2⟩
      unfold InPre
      exact ⟨hsp, by first | rfl | exact hdf, hkept, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
        Nat.le_trans hΦ2 hφn, Nat.le_trans hΦ2 hφt, Nat.le_trans hΦ2 hφx, hrep2, hacc, hG2, hX2, hX2_pk⟩
    · simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell]
      xsep hm
  ·
    rename_i hc1 hc2
    have hea : a₂ = a := (w32_eq_iff hr1 hbx ha₂32 ha32).1 hc1
    have heb : b₂ = b := (w32_eq_iff hr2 hbp hb₂32 hb32).1 hc2
    rw [hea] at hm1
    rw [heb] at hm2
    have hS : tailF x.e (K x.fe n x.e) x.fe x.a.d a b σ = M3c.defeqStuckHF2 x.e (K x.fe n x.e) x.fe x.a.d a b σ2 :=
      tailF_stuck hm1 hm2
    xcut (.stuck σ2 x2 φ2 a b)
    · refine ⟨?_, hM.trans hS, hbx, hbp, hla.ext (hext1.trans hext2), hlb.ext (hext1.trans hext2)⟩
      unfold InPre
      exact ⟨hsp, by first | rfl | exact hdf, hkept, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
        Nat.le_trans hΦ2 hφn, Nat.le_trans hΦ2 hφt, Nat.le_trans hΦ2 hφx, hrep2, hacc, hG2, hX2, hX2_pk⟩
    · simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell]
      xsep hm
  ·
    rename_i _ hc
    have hne : b₂ ≠ b := ne_of_w32 hr2 hbp hb₂32 hb32 hc
    have hR : tailF x.e (K x.fe n x.e) x.fe x.a.d a b σ = (K x.fe n x.e).defeq x.a.d a₂ b₂ σ2 :=
      tailF_restart hm1 hm2 (Or.inr hne)
    xcut (.restart σ2 x2 φ2 a₂ b₂)
    · refine ⟨?_, hM.trans hR, zx32 hr1 ha₂32, hr2, hla2, hres2.2⟩
      unfold InPre
      exact ⟨hsp, by first | rfl | exact hdf, hkept, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
        Nat.le_trans hΦ2 hφn, Nat.le_trans hΦ2 hφt, Nat.le_trans hΦ2 hφx, hrep2, hacc, hG2, hX2, hX2_pk⟩
    · simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell]
      xsep hm

/-! ## The routine -/

/-- **Every region of `defeq_lazy`'s cut table**, given the contracts of the calls: `PI` is `prop_irrel`'s model
`PropIrrel.propIrrelP pw` (its steps are in `defeq_lazy`'s own frame), `prop_pw` meets `propPwF V pw nd`. -/
theorem lazy_regions {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.DefeqLazy.code k) (n : Nat)
    (hK : KnotMeets V K n)
    (W : KView) (hV : V = ConLecheX86.F2.Prove.F7.KView.withEnv W) (L : ConLecheX86.Model.Lim2)
    (hKC : ConLecheX86.F2.Prove.F7.DefeqLazy.WcSlot K L)
    (hq : (rmC V { regs := HHD.regs, res := resOB }
      (fun x fe e => quickDefEqHF2 (K fe n e) x.d x.a x.b) n).Meets 0 (Kraken.Labels.label! "quick_defeq"))
    (pw : EnvV → Handle → RM (Option PropWhen))
    (hPI : ∀ e k fe, PI k fe = ConLecheX86.F2.Prove.F7.PropIrrel.propIrrelP pw e k fe)
    {nd : Nat} (hpw : (ConLecheX86.F2.Prove.F7.PropIrrel.propPwF V pw nd).Meets 0 (Kraken.Labels.label! "prop_pw"))
    (hnd : nd + 48 ≤ cStackSlack)
    (hpiA : (armC V K ConLecheX86.F2.Prove.F7.ProofIrrel.proofIrrelA n).Meets 0
      (Kraken.Labels.label! "proof_irrel"))
    (hld : (rmC V { regs := fun σ x t => HHD.regs σ x t ∧ ConLecheX86.F2.Prove.F7.Arm.HeadZ σ x.a t.regs.rcx.toBitVec ∧
        ConLecheX86.F2.Prove.F7.Arm.HeadZ σ x.b t.regs.r8.toBitVec, res := ConLecheX86.F2.Prove.F7.Arm.resLazyH }
      (fun x fe e => M3c.lazyDeltaReductionGHF2 e (K fe n e) fe (LDS e (K fe n e) fe) x.d defeqLoopFuel x.a x.b)
      n).Meets 0 (Kraken.Labels.label! "lazy_delta"))
    (hpp : (armC V K (fun e k fe => M3c.defeqProjPairGHF2 k fe (LDS e k fe)) n).Meets 0
      (Kraken.Labels.label! "defeq_proj_pair"))
    (hst : (armC V K M3c.defeqStuckHF2 n).Meets 0 (Kraken.Labels.label! "defeq_stuck"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) :
    ∀ i, (cuts V K PI LDS n x R ra t).Region
      ((armC V K (fun e k fe => M3c.defeqLazyGHF2 e k fe (PI k fe) (LDS e k fe)) n).Outcome 0 x R ra t) i
  | .entry => r_entry V K PI LDS hk n hK hq x R ra t
  | .q1n σ xi φ => r_q1n V K PI LDS hk n pw hPI hpw hnd hpiA x R ra t σ xi φ
  | .pi0 σ xi φ => r_pi0 V K PI LDS hk n W hV L hKC x R ra t σ xi φ
  | .pz1c σ xi φ => r_pz1c V K PI LDS hk n hK x R ra t σ xi φ
  | .pz2 σ xi φ a => r_pz2 V K PI LDS hk n W hV L hKC x R ra t σ xi φ a
  | .pz2c σ xi φ a => r_pz2c V K PI LDS hk n hK x R ra t σ xi φ a
  | .q2 σ xi φ a b => r_q2 V K PI LDS hk n hq x R ra t σ xi φ a b
  | .q2n σ xi φ a b => r_q2n V K PI LDS hk n x R ra t σ xi φ a b
  | .q2c σ xi φ a b => r_q2c V K PI LDS hk n hld hpp x R ra t σ xi φ a b
  | .np σ xi φ a b => r_np V K PI LDS hk n hsl x R ra t σ xi φ a b
  | .full σ xi φ a b => r_full V K PI LDS hk n hK x R ra t σ xi φ a b
  | .restart σ xi φ a b => r_restart V K PI LDS hk n hK x R ra t σ xi φ a b
  | .stuck σ xi φ a b => r_stuck V K PI LDS hk n hst x R ra t σ xi φ a b

/-- **`defeq_lazy`'s blocks meet the knot form at rank `n`**, given the contracts of the calls (as `lazy_regions`). -/
theorem defeqLazy_meets_code {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.DefeqLazy.code k) (n : Nat)
    (hK : KnotMeets V K n)
    (W : KView) (hV : V = ConLecheX86.F2.Prove.F7.KView.withEnv W) (L : ConLecheX86.Model.Lim2)
    (hKC : ConLecheX86.F2.Prove.F7.DefeqLazy.WcSlot K L)
    (hq : (rmC V { regs := HHD.regs, res := resOB }
      (fun x fe e => quickDefEqHF2 (K fe n e) x.d x.a x.b) n).Meets 0 (Kraken.Labels.label! "quick_defeq"))
    (pw : EnvV → Handle → RM (Option PropWhen))
    (hPI : ∀ e k fe, PI k fe = ConLecheX86.F2.Prove.F7.PropIrrel.propIrrelP pw e k fe)
    {nd : Nat} (hpw : (ConLecheX86.F2.Prove.F7.PropIrrel.propPwF V pw nd).Meets 0 (Kraken.Labels.label! "prop_pw"))
    (hnd : nd + 48 ≤ cStackSlack)
    (hpiA : (armC V K ConLecheX86.F2.Prove.F7.ProofIrrel.proofIrrelA n).Meets 0
      (Kraken.Labels.label! "proof_irrel"))
    (hld : (rmC V { regs := fun σ x t => HHD.regs σ x t ∧ ConLecheX86.F2.Prove.F7.Arm.HeadZ σ x.a t.regs.rcx.toBitVec ∧
        ConLecheX86.F2.Prove.F7.Arm.HeadZ σ x.b t.regs.r8.toBitVec, res := ConLecheX86.F2.Prove.F7.Arm.resLazyH }
      (fun x fe e => M3c.lazyDeltaReductionGHF2 e (K fe n e) fe (LDS e (K fe n e) fe) x.d defeqLoopFuel x.a x.b)
      n).Meets 0 (Kraken.Labels.label! "lazy_delta"))
    (hpp : (armC V K (fun e k fe => M3c.defeqProjPairGHF2 k fe (LDS e k fe)) n).Meets 0
      (Kraken.Labels.label! "defeq_proj_pair"))
    (hst : (armC V K M3c.defeqStuckHF2 n).Meets 0 (Kraken.Labels.label! "defeq_stuck"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len")) :
    (armC V K (fun e k fe => M3c.defeqLazyGHF2 e k fe (PI k fe) (LDS e k fe)) n).Meets 0 (Kraken.Labels.label! "defeq_lazy") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  simp only [armC, rmC, KnotWords, LimitCell, FuelCell, TowerCell, sigHHDB, BitVec.ofNat_eq_ofNat, BitVec.sub_zero,
    memRegion_zero, emp_sepConj] at hmem
  exact (cuts V K PI LDS n x R ra t).runs_label
    (lazy_regions V K PI LDS hk n hK W hV L hKC hq pw hPI hpw hnd hpiA hld hpp hst hsl x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

theorem propIrrelSH_at (e : Bool) (k : KnotH) (fe : EnvV) :
    (fun k fe => M3c.propIrrelSHF2 k fe : KnotH → EnvV → Nat → H → H → RM Bool) k fe =
      ConLecheX86.F2.Prove.F7.PropIrrel.propIrrelP (fun fe a => M3c.proofPWLHF2 fe a) e k fe :=
  congrFun (congrFun (congrFun ConLecheX86.F2.Prove.F7.PropIrrel.propIrrelSH_eq_P e) k) fe

theorem defeq_lazy_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version9.fn.defeq k) (n : Nat)
    (hK : KnotMeets V K n)
    (W : KView) (hV : V = ConLecheX86.F2.Prove.F7.KView.withEnv W) (L : ConLecheX86.Model.Lim2)
    (hKC : ConLecheX86.F2.Prove.F7.DefeqLazy.WcSlot K L)
    (hq : (rmC V { regs := HHD.regs, res := resOB }
      (fun x fe e => quickDefEqHF2 (K fe n e) x.d x.a x.b) n).Meets 0 (Kraken.Labels.label! "quick_defeq"))
    {nd : Nat} (hpw : (ConLecheX86.F2.Prove.F7.PropIrrel.propPwF V (fun fe a => M3c.proofPWLHF2 fe a) nd).Meets 0
      (Kraken.Labels.label! "prop_pw"))
    (hnd : nd + 48 ≤ cStackSlack)
    (hpiA : (armC V K ConLecheX86.F2.Prove.F7.ProofIrrel.proofIrrelA n).Meets 0
      (Kraken.Labels.label! "proof_irrel"))
    (hld : (rmC V { regs := fun σ x t => HHD.regs σ x t ∧ ConLecheX86.F2.Prove.F7.Arm.HeadZ σ x.a t.regs.rcx.toBitVec ∧
        ConLecheX86.F2.Prove.F7.Arm.HeadZ σ x.b t.regs.r8.toBitVec, res := ConLecheX86.F2.Prove.F7.Arm.resLazyH }
      (fun x fe e => M3c.lazyDeltaReductionGHF2 e (K fe n e) fe (LDS e (K fe n e) fe) x.d defeqLoopFuel x.a x.b)
      n).Meets 0 (Kraken.Labels.label! "lazy_delta"))
    (hpp : (armC V K (fun e k fe => M3c.defeqProjPairGHF2 k fe (LDS e k fe)) n).Meets 0
      (Kraken.Labels.label! "defeq_proj_pair"))
    (hst : (armC V K M3c.defeqStuckHF2 n).Meets 0 (Kraken.Labels.label! "defeq_stuck"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len")) :
    (armC V K (fun e k fe => M3c.defeqLazyGHF2 e k fe (M3c.propIrrelSHF2 k fe) (LDS e k fe)) n).Meets 0
      (Kraken.Labels.label! "defeq_lazy") := by
  obtain ⟨k', hk'⟩ := ConLecheX86.F2.Prove.F7.DefeqTie.at_defeqLazy hk
  exact defeqLazy_meets_code V K (fun k fe => M3c.propIrrelSHF2 k fe) LDS hk' n hK W hV L hKC hq
    (fun fe a => M3c.proofPWLHF2 fe a) propIrrelSH_at hpw hnd hpiA hld hpp hst hsl

end ConLecheX86.F2.Prove.F7.DefeqLazy
