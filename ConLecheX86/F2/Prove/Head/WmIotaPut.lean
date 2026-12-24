import ConLecheX86.F2.Prove.Head.WmIotaFacts
import ConLecheX86.F2.Prove.Head.WmIotaKept
import ConLecheX86.F2.Prove.Head.WmIotaKeep
import ConLecheX86.F2.Prove.F7.DsAppApp

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F7.IotaB (IsName)

namespace ConLecheX86.F2.Prove.F7.WmIota

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

section Regions

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 4000000 in
/-- `wm_iota__nk`: the return with the rule's body. -/
theorem r_nk {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : A W) (R : SepProp) (ra : Int64) (t : MachineData) (b major : Handle) (nf : Nat) (σo : RState)
    (xo : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φo : Nat) :
    (cuts W K n x R ra t).Region ((wmIotaC W K n).Outcome 0 x R ra t) (.nk b major nf σo xo φo) := by
  xenter hk
  obtain ⟨h0, hf, hs, hrun, hax, hbl, h13, hml, hnf, hL⟩ := hpre
  have hb := t_of_s hf.hsp
  obtain ⟨hsr, hsw⟩ : StackAt 72 t.regs.rsp.toBitVec := h0.harea.guard (by have := h0.hlo1; unfold cStackSlack at this; omega)
  rw [hb] at hsr hsw
  have hM32 : major < 2 ^ 32 := hml.lt32 hs.rep.1.wf
  simp only [FMem, FrameS]
  xrun hk
  xend
  refine ret_out W K (.fire b major nf) σo xo φo h0 hb ?_ hf.hdf ⟨rfl, rfl, rfl, rfl, hf.h14, hf.h15⟩ hf.hkept hrun ⟨hax, hbl, sw32 h13 hM32, hml, ?_, hL⟩ hs hm ?_
  · rfl
  · show (BitVec.ofNat 64 nf).toNat = nf
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hnf
  · refine SepProp.entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
        (pointsTo64_memRegion (s.regs.rsp.toBitVec + 8#64) (BitVec.ofNat 64 nf)))))))))))
    xent

/-- The frame's words 2 and 3, written, given back. -/
theorem ok_mem {x : A W} {R : SepProp} {ra : Int64} {t : MachineData} {X : SepProp} {xo : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)} {φo : Nat} {b w : BitVec 64} {v : BitVec 32} :
    (((b + 16#64) ↦₃₂ v) ∗ memRegion (b + 20#64) 4 ∗ ((b + 24#64) ↦₆₄ w) ∗ ((b + 72#64) ↦₆₄ ra.toBitVec) ∗ ((b + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((b + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
      ((b + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((b + 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (b + 32#64) 8 ∗ X ∗ (b ↦₆₄ t.regs.r8.toBitVec) ∗
      KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B xo ∗ KnotWords x.S x.lim φo x.e ∗ memRegion x.lo (b.toNat - x.lo.toNat) ∗ R) ⊢
      FMem W x R ra t X (memRegion (b + 24#64) 8) xo φo b := by
  refine SepProp.entails_trans (sepConj_mono (ConLecheX86.F2.Prove.F7.DefeqStuck.DsAppApp.pts32_region _ _) (sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion _ _)))) ?_
  simp only [FMem, FrameS]
  rw [show memRegion (b + 16#64) 8 = (memRegion (b + 16#64) 4 ∗ memRegion (b + 20#64) 4) from
    (memRegion_split _ 4 4 (by decide)).trans (by rw [BitVec.add_assoc]; rfl)]
  xent

set_option maxHeartbeats 16000000 in
/-- `wm_iota__ok`: the rule's body, and the place written. -/
theorem r_ok (hs : W.Stk) {k : Nat} (hk : XInfixAt code k) (n nd : Nat) (hnd : nd ≤ 65536)
    (hrba : (ruleBodyAtK W nd).Meets 0 (Kraken.Labels.label! "rule_body_at"))
    (x : A W) (R : SepProp) (ra : Int64) (t : MachineData) (g : G W) (rl : RecRuleH) :
    (cuts W K n x R ra t).Region ((wmIotaC W K n).Outcome 0 x R ra t) (.ok g rl) := by
  xenter hk
  obtain ⟨h0, hf, ⟨s₀, hg⟩, h13, hdi, hfind, ⟨L, hL, hsz⟩, h64, hn⟩ := hpre
  have hb := t_of_s hf.hsp
  obtain ⟨hsr, hsw⟩ : StackAt 72 t.regs.rsp.toBitVec := h0.harea.guard (by have := h0.hlo1; unfold cStackSlack at this; omega)
  rw [hb] at hsr hsw
  obtain ⟨hal0, harea8, -⟩ := call_area W h0 hf
  have hrep := hg.st.rep
  have hok := hrep.1
  have hacc := h0.hacc.of_geom hg.st.geo
  have hB15 : s.regs.r15.toBitVec = x.B := by rw [hf.h15]; exact h0.h15
  have hS14 : s.regs.r14.toBitVec = x.S := by rw [hf.h14]; exact h0.h14
  have hB : RdOK s.regs.r15.toBitVec (4 * g.x₁.img.us.length) := hB15 ▸ hacc.1.2.1
  obtain ⟨ws, lim, o, hra, hR, hcr, hlim, hwr, hbN, hE⟩ := rec_area W h0.toEA
  have hE1 : ∀ S, EnvCells S g.x₁.env ⊢ (x.a.base ↦₆₄* ws) ∗ anyHeap := by rw [show g.x₁.env = x.x.env from hg.st.geo.2.2.1]; exact hE
  have ho6 := hcr.1
  have hbx : s.regs.rbx.toBitVec = x.a.base + BitVec.ofNat 64 (8 * o) := hf.hbx.trans hR
  obtain ⟨-, -, -, -, -, hml, hrv, hc, -, hrn, hcn⟩ := id h0.hregs
  have hnmv : ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0#64) 0 32 = x.a.c := hcr.2.1.trans hc.symm
  have hrv1 := hg.st.ext.viewE? hrv
  obtain ⟨hcN1, hc32, -⟩ := M2c.CtorView.viewE_const hok hrv1
  obtain ⟨lu, hlu⟩ := const_ls hok.wf hrv1
  have hu32 : x.a.us < 2 ^ 32 := (handle_bounds hok.wf (ConLecheX86.Link.node?_of_viewLs hlu)).2
  obtain ⟨-, husu⟩ := const_units hok hrv1 hc32 hu32
  obtain ⟨-, -, hr2, hrend, hr32⟩ := live_facts2 hok hrv1
  have hcu : 4 ≤ (Node.e (NodeE.const x.a.c x.a.us)).units := by simp [Node.units, Node.small, Node.words]
  have hr3 : s.regs.r12.toBitVec.toNat + 3 < g.x₁.img.us.length := by rw [hf.h12]; omega
  obtain ⟨h', -, hv'⟩ := hg.head
  obtain ⟨⟨vn, hvn⟩, hcj32, -⟩ := M2c.CtorView.viewE_const hok hv'
  have hM32 : g.major < 2 ^ 32 := hg.live.lt32 hok.wf
  have hnf32 : rl.nfields < 2 ^ 32 := by
    obtain ⟨i, hi, hri⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some hfind)
    have := ConLecheX86.Prove.F7.IotaRec.ruleAt_nfields_lt (IotaRec.recAt_rule hcr i hi)
    rw [hri] at this; exact this
  simp only [FMem, FrameS]
  rw [show memRegion (s.regs.rsp.toBitVec + 16#64) 8 = (memRegion (s.regs.rsp.toBitVec + 16#64) 4 ∗ memRegion (s.regs.rsp.toBitVec + 16#64 + BitVec.ofNat 64 4) 4) from
    memRegion_split _ 4 4 (by decide)]
  simp only [KCells, StoreCells2]
  rw [← hB15, ← hS14]
  xrun hk
  refine wpS_crec W 1 0 8 .W32 (S := s.regs.r14.toBitVec) (B := s.regs.r15.toBitVec) (xc := g.x₁) (by simp only [KCells, StoreCells2]; xent) hE1 hwr (by omega) hbx rfl (by decide)
    (by omega) fun hr1 hk1 => ?_
  simp only [Nat.mul_zero] at hr1
  xrun hk
  xcallK2 (ConLecheX86.F2.Prove.F7.rmC.meets_of_le (ConLecheX86.F2.Prove.F7.KView.withEnv W) hrba (Nat.le_refl _)) with
    (re x g.x₁ g.σ₁ g.φ₁ (⟨x.a.c, g.cj, x.a.us⟩ : RBK)) (frame := F1)
  case hmem =>
    simp only [KAt, re, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, KCells, StoreCells2]
    rw [← hB15, ← hS14]
    xent
  case h14 => exact hS14
  case h15 => exact hB15
  case hregs =>
    refine ⟨?_, sw32 hdi hcj32, ?_, hcN1, ⟨vn, hvn⟩, by show (g.σ₁.store.viewLs? x.a.us).isSome = true; rw [hlu]; rfl⟩
    · exact (congrArg (fun v => (BitVec.setWidth 64 (BitVec.ofNat 32 v)).toNat) hnmv).trans (zx32 hc32)
    · show (BitVec.setWidth 64 (g.x₁.img.us.getD (s.regs.r12.toBitVec.toNat + 3) 0#32)).toNat = x.a.us
      rw [hf.h12, husu]; exact zx32 hu32
  case hrep => exact hrep
  case hn => exact Nat.le_trans hg.st.fuel h0.hφt
  case htop => exact Nat.le_trans hg.st.fuel h0.hφt
  case hlo => exact h0.hlo
  case hneed =>
    have h1 := h0.hlo1
    have h2 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 72 := by rw [hf.hsp]; exact sub72_toNat (by unfold cStackSlack at h1; omega)
    show x.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat
    unfold cStackSlack at h1; omega
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => exact hf.hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (by
      unfold wmIotaC
      rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
      exact ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' hf.h14 hf.h15 hf.hkept (end_any hm' (by xent))))
  case hret =>
    intro s1 v1 σ2 x2 φ2 hm1 hres1 hrep2 hgeo2 hext2 hφ2 hext2_pk
    obtain ⟨hr1, hl1⟩ := hres1
    replace hr1 : s1.regs.rax.toBitVec.toNat = v1 := hr1
    have hs2 : SP W x σ2 x2 φ2 := ⟨hrep2, hg.st.geo.trans hgeo2, hg.st.ext.trans hext2, Nat.le_trans hφ2 hg.st.fuel,
      ConLecheX86.F2.Prove.F7.KPadsKept.trans hg.st.ext hext2 hg.st.pads hext2_pk⟩
    have hacc2 := hacc.of_geom hgeo2
    have hB2 : RdOK s.regs.r15.toBitVec (4 * x2.img.us.length) := hB15 ▸ hacc2.1.2.1
    have hvn2 := hext2.node? hvn
    obtain ⟨hl5, hlw⟩ := link_unit hrep2.1 hvn2
    have hER := hrep2.2.2.1.1
    have hb32 : (v1 : Nat) < 2 ^ 32 := hl1.lt32 hrep2.1.wf
    have hnls : nodeLs g.σ₁.store x.a.r = x.a.us := by unfold ConLecheX86.Link.Head.nodeLs; rw [hrv1]
    have hrun2 : Run W K n x x.σ = .ok (.fire v1 g.major rl.nfields, keepS x.fe x.a.r g.cj v1 rl.nfields (g.cnP + rl.nfields) σ2) :=
      hg.run.trans (rs_fire hfind hL hsz hn (by rw [hnls]; exact hm1))
    have hL2 := ConLecheX86.F2.Prove.F7.DefeqStuck.DsAppApp.appArgsAccS_ext hext2 _ _ hL
    obtain ⟨p, hp⟩ : ∃ p, rkPlace (rkKey x.a.r g.cj) = p := ⟨_, rfl⟩
    have hkey : (((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)) <<< 32) ||| s.regs.r12.toBitVec).toNat = rkKey x.a.r g.cj :=
      rk_key (sw32 hdi hcj32) hf.h12 hcj32 hr32
    have hoff := rk_off hkey
    obtain ⟨hw1, hw2⟩ := rk_wr hs hrep2 hacc2 (rkKey x.a.r g.cj)
    have hcells := kcells_at hs hrep2 x.S x.B (rkKey x.a.r g.cj)
    rw [hp] at hoff hw1 hw2 hcells
    simp only [KAt, re, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    rw [hcells, ← hoff, rkOff]
    rw [← hoff] at hw1 hw2
    simp only [KView.Stk.kRestR, StoreCells2]
    rw [← hB15, ← hS14]
    rw [← hS14] at hw1 hw2
    have hb4 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat + 4 < x2.img.us.length := by
      rw [sw32 hdi hcj32]; exact Nat.lt_of_succ_lt hl5
    have hno : (x.fe.base.findH σ2.store g.cj = none ∨ 65535 < g.cnP + rl.nfields) →
        Run W K n x x.σ = .ok (.fire v1 g.major rl.nfields, σ2) := fun h => by rw [hrun2, keep_no h]
    have hfp : ∀ s' : MachineData, s'.regs.rsp = s.regs.rsp → s'.df = s.df → Kept s s' → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.regs.rbx = s.regs.rbx →
        s'.regs.rbp = s.regs.rbp → s'.regs.r12 = s.regs.r12 → FP W x t s' := fun s' => hf.keep W
    have hnf64 : rl.nfields < 2 ^ 64 := Nat.lt_of_lt_of_le hnf32 (by decide)
    have hargs : ∃ L, Red.appArgsAccS σ2.store g.major [] = some L ∧ rl.nfields ≤ L.length := ⟨L, hL2, by rw [hsz]; exact Nat.le_add_left _ _⟩
    have hml2 : LiveE σ2.store g.major := hg.live.ext hext2
    have hna64 : (BitVec.ofNat 64 (g.cnP + rl.nfields)).toNat = g.cnP + rl.nfields := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h64
    xrun hk
    ·
      rename_i h0'
      xcut (.nk v1 g.major rl.nfields σ2 x2 φ2)
      case pre =>
        refine ⟨h0, hfp _ rfl (by first | rfl | exact hf.hdf.symm) ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hs2, hno (Or.inl ?_), hr1, hl1, h13, hml2, hnf64, hargs⟩
        refine ConLecheX86.F2.Prove.Env.findH_none hER hvn2 ?_
        rw [← hlw, ← sw32 hdi hcj32]; exact congrArg BitVec.toNat h0'
      case mem =>
        refine SepProp.Satisfies.mono (ok_mem W (v := BitVec.setWidth 32 s.regs.rdi.toBitVec) (w := BitVec.ofNat 64 (g.cnP + rl.nfields))) ?_
        rw [hcells, ← hoff, rkOff]
        simp only [KView.Stk.kRestR, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
        rw [← hB15, ← hS14]
        xsep hm
    ·
      have h0' : (65535#64).ult (BitVec.ofNat 64 (g.cnP + rl.nfields)) = true := by with_reducible assumption
      xcut (.nk v1 g.major rl.nfields σ2 x2 φ2)
      case pre =>
        refine ⟨h0, hfp _ rfl (by first | rfl | exact hf.hdf.symm) ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hs2, hno (Or.inr ?_), hr1, hl1, h13, hml2, hnf64, hargs⟩
        simp only [BitVec.ult, decide_eq_true_eq] at h0'
        rwa [hna64] at h0'
      case mem =>
        refine SepProp.Satisfies.mono (ok_mem W (v := BitVec.setWidth 32 s.regs.rdi.toBitVec) (w := BitVec.ofNat 64 (g.cnP + rl.nfields))) ?_
        rw [hcells, ← hoff, rkOff]
        simp only [KView.Stk.kRestR, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
        rw [← hB15, ← hS14]
        xsep hm
    ·
      have h1' : (x2.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat + 4) 0#32 == 0#32) = false := by with_reducible assumption
      have h0' : (65535#64).ult (BitVec.ofNat 64 (g.cnP + rl.nfields)) = false := by with_reducible assumption
      have hna : g.cnP + rl.nfields ≤ 65535 := by
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h0'
        rwa [hna64] at h0'
      have hw0 : ConLecheX86.F2.Prove.Env.nw x2.img.us g.cj ≠ 0 := by
        rw [← hlw, ← sw32 hdi hcj32]
        intro e
        rw [show x2.img.us.getD _ 0#32 = 0#32 from BitVec.eq_of_toNat_eq e] at h1'
        cases h1'
      obtain ⟨ci, hfH, -⟩ := findH_P hER hvn2 hw0
      have hlk : (x.fe.base.findH σ2.store g.cj).isSome = true := Option.isSome_iff_exists.2 ⟨ci, hfH⟩
      have hcj0 : 0 < g.cj := (handle_bounds hrep2.1.wf hvn2).1
      have hval : (((BitVec.ofNat 64 (g.cnP + rl.nfields) <<< 16 ||| BitVec.ofNat 64 rl.nfields) <<< 32) ||| s1.regs.rax.toBitVec).toNat =
          v1 + rl.nfields * 2 ^ 32 + (g.cnP + rl.nfields) * 2 ^ 48 :=
        rk_value hna64 (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hnf64) hr1 (by omega) (by omega) hb32
      have hat := rkAt_rule hkey hval (by omega) hr32 hcj0 hcj32 hb32 (by omega) (Nat.le_add_left _ _)
      have hrep3 := krep_put hs hrep2 (x := rkKey x.a.r g.cj) hat (fun r c b nf na e => by cases e; exact hl1)
      have hcells3 := kcells_put hs hrep2 x.S x.B (rkKey x.a.r g.cj)
        (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) <<< 32 ||| s.regs.r12.toBitVec)
        (((BitVec.ofNat 64 (g.cnP + rl.nfields) <<< 16 ||| BitVec.ofNat 64 rl.nfields) <<< 32) ||| s1.regs.rax.toBitVec)
      rw [hp] at hcells3
      xcut (.nk v1 g.major rl.nfields (rkSet σ2 (rkKey x.a.r g.cj) (.rule x.a.r g.cj v1 rl.nfields (g.cnP + rl.nfields))) (putRk hs x2 (rkKey x.a.r g.cj)
        (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) <<< 32 ||| s.regs.r12.toBitVec)
        (((BitVec.ofNat 64 (g.cnP + rl.nfields) <<< 16 ||| BitVec.ofNat 64 rl.nfields) <<< 32) ||| s1.regs.rax.toBitVec)) φ2)
      case pre =>
        refine ⟨h0, hfp _ rfl (by first | rfl | exact hf.hdf.symm) ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, ⟨hrep3, kgeom_put hs hs2.geo _ _ _, hs2.ext, hs2.fuel, hs2.pads⟩, ?_, hr1, hl1, h13,
          hml2, hnf64, hargs⟩
        rw [hrun2, keep_yes hlk hna]
      case mem =>
        refine SepProp.Satisfies.mono (ok_mem W (v := BitVec.setWidth 32 s.regs.rdi.toBitVec) (w := BitVec.ofNat 64 (g.cnP + rl.nfields))) ?_
        rw [hcells3, ← hoff, rkOff]
        simp only [KView.Stk.kRestR, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
        rw [← hB15, ← hS14]
        xsep hm

end Regions

end ConLecheX86.F2.Prove.F7.WmIota
