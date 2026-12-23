import ConLecheX86.F2.Prove.Head.WmIotaOk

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
open ConLecheX86.Prove.F7.IotaRec (rulesOff)

section Meets

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 16000000 in
/-- `wm_iota__ok`: the rule's body. -/
theorem r_ok {k : Nat} (hk : XInfixAt code k) (n nd : Nat) (hnd : nd ≤ 65536)
    (hrba : (ruleBodyAtK W nd).Meets 0 (Kraken.Labels.label! "rule_body_at"))
    (x : A W) (R : SepProp) (ra : Int64) (t : MachineData) (g : G W) (rl : RecRuleH) :
    (cuts W K n x R ra t).Region ((wmIotaC W K n).Outcome 0 x R ra t) (.ok g rl) := by
  xenter hk
  obtain ⟨h0, hf, ⟨s₀, hg⟩, h13, hdi, hfind, ⟨L, hL, hsz⟩, hn⟩ := hpre
  have hb := t_of_s hf.hsp
  obtain ⟨hsr, hsw⟩ : StackAt 72 t.regs.rsp.toBitVec := h0.harea.guard (by have := h0.hlo1; unfold cStackSlack at this; omega)
  rw [hb] at hsr hsw
  obtain ⟨hal0, harea8, -⟩ := call_area W h0 hf
  have hrep := hg.st.rep
  obtain ⟨ws, lim, o, hra, hR, hcr, hlim, hwr, hbN, hE⟩ := rec_area W h0
  have hE1 : ∀ S, EnvCells S g.x₁.env ⊢ (x.a.base ↦₆₄* ws) ∗ anyHeap := by rw [show g.x₁.env = x.x.env from hg.st.geo.2.2.1]; exact hE
  have ho6 := hcr.1
  have hbx : s.regs.rbx.toBitVec = x.a.base + BitVec.ofNat 64 (8 * o) := hf.hbx.trans hR
  obtain ⟨-, -, -, -, -, hml, hus, hc, -, hrn, hcn⟩ := id h0.hregs
  have hnmv : ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0#64) 0 32 = x.a.c := hcr.2.1.trans hc.symm
  have hc32 : x.a.c < 2 ^ 32 := by rw [← hnmv]; exact ConLecheX86.Prove.F7.IotaRec.fld_lt32 _ _
  obtain ⟨h', -, hv'⟩ := hg.head
  obtain ⟨hcjN, hcj32, -⟩ := M2c.CtorView.viewE_const hrep.1 hv'
  have hu32 : x.a.us < 2 ^ 32 := by
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 hus
    exact (handle_bounds h0.hrep.1.wf (ConLecheX86.Link.node?_of_viewLs hl)).2
  have hus1 : (g.σ₁.store.viewLs? x.a.us).isSome := by
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 hus
    rw [hg.st.ext.viewLs? hl]; rfl
  have hM32 : g.major < 2 ^ 32 := hg.live.lt32 hrep.1.wf
  have hnf32 : rl.nfields < 2 ^ 32 := by
    obtain ⟨i, hi, hri⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some hfind)
    have := ConLecheX86.Prove.F7.IotaRec.ruleAt_nfields_lt (IotaRec.recAt_rule hcr i hi)
    rw [hri] at this; exact this
  simp only [FMem, FrameS]
  refine wpS_crec W 1 0 8 .W32 (S := x.S) (B := x.B) (xc := g.x₁) (by xent) hE1 hwr (by omega) hbx rfl (by decide) (by omega) fun hr1 hk1 => ?_
  simp only [Nat.mul_zero] at hr1
  xrun hk
  xcallK2 (ConLecheX86.F2.Prove.F7.rmC.meets_of_le (ConLecheX86.F2.Prove.F7.KView.withEnv W) hrba (Nat.le_refl _)) with
    (re x g.x₁ g.σ₁ g.φ₁ (⟨x.a.c, g.cj, x.a.us⟩ : RBK)) (frame := F1)
  case hmem =>
    simp only [KAt, re, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    xent
  case h14 => exact (congrArg _ hf.h14).trans h0.h14
  case h15 => exact (congrArg _ hf.h15).trans h0.h15
  case hregs =>
    refine ⟨?_, sw32 hdi hcj32, sw32 hf.h12 hu32, ?_, hcjN, hus1⟩
    · exact (congrArg (fun v => (BitVec.setWidth 64 (BitVec.ofNat 32 v)).toNat) hnmv).trans (zx32 hc32)
    · exact isName_ext hg.st.ext (by show IsName x.σ.store x.a.c; rw [hc]; exact hcn)
  case hrep => exact hrep
  case hn => exact Nat.le_trans hg.st.fuel h0.hφt
  case htop => exact Nat.le_trans hg.st.fuel h0.hφt
  case hlo => exact h0.hlo
  case hneed =>
    have h1 := h0.hlo1
    have h2 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 72 := by rw [hf.hsp]; exact sub72_toNat (by unfold cStackSlack at h1; omega)
    show x.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat
    unfold cStackSlack at h1; omega
  case hacc => exact h0.hacc.of_geom hg.st.geo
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
    simp only [KAt, re, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    xrun hk
    xend
    refine ret_out W K (.fire v1 g.major rl.nfields) σ2 x2 φ2 h0 hb ?_ (by first | rfl | exact hf.hdf) ⟨rfl, rfl, rfl, rfl, hf.h14, hf.h15⟩ hf.hkept
      (wi_fire hg.peel hg.run hfind hL hsz hn hm1) ⟨hres1.1, hres1.2, sw32 h13 hM32, hg.live.ext hext2, ?_⟩
      ⟨hrep2, hg.st.geo.trans hgeo2, hg.st.ext.trans hext2, Nat.le_trans hφ2 hg.st.fuel, ConLecheX86.F2.Prove.F7.KPadsKept.trans hg.st.ext hext2 hg.st.pads hext2_pk⟩
      hm ?_
    · rfl
    · show (BitVec.ofNat 64 rl.nfields).toNat = rl.nfields
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hnf32 (by decide))
    · refine SepProp.entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
          (pointsTo64_memRegion (s.regs.rsp.toBitVec + 8#64) (BitVec.ofNat 64 rl.nfields)))))))))))
      simp only [KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      xent

/-- **`wm_iota` meets `wmIotaC` at rank `n`**, its code placed anywhere. -/
theorem wm_iota_meets_code {k : Nat} (hk : XInfixAt code k) (n nd : Nat) (hnd : nd ≤ 65536)
    (hns : NatSuccSlot (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (hnh : ∀ (s : RState) (nm : ConLeche.Name) (h : Handle), s.store.WF → s.store.decodeN h = some nm → (Red.nameHF2 nm).run s = .ok (h, s))
    (hpm : (prepareMajorC W K n).Meets 0 (Kraken.Labels.label! "prepare_major"))
    (hrba : (ruleBodyAtK W nd).Meets 0 (Kraken.Labels.label! "rule_body_at")) :
    (wmIotaC W K n).Meets 0 (Kraken.Labels.label! "wm_iota") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨⟨h14, h15, hregs, hrep, hφn, hφt, hlo, hneed⟩, hxi⟩ := id hargs
  obtain ⟨hK, -, harea⟩ := id hacc
  exact (cuts W K n x R ra t).runs_label
    (fun
      | .entry => r_entry W K hk n x R ra t
      | .peel j h => r_peel W K hk n x R ra t j h
      | .w i h => r_w W K hk n hns hnh x R ra t i h
      | .prep => r_prep W K hk n hpm x R ra t
      | .v g i h => r_v W K hk n x R ra t g i h
      | .hav g => r_hav W K hk n x R ra t g
      | .rule g i => r_rule W K hk n x R ra t g i
      | .found g i => r_found W K hk n x R ra t g i
      | .nocert g rl => r_nocert W K hk n x R ra t g rl
      | .ok g rl => r_ok W K hk n nd hnd hrba x R ra t g rl
      | .ask g => r_ask W K hk n x R ra t g
      | .none σo xo φo => r_none W K hk n x R ra t σo xo φo)
    .entry rfl ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, ⟨h14, h15, hal, harea, hlo, hφn, hφt, hregs, hxi, hrep, hK⟩⟩ hmem

/-- **`wm_iota` meets `wmIotaC` at the text's placement.** -/
theorem wm_iota_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.wm_iota k) (n nd : Nat) (hnd : nd ≤ 65536)
    (hns : NatSuccSlot (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (hnh : ∀ (s : RState) (nm : ConLeche.Name) (h : Handle), s.store.WF → s.store.decodeN h = some nm → (Red.nameHF2 nm).run s = .ok (h, s))
    (hpm : (prepareMajorC W K n).Meets 0 (Kraken.Labels.label! "prepare_major"))
    (hrba : (ruleBodyAtK W nd).Meets 0 (Kraken.Labels.label! "rule_body_at")) :
    (wmIotaC W K n).Meets 0 (Kraken.Labels.label! "wm_iota") :=
  wm_iota_meets_code W K (code_eq_text ▸ hk) n nd hnd hns hnh hpm hrba

end Meets

end ConLecheX86.F2.Prove.F7.WmIota
