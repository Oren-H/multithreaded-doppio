import ConLecheX86.F2.Prove.Head.WmIotaSpine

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

theorem meas_hav2 {h : Nat} : 2 ^ 66 < 2 ^ 68 + h := by omega

theorem meas_prep {h : Nat} : 2 ^ 67 < 2 ^ 68 + h := by omega

section Regions

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 8000000 in
/-- `wm_iota__have`: the recursor's rules. -/
theorem r_hav {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : A W) (R : SepProp) (ra : Int64) (t : MachineData) (g : G W) :
    (cuts W K n x R ra t).Region ((wmIotaC W K n).Outcome 0 x R ra t) (.hav g) := by
  xenter hk
  obtain ⟨h0, hf, hg, hdi, hna⟩ := hpre
  obtain ⟨ws, lim, o, hra, hR, hcr, hlim, hwr, hbN, hE⟩ := rec_area W h0
  have hE1 : ∀ S, EnvCells S g.x₁.env ⊢ (x.a.base ↦₆₄* ws) ∗ anyHeap := by rw [show g.x₁.env = x.x.env from hg.st.geo.2.2.1]; exact hE
  have ho6 := hcr.1
  have hbx : s.regs.rbx.toBitVec = x.a.base + BitVec.ofNat 64 (8 * o) := hf.hbx.trans hR
  have hrl := ConLecheX86.Prove.F7.IotaRec.recAt_rules_len hcr
  have hrl32 := ConLecheX86.Prove.F7.IotaRec.recAt_rules_len_lt hcr
  have hq32 : ConLecheX86.Prove.Store.fld (ws.getD (o + 4) 0#64) 32 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  simp only [FMem]
  refine wpS_crec W 4 0 32 .W32 (S := x.S) (B := x.B) (xc := g.x₁) (by xent) hE1 hwr (by omega) hbx rfl (by decide) (by omega) fun hrd1 hok1 => ?_
  refine wpS_crec W 4 4 36 .W32 (S := x.S) (B := x.B) (xc := g.x₁) (by xent) hE1 hwr (by omega) hbx rfl (by decide) (by omega) fun hrd2 hok2 => ?_
  simp only [Nat.mul_zero] at hrd1
  xrun hk
  xcut (.rule g 0)
  · refine ⟨h0, ⟨hf.hsp, hf.hdf, hf.hkept, hf.h14, hf.h15, hf.hbx, hf.hbp, hf.h12⟩, ⟨hg.peel, hg.run, hg.st, hg.live, hg.h13, hg.crec, hg.head, hg.hind⟩,
      hdi, hna, Nat.zero_le _, ?_, ⟨o, hR, ws, lim, hcr, hra, ?_⟩, ?_⟩
    · exact (congrArg (fun v => (BitVec.setWidth 64 (BitVec.ofNat 32 v)).toNat) hrl).trans (zx32 hrl32)
    · show s.regs.rbp.toBitVec + _ = _
      rw [hf.hbp]
      exact rule_addr hq32
    · intro rl hr; simp at hr
  · simp only [FMem]
    xsep hm
  · exact meas_rule (h := 0) hrl32 (Nat.le_refl _)

/-- ENV's base word and ENV out of the environment's cells. -/
theorem env_split (S : BitVec 64) (e : EnvImg) : ∃ Rest, EnvCells S e = ((S + 1248#64) ↦₆₄ e.eb) ∗ ((e.eb ↦₆₄* e.ews) ∗ Rest) := by
  refine ⟨((e.rb ↦₆₄* e.rws) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
      ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
      ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
      ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
      (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws)), ?_⟩
  unfold EnvCells; ac_rfl

/-- A name node's link word lies in the arena, and is its unit `h + 4`. -/
theorem link_unit {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeN} (hn : st.node? h = some (.n v)) :
    (h : Nat) + 5 < img.us.length ∧ (img.us.getD (h + 4) 0#32).toNat = ConLecheX86.F2.Prove.Env.nw img.us h := by
  have h1 := name_word_lt_top2 hok.wf2 hn
  have h2 := hok.wf.top_le
  have h3 := hok.arena.len
  refine ⟨by simp only [Handle] at *; omega, ?_⟩
  unfold ConLecheX86.F2.Prove.Env.nw
  exact (fld_u64At_loU img.us (h + 4)).symm

set_option maxHeartbeats 16000000 in
/-- `wm_iota__w`. -/
theorem r_w {k : Nat} (hk : XInfixAt code k) (n : Nat) (hns : NatSuccSlot (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (hnh : ∀ (s : RState) (nm : ConLeche.Name) (h : Handle), s.store.WF → s.store.decodeN h = some nm → (Red.nameHF2 nm).run s = .ok (h, s))
    (x : A W) (R : SepProp) (ra : Int64) (t : MachineData) (i h : Nat) :
    (cuts W K n x R ra t).Region ((wmIotaC W K n).Outcome 0 x R ra t) (.w i h) := by
  xenter hk
  obtain ⟨h0, hf, h13, hdx, hax, hlive, hps, hna, hfn⟩ := hpre
  have hrep := h0.hrep
  have hok := hrep.1
  have hacc := h0.hacc
  have hB15 : s.regs.r15.toBitVec = x.B := by rw [hf.h15]; exact h0.h15
  have hS14 : s.regs.r14.toBitVec = x.S := by rw [hf.h14]; exact h0.h14
  have hB : WrOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := hB15 ▸ hacc.1.2.1
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [hS14]; exact hacc.1.1
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hlive
  obtain ⟨htag, hfl1, hh1, hh2, hh32⟩ := F2.Prove.F5.Spine.live_facts hok hv
  have hrb : s.regs.rdx.toBitVec.toNat + 2 < x.x.img.us.length := by omega
  have hml : LiveE x.σ.store x.a.m := h0.hregs.2.2.2.2.2.1
  have hm32 : x.a.m < 2 ^ 32 := hml.lt32 hok.wf
  have hfp : ∀ s' : MachineData, s'.regs.rsp = s.regs.rsp → s'.df = s.df → Kept s s' → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 →
      s'.regs.rbx = s.regs.rbx → s'.regs.rbp = s.regs.rbp → s'.regs.r12 = s.regs.r12 → FP W x t s' := fun s' a b c d e f g h =>
    ⟨(congrArg _ a).trans hf.hsp, b.trans hf.hdf, ⟨c.1.trans hf.hkept.1, c.2.1.trans hf.hkept.2.1, c.2.2.1.trans hf.hkept.2.2.1, c.2.2.2.trans hf.hkept.2.2.2⟩,
      d.trans hf.h14, e.trans hf.h15, (congrArg _ f).trans hf.hbx, (congrArg _ g).trans hf.hbp, (congrArg (fun r => r.toBitVec.toNat) h).trans hf.h12⟩
  obtain ⟨Rest, hES⟩ := env_split s.regs.r14.toBitVec x.x.env
  have henvE : (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env = EnvCells s.regs.r14.toBitVec x.x.env := rfl
  simp only [FMem, KCells, StoreCells2]
  rw [← hB15, ← hS14, henvE, hES]
  have hprep : ∀ (s' : MachineData), FP W x t s' → s'.regs.r13 = s.regs.r13 → (cuts W K n x R ra t).pre .prep s' := fun s' a b =>
    ⟨h0, a, (congrArg (fun r => r.toBitVec.toNat) b).trans h13, hps⟩
  xrun hk
  ·
    rename_i h5
    rw [hdx] at h5
    obtain ⟨f, a, rfl⟩ := app_of_tag hok hv h5
    have hw1 := app_unit1 hok hv
    obtain ⟨hflt, -, hfl, -⟩ := F5.Spine.app_kids hok.wf hv
    xcut (.w (i + 1) f)
    · refine ⟨h0, hfp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, h13, ?_, ?_, hfl, hps, ?_, ?_⟩
      · show (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat = f
        rw [hdx, hw1]; exact unit_val' rfl (Nat.lt_trans hflt hh32)
      · show (s.regs.rax.toBitVec + 1#64).toNat = i + 1
        rw [BitVec.toNat_add, hax]; simp only [BitVec.toNat_ofNat]
        have hle : i < 2 ^ 32 := numArgs_bound hok.wf hlive hna hm32
        omega
      · rw [hna, F5.Spine.numArgsS_app hv hflt]
      · rw [hfn, F5.Spine.appFnS_app hv hflt]
    · simp only [FMem, KCells, StoreCells2]
      rw [← hB15, ← hS14, henvE, hES]
      xsep hm
    · exact meas_step hflt
  ·
    xcut .prep
    · exact hprep _ (hfp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl) rfl
    · simp only [FMem, KCells, StoreCells2]
      rw [← hB15, ← hS14, henvE, hES]
      xsep hm
    · exact meas_prep
  ·
    rename_i h5 h4
    rw [hdx] at h5 h4
    have hnapp := not_app_of_tag hok hv h5
    obtain ⟨cj, usj, rfl⟩ := const_of_tag hok hv h4
    obtain ⟨⟨vn, hvn⟩, hcj32, hcju⟩ := M2c.CtorView.viewE_const hok hv
    obtain ⟨hl5, hlw⟩ := link_unit hok hvn
    have hRD : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 2) 0#32)).toNat = cj := by 
      rw [hdx]; exact (congrArg (fun v => (BitVec.setWidth 64 v).toNat) hcju).trans (zx32 hcj32)
    have hb4 : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 2) 0#32)).toNat + 4 < x.x.img.us.length := by 
      rw [hRD]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hl5
    have hS0 : SP W x x.σ x.x x.φ := ⟨hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩
    have hER := hrep.2.2.1.1
    have hEA := hacc.2.2.1
    obtain ⟨u, hu⟩ : ∃ u, x.x.img.us.getD ((BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 2) 0#32)).toNat + 4) 0#32 = u := ⟨_, rfl⟩
    have hun : u.toNat = ConLecheX86.F2.Prove.Env.nw x.x.img.us cj := by rw [← hu, hRD]; exact hlw
    xrun hk
    ·
      xcut .prep
      · exact hprep _ (hfp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl) rfl
      · simp only [FMem, KCells, StoreCells2]
        rw [← hB15, ← hS14, henvE, hES]
        xsep hm
      · exact meas_prep
    rename_i hl0
    rw [hu] at hl0 ⊢
    have hw0 : ConLecheX86.F2.Prove.Env.nw x.x.img.us cj ≠ 0 := by
      rw [← hun]; intro h00
      have : u = 0#32 := BitVec.eq_of_toNat_eq h00
      rw [this] at hl0; exact absurd hl0 (by decide)
    obtain ⟨c, hfV, hcrc⟩ := ConLecheX86.F2.Prove.Env.findV_P hER hvn hw0
    have hoL := hcrc.1
    have hetL := hER.et_le
    have hebN := hER.eb_geom.2
    have hR9 : x.x.env.eb + BitVec.setWidth 64 u * 8#64 = x.x.env.eb + BitVec.ofNat 64 (8 * ConLecheX86.F2.Prove.Env.nw x.x.img.us cj) := by
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, BitVec.toNat_setWidth, hun, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have : ConLecheX86.F2.Prove.Env.nw x.x.img.us cj < 2 ^ 32 := by rw [← hun]; exact u.isLt
      omega
    have hrk : RdOK (x.x.env.eb + BitVec.setWidth 64 u * 8#64) 1 :=
      ConLecheX86.Prove.F7.M2c.CtorView.rdok_fld0 hEA.1 hR9 (by omega) (by omega)
    refine ConLecheX86.Prove.F7.M2c.CtorView.wpS_rd (ConLecheX86.Prove.F7.M2c.CtorView.rd_fld0 (w := .W8) (a := x.x.env.eb) (ws := x.x.env.ews) (by xent) hR9
      (by omega) (by decide)) fun hr4 => ?_
    obtain ⟨hlenH, hdec⟩ := hns _ _ _ hrep.2.2.2.1
    have hH : RdOK (s.regs.r14.toBitVec + 8212#64) 4 := rd_h5 (hS14 ▸ hacc.2.2.2.1) hlenH
    have hnaI : Red.numArgsS x.σ.store x.a.m 0 = some i := hna.trans (F5.Spine.numArgsS_other hv hnapp i)
    have hfnI : Red.appFnS x.σ.store x.a.m = some h := hfn.trans (F5.Spine.appFnS_other hv hnapp)
    have hls := const_ls hok.wf hv
    have hh := hnh x.σ _ _ hok.wf hdec
    have hhave : BitVec.ofNat 8 (ConLecheX86.Prove.Store.fld (x.x.env.ews.getD (ConLecheX86.F2.Prove.Env.nw x.x.img.us cj) 0#64) 0 8) = 5#8 →
        (cj ≠ (x.x.hs.getD 5 0#32).toNat ∨ i ≠ 1) → ∃ g : G W, g.x₁ = x.x ∧ g.φ₁ = x.φ ∧ ∀ s' : MachineData, FP W x t s' → s'.regs.r13 = s.regs.r13 →
          s'.regs.rax = s.regs.rax → s'.regs.rdi.toBitVec.toNat = cj → s'.regs.r8.toBitVec = x.x.env.eb →
          s'.regs.r9.toBitVec = x.x.env.eb + BitVec.setWidth 64 u * 8#64 → (cuts W K n x R ra t).pre (.hav g) s' := by
      intro h5 hor
      have hk5 : kindOf x.x.env.ews (ConLecheX86.F2.Prove.Env.nw x.x.img.us cj) = 5 := by
        unfold kindOf
        exact ConLecheX86.Prove.F7.M2c.CtorView.ofNat_eq_lit (n := 8) h5 (ConLecheX86.Prove.F7.M2c.CtorView.fld_lt _ _ _) (by decide)
      obtain ⟨cvj, nP, nF, ind, rfl⟩ := ckOf_eq_ctor.mp (hcrc.kind.symm.trans hk5)
      refine ⟨⟨x.σ, x.x, x.φ, x.a.m, cj, usj, cvj, nP, nF, ind⟩, rfl, rfl, fun s' a b c d e f => ⟨h0, a, ⟨hps, ?_, hS0, hml, ?_, ?_, ⟨h, hfnI, hv⟩, ?_⟩, d, ?_⟩⟩
      · exact prep_fast hfnI hv hfV (nsa_false hfnI hv hnaI hls hh hor)
      · exact (congrArg (fun r => r.toBitVec.toNat) b).trans h13
      · exact ⟨ConLecheX86.F2.Prove.Env.nw x.x.img.us cj, Or.inl ⟨by rw [f]; exact hR9, by rw [e], hcrc⟩⟩
      · exact hrep.2.2.1.names.find hfV
      · rw [hnaI, c]; exact congrArg some hax.symm
    xrun hk
    ·
      xcut .prep
      · exact hprep _ (hfp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl) rfl
      · simp only [FMem, KCells, StoreCells2]
        rw [← hB15, ← hS14, henvE, hES]
        xsep hm
      · exact meas_prep
    ·
      rename_i h5 hne
      have hcne : cj ≠ (x.x.hs.getD 5 0#32).toNat := fun e => by
        have h1 : x.x.img.us.getD (h + 2) 0#32 = x.x.hs.getD 5 0#32 := (name_cmp (cn := cj) hcju hcj32).2 e
        rw [hdx, h1] at hne; simp at hne
      obtain ⟨g, hg1, hg2, hg3⟩ := hhave h5 (Or.inl hcne)
      xcut (.hav g)
      · exact hg3 _ (hfp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl) rfl rfl hRD rfl rfl
      · rw [hg1, hg2]
        simp only [FMem, KCells, StoreCells2]
        rw [← hB15, ← hS14, henvE, hES]
        xsep hm
      · exact meas_hav2
    ·
      have hne : (s.regs.rax.toBitVec == 1#64) = false := by assumption
      have h5 : BitVec.ofNat 8 (ConLecheX86.Prove.Store.fld (x.x.env.ews.getD (ConLecheX86.F2.Prove.Env.nw x.x.img.us cj) 0#64) 0 8) = 5#8 := by assumption
      have hi1 : i ≠ 1 := fun e => by
        have : s.regs.rax.toBitVec = 1#64 := BitVec.eq_of_toNat_eq (by rw [hax, e]; rfl)
        rw [this] at hne; simp at hne
      obtain ⟨g, hg1, hg2, hg3⟩ := hhave h5 (Or.inr hi1)
      xcut (.hav g)
      · exact hg3 _ (hfp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl) rfl rfl hRD rfl rfl
      · rw [hg1, hg2]
        simp only [FMem, KCells, StoreCells2]
        rw [← hB15, ← hS14, henvE, hES]
        xsep hm
      · exact meas_hav2
    ·
      xcut .prep
      · exact hprep _ (hfp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl) rfl
      · simp only [FMem, KCells, StoreCells2]
        rw [← hB15, ← hS14, henvE, hES]
        xsep hm
      · exact meas_prep

end Regions

end ConLecheX86.F2.Prove.F7.WmIota
