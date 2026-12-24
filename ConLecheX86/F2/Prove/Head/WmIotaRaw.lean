import ConLecheX86.F2.Prove.Head.WmIotaFacts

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

theorem meas_go' {h : Nat} : 2 ^ 70 < 2 ^ 71 + h := by omega

theorem meas_succ {h : Nat} : 2 ^ 70 + 2 < 2 ^ 71 + h := by omega

theorem meas_ask0 {h : Nat} (hh : 1 < h) : 2 ^ 70 + 1 < 2 ^ 71 + h := by omega

/-- **`Nat.succ`'s handle is slot 5 of the constants' area.** -/
def SuccSlot [XHost] (W : KView) : Prop :=
  ∀ {fe : EnvV} {x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)} {σ : RState}, KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) fe x σ →
    x.hs.length = 4096 ∧ (x.hs.getD 5 0#32).toNat = fe.wk.get .natSuccName

/-- A name's handle is the well-known name's: the two are compared by handle. -/
theorem wkSucc_iff {fe : EnvV} {cj w : Nat} (hw : w = fe.wk.get .natSuccName) : M3c.wkIs fe cj .natSuccName = true ↔ cj = w := by
  rw [hw]; exact ConLecheX86.Prove.F7.ReduceNat.wkIs_iff

section Regions

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- The memory before the frame without its two empty parts. -/
theorem emem_open (x : A W) (R : SepProp) (ra : Int64) (r : BitVec 64) :
    EMem W x R ra r = ((r ↦₆₄ ra.toBitVec) ∗ (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗
      memRegion x.lo (r.toNat - x.lo.toNat)) ∗ R) := by
  unfold EMem
  rw [memRegion_zero, emp_sepConj, emp_sepConj]

/-- The memory plays no part in it. -/
theorem BP.mem {x : A W} {t s : MachineData} (h : BP W x t s) {m : DataMem} : BP W x t { s with dmem := m } := ⟨h.hsp, h.hsaved, h.hdf, h.hkept, h.hdi, h.hsi, h.hdx, h.hcx, h.h8⟩

/-- Another state with the same words of the call's registers. -/
theorem BP.keep {x : A W} {t s s' : MachineData} (h : BP W x t s) (a : s'.regs.rsp = s.regs.rsp) (b : s'.df = s.df) (c : Kept s s')
    (d : Kraken.X64.SysV.SavedRegs s s') (e : s'.regs.rdi = s.regs.rdi) (f : s'.regs.rsi = s.regs.rsi) (g : s'.regs.rdx = s.regs.rdx) (i : s'.regs.rcx = s.regs.rcx)
    (j : s'.regs.r8 = s.regs.r8) : BP W x t s' :=
  ⟨a.trans h.hsp, ⟨d.1.trans h.hsaved.1, d.2.1.trans h.hsaved.2.1, d.2.2.1.trans h.hsaved.2.2.1, d.2.2.2.1.trans h.hsaved.2.2.2.1, d.2.2.2.2.1.trans h.hsaved.2.2.2.2.1,
    d.2.2.2.2.2.trans h.hsaved.2.2.2.2.2⟩, b.trans h.hdf,
    ⟨c.1.trans h.hkept.1, c.2.1.trans h.hkept.2.1, c.2.2.1.trans h.hkept.2.2.1, c.2.2.2.trans h.hkept.2.2.2⟩, by rw [e]; exact h.hdi, by rw [f]; exact h.hsi,
    by rw [g]; exact h.hdx, by rw [i]; exact h.hcx, j.trans h.h8⟩

set_option maxHeartbeats 16000000 in
/-- `wm_iota__w`. -/
theorem r_w {k : Nat} (hk : XInfixAt code k) (n : Nat) (hns : SuccSlot W) (x : A W) (R : SepProp) (ra : Int64) (t : MachineData) (i h : Nat) :
    (cuts W K n x R ra t).Region ((wmIotaC W K n).Outcome 0 x R ra t) (.w i h) := by
  xenter hk
  obtain ⟨h0, hp, hdx, hax, hlive, hna, hfn⟩ := hpre
  have hrep := h0.hrep
  have hok := hrep.1
  have hacc := h0.hacc
  have hB15 : s.regs.r15.toBitVec = x.B := (congrArg _ hp.hsaved.2.2.2.2.2).trans h0.h15
  have hS14 : s.regs.r14.toBitVec = x.S := (congrArg _ hp.hsaved.2.2.2.2.1).trans h0.h14
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := hB15 ▸ hacc.1.2.1
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [hS14]; exact hacc.1.1
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hlive
  obtain ⟨htag, hfl1, hh1, hh2, hh32⟩ := F2.Prove.F5.Spine.live_facts hok hv
  have hrb : s.regs.r9.toBitVec.toNat + 2 < x.x.img.us.length := by omega
  have hml : LiveE x.σ.store x.a.m := h0.hregs.2.2.2.2.2.1
  have hm32 : x.a.m < 2 ^ 32 := hml.lt32 hok.wf
  obtain ⟨Rest, hES⟩ := env_split s.regs.r14.toBitVec x.x.env
  have henvE : (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env = EnvCells s.regs.r14.toBitVec x.x.env := rfl
  rw [emem_open]
  simp only [KCells, StoreCells2]
  rw [← hB15, ← hS14, henvE, hES]
  have hbp : ∀ s' : MachineData, s'.regs.rsp = s.regs.rsp → s'.df = s.df → Kept s s' → Kraken.X64.SysV.SavedRegs s s' → s'.regs.rdi = s.regs.rdi →
      s'.regs.rsi = s.regs.rsi → s'.regs.rdx = s.regs.rdx → s'.regs.rcx = s.regs.rcx → s'.regs.r8 = s.regs.r8 → BP W x t s' := fun _ a b c d e f g i j =>
    hp.keep W a b c d e f g i j
  have hgo : ∀ (y : Way) (s' : MachineData), BP W x t s' → s'.regs.r11.toBitVec.toNat = y.num → y.regs W x s' →
      (match y with
        | .prep => Run W K n x x.σ = prepWay x.fe x.e (K x.fe n x.e) x.a.d x.a.c x.a.r x.a.cv x.a.mI x.a.isK x.a.rules x.a.m x.σ
        | y => Run W K n x x.σ = peeled x.a.cv x.a.mI (y.rest W K n x) x.σ) → (cuts W K n x R ra t).pre (.go y) s' := fun y s' a b c d => ⟨h0, a, b, c, d⟩
  xrun hk
  ·
    rename_i h5
    rw [hdx] at h5
    obtain ⟨f, a, rfl⟩ := app_of_tag hok hv h5
    have hw1 := app_unit1 hok hv
    obtain ⟨hflt, -, hfl, -⟩ := F5.Spine.app_kids hok.wf hv
    xcut (.w (i + 1) f)
    · refine ⟨h0, hbp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, ?_, ?_, hfl, ?_, ?_⟩
      · show (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.r9.toBitVec.toNat + 1) 0#32)).toNat = f
        rw [hdx, hw1]; exact unit_val' rfl (Nat.lt_trans hflt hh32)
      · show (s.regs.r10.toBitVec + 1#64).toNat = i + 1
        rw [BitVec.toNat_add, hax]; simp only [BitVec.toNat_ofNat]
        have hle : i < 2 ^ 32 := numArgs_bound hok.wf hlive hna hm32
        omega
      · rw [hna, F5.Spine.numArgsS_app hv hflt]
      · rw [hfn, F5.Spine.appFnS_app hv hflt]
    · rw [emem_open]
      simp only [KCells, StoreCells2]
      rw [← hB15, ← hS14, henvE, hES]
      xsep hm
    · exact meas_step hflt
  ·
    rename_i h5 h4
    rw [hdx] at h5 h4
    have hnapp := not_app_of_tag hok hv h5
    obtain ⟨cj, usj, rfl⟩ := const_of_tag hok hv h4
    obtain ⟨⟨vn, hvn⟩, hcj32, hcju⟩ := M2c.CtorView.viewE_const hok hv
    obtain ⟨hl5, hlw⟩ := link_unit hok hvn
    have hRD : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.r9.toBitVec.toNat + 2) 0#32)).toNat = cj := by
      rw [hdx]; exact (congrArg (fun v => (BitVec.setWidth 64 v).toNat) hcju).trans (zx32 hcj32)
    have hb4 : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.r9.toBitVec.toNat + 2) 0#32)).toNat + 4 < x.x.img.us.length := by
      rw [hRD]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hl5
    have hER := hrep.2.2.1.1
    have hEA := hacc.2.2.1
    obtain ⟨u, hu⟩ : ∃ u, x.x.img.us.getD ((BitVec.setWidth 64 (x.x.img.us.getD (s.regs.r9.toBitVec.toNat + 2) 0#32)).toNat + 4) 0#32 = u := ⟨_, rfl⟩
    have hun : u.toNat = ConLecheX86.F2.Prove.Env.nw x.x.img.us cj := by rw [← hu, hRD]; exact hlw
    have hnaI : Red.numArgsS x.σ.store x.a.m 0 = some i := hna.trans (F5.Spine.numArgsS_other hv hnapp i)
    have hfnI : Red.appFnS x.σ.store x.a.m = some h := hfn.trans (F5.Spine.appFnS_other hv hnapp)
    have hnA : numA x.σ.store x.a.m = i := numA_of hnaI
    have hrsi : s.regs.rsi.toBitVec = x.x.env.eb := hp.hsi.trans h0.heb
    xrun hk
    rotate_left
    ·
      rename_i hl0
      rw [hu] at hl0
      have hw0 : ConLecheX86.F2.Prove.Env.nw x.x.img.us cj = 0 := by rw [← hun, hl0]; rfl
      xcut (.go .slow)
      · exact hgo .slow _ (hbp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl) rfl trivial
          (wi_far (headK_far hfnI hv (ConLecheX86.F2.Prove.Env.findH_none hER hvn hw0)))
      · rw [emem_open]
        simp only [KCells, StoreCells2]
        rw [← hB15, ← hS14, henvE, hES]
        xsep hm
      · exact meas_go'
    rename_i hl0
    rw [hu] at hl0 ⊢
    have hw0 : ConLecheX86.F2.Prove.Env.nw x.x.img.us cj ≠ 0 := by
      rw [← hun]; intro h00
      have : u = 0#32 := BitVec.eq_of_toNat_eq h00
      rw [this] at hl0; exact absurd hl0 (by decide)
    obtain ⟨c, hfH, -, hcrc⟩ := findH_P hER hvn hw0
    have hoL := hcrc.1
    have hetL := hER.et_le
    have hebN := hER.eb_geom.2
    have hR9 : s.regs.rsi.toBitVec + BitVec.setWidth 64 u * 8#64 = x.x.env.eb + BitVec.ofNat 64 (8 * ConLecheX86.F2.Prove.Env.nw x.x.img.us cj) := by
      rw [hrsi]; exact link_addr hun
    have hrk : RdOK (s.regs.rsi.toBitVec + BitVec.setWidth 64 u * 8#64) 1 :=
      ConLecheX86.Prove.F7.M2c.CtorView.rdok_fld0 hEA.1 hR9 (by omega) (by omega)
    refine ConLecheX86.Prove.F7.M2c.CtorView.wpS_rd (ConLecheX86.Prove.F7.M2c.CtorView.rd_fld0 (w := .W8) (a := x.x.env.eb) (ws := x.x.env.ews) (by xent) hR9
      (by omega) (by decide)) fun hr4 => ?_
    obtain ⟨hlenH, h5w⟩ := hns hrep
    have hH : RdOK (s.regs.r14.toBitVec + 8212#64) 4 := rd_h5 (hS14 ▸ hacc.2.2.2.1) hlenH
    have hctor : BitVec.ofNat 8 (ConLecheX86.Prove.Store.fld (x.x.env.ews.getD (ConLecheX86.F2.Prove.Env.nw x.x.img.us cj) 0#64) 0 8) = 5#8 →
        ∃ cvj nP nF ind, HC x.fe x.σ.store x.a.m h cj usj cvj nP nF ind := by
      intro h5
      have hk5 : kindOf x.x.env.ews (ConLecheX86.F2.Prove.Env.nw x.x.img.us cj) = 5 := by
        unfold kindOf
        exact ConLecheX86.Prove.F7.M2c.CtorView.ofNat_eq_lit (n := 8) h5 (ConLecheX86.Prove.F7.M2c.CtorView.fld_lt _ _ _) (by decide)
      obtain ⟨cvj, nP, nF, ind, rfl⟩ := ckOf_eq_ctor.mp (hcrc.kind.symm.trans hk5)
      exact ⟨cvj, nP, nF, ind, HC.of_link hfnI hv hfH⟩
    have hname : x.x.img.us.getD (s.regs.r9.toBitVec.toNat + 2) 0#32 = x.x.hs.getD 5 0#32 ↔ M3c.wkIs x.fe cj .natSuccName = true := by
      rw [hdx, wkSucc_iff h5w]; exact name_cmp hcju hcj32
    have hmemE : EMem W x R ra s.regs.rsp.toBitVec = EMem W x R ra s.regs.rsp.toBitVec := rfl
    conv at hmemE =>
      lhs
      rw [emem_open]
      simp only [KCells, StoreCells2]
      rw [← hB15, ← hS14, henvE, hES]
    have hgoP : ∀ (q : MachineData) (P : DataMem → Prop), BP W x t q → q.regs.r11.toBitVec.toNat = 0 →
        Run W K n x x.σ = prepWay x.fe x.e (K x.fe n x.e) x.a.d x.a.c x.a.r x.a.cv x.a.mI x.a.isK x.a.rules x.a.m x.σ →
        q.regs.rsp = s.regs.rsp → (∀ m, P m → m ⊨ EMem W x R ra s.regs.rsp.toBitVec) →
        ExitS (fun a s' => Runs a s' ((cuts W K n x R ra t).Tgt ((wmIotaC W K n).Outcome 0 x R ra t) (2 ^ 71 + h))) (Kraken.Labels.label! "wm_iota__go") q P :=
      fun q P a b c d e => exit_cut (C := cuts W K n x R ra t) (.go .prep) rfl fun m hm => ⟨⟨h0, a.mem, b, trivial, c⟩, by show m ⊨ EMem W x R ra q.regs.rsp.toBitVec; rw [d]; exact e m hm, meas_go'⟩
    have hask : ∀ {cvj nP nF ind}, HC x.fe x.σ.store x.a.m h cj usj cvj nP nF ind → ¬ Succ1 x.fe cj i → ∀ (q : MachineData) (P : DataMem → Prop), BP W x t q →
        q.regs.r9 = s.regs.r9 → q.regs.r10 = s.regs.r10 → q.regs.rax.toBitVec.toNat = cj → q.regs.rsp = s.regs.rsp → (∀ m, P m → m ⊨ EMem W x R ra s.regs.rsp.toBitVec) →
        ExitS (fun a s' => Runs a s' ((cuts W K n x R ra t).Tgt ((wmIotaC W K n).Outcome 0 x R ra t) (2 ^ 71 + h))) (Kraken.Labels.label! "wm_iota__ask0") q P :=
      fun hc hs1 q P a b c d e f => exit_cut (C := cuts W K n x R ra t) (.ask0 h cj usj _ _ _ _) rfl fun m hm =>
        ⟨⟨h0, a.mem, hc, by rw [hnA]; exact hs1, by show q.regs.r9.toBitVec.toNat = h; rw [b]; exact hdx, d,
          by show _ = some q.regs.r10.toBitVec.toNat; rw [c, hax]; exact hnaI⟩, by show m ⊨ EMem W x R ra q.regs.rsp.toBitVec; rw [e]; exact f m hm, meas_ask0 hh1⟩
    have hk0 : ∀ q : MachineData, q.regs.rsp = s.regs.rsp → q.df = s.df → Kept s q → Kraken.X64.SysV.SavedRegs s q → q.regs.rdi = s.regs.rdi →
      q.regs.rsi = s.regs.rsi → q.regs.rdx = s.regs.rdx → q.regs.rcx = s.regs.rcx → q.regs.r8 = s.regs.r8 → BP W x t q := hbp
    xstep 2
    ·
      rename_i h5'
      xrun hk stops ["wm_iota__go"]
      refine hgoP _ _ ?_ ?_ ?_ ?_ ?_
      · exact hk0 _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl
      · rfl
      rotate_left
      · rfl
      · exact fun m hm => by rw [← hmemE]; exact hm
      refine wi_other (headK_noctor hfnI hv hfH fun cvj nP nF ind he => ?_)
      subst he
      have h1 : ConLecheX86.Prove.Store.fld (x.x.env.ews.getD (ConLecheX86.F2.Prove.Env.nw x.x.img.us cj) 0#64) 0 8 = 5 := hcrc.kind
      rw [h1] at h5'; exact absurd h5' (by decide)
    rename_i h5'
    obtain ⟨cvj, nP, nF, ind, hc⟩ := hctor h5'
    xstep 2
    ·
      rename_i hsu
      xcut (.succ h cj usj cvj nP nF ind)
      · exact ⟨h0, hk0 _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hc, hname.1 hsu, hdx, hRD,
          by show _ = some s.regs.r10.toBitVec.toNat; rw [hax]; exact hnaI⟩
      · show _ ⊨ EMem W x R ra s.regs.rsp.toBitVec
        rw [← hmemE]; exact hm
      · exact meas_succ
    ·
      rename_i hne
      have hs1 : ¬ Succ1 x.fe cj i := fun e => by rw [hname.2 e.1] at hne; simp at hne
      xrun hk stops ["wm_iota__ask0"]
      refine hask hc hs1 _ _ ?_ ?_ ?_ ?_ ?_ ?_
      · exact hk0 _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl
      · rfl
      · rfl
      · exact hRD
      · rfl
      · exact fun m hm => by rw [← hmemE]; exact hm
  ·
    rename_i h5 h4 _
    rw [hdx] at h5 h4
    xcut (.go .prep)
    · exact hgo .prep _ (hbp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl) rfl trivial
        (wi_other (hk_other (hfn.trans (F5.Spine.appFnS_other hv (not_app_of_tag hok hv h5))) hv (not_const_of_tag hok hv h4)))
    · rw [emem_open]
      simp only [KCells, StoreCells2]
      rw [← hB15, ← hS14, henvE, hES]
      xsep hm
    · exact meas_go'

set_option maxHeartbeats 16000000 in
/-- `wm_iota__succ`: `Nat.succ` at the head: of one argument, and with levels? -/
theorem r_succ {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : A W) (R : SepProp) (ra : Int64) (t : MachineData)
    (h cj usj : Handle) (cvj : CValH) (nP nF : Nat) (ind : Handle) :
    (cuts W K n x R ra t).Region ((wmIotaC W K n).Outcome 0 x R ra t) (.succ h cj usj cvj nP nF ind) := by
  xenter hk
  obtain ⟨h0, hp, hc, hs1, h9, hax, hna⟩ := hpre
  have hok := h0.hrep.1
  have hB15 : s.regs.r15.toBitVec = x.B := (congrArg _ hp.hsaved.2.2.2.2.2).trans h0.h15
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := hB15 ▸ h0.hacc.1.2.1
  have hv := hc.vw
  have hcj32 : cj < 2 ^ 32 := (M2c.CtorView.viewE_const hok hv).2.1
  obtain ⟨l, hl⟩ := const_ls hok.wf hv
  obtain ⟨hus4, hL32, hlu⟩ := ls_facts2 hok hl
  have hus32 : usj < 2 ^ 32 := (handle_bounds hok.wf (ConLecheX86.Link.node?_of_viewLs hl)).2
  obtain ⟨-, husu⟩ := const_units hok hv hcj32 hus32
  have hfend := (live_facts2 hok hv).2.2.2.1
  have hcu : 4 ≤ (Node.e (NodeE.const cj usj)).units := by simp [Node.units, Node.small, Node.words]
  have hb3 : s.regs.r9.toBitVec.toNat + 3 < x.x.img.us.length := by rw [h9]; omega
  have hRD3 : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.r9.toBitVec.toNat + 3) 0#32)).toNat = usj := by rw [h9, husu]; exact unit_val' rfl hus32
  have hb5 : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.r9.toBitVec.toNat + 3) 0#32)).toNat + 2 < x.x.img.us.length := by rw [hRD3]; omega
  have hLU : x.x.img.us.getD ((BitVec.setWidth 64 (x.x.img.us.getD (s.regs.r9.toBitVec.toNat + 3) 0#32)).toNat + 2) 0#32 = BitVec.ofNat 32 l.length := by
    rw [hRD3]; exact hlu
  have hlen : x.σ.store.lsLen? usj = some l.length := by unfold Store.lsLen?; rw [hl]; rfl
  have hnA := numA_of hna
  have hbp := fun s' => BP.keep W (x := x) (t := t) (s := s) (s' := s') hp
  have hmemE : EMem W x R ra s.regs.rsp.toBitVec = EMem W x R ra s.regs.rsp.toBitVec := rfl
  conv at hmemE =>
    lhs
    rw [emem_open]
    simp only [KCells, StoreCells2]
    rw [← hB15]
  rw [emem_open]
  simp only [KCells, StoreCells2]
  rw [← hB15]
  xrun hk stops ["wm_iota__ask0"]
  ·
    rename_i hne
    have hi1 : ¬ Succ1 x.fe cj (numA x.σ.store x.a.m) := fun e => by
      have h1 : s.regs.r10.toBitVec.toNat = 1 := hnA.symm.trans e.2
      have : s.regs.r10.toBitVec = 1#64 := BitVec.eq_of_toNat_eq (h1.trans rfl)
      rw [this] at hne; simp at hne
    xcut (.ask0 h cj usj cvj nP nF ind)
    · exact ⟨h0, hbp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hc, hi1, h9, hax, hna⟩
    · show _ ⊨ EMem W x R ra s.regs.rsp.toBitVec
      rw [← hmemE]; exact hm
  ·
    have h1 : s.regs.r10.toBitVec = 1#64 := by assumption
    have hl0 : x.x.img.us.getD ((BitVec.setWidth 64 (x.x.img.us.getD (s.regs.r9.toBitVec.toNat + 3) 0#32)).toNat + 2) 0#32 = 0#32 := by assumption
    have hS1 : Succ1 x.fe cj (numA x.σ.store x.a.m) := ⟨hs1, by rw [hnA, h1]; rfl⟩
    rw [hLU] at hl0
    have hL0 : l.length = 0 := lvl_eq0' rfl hL32 hl0
    xcut (.go .prep)
    · exact ⟨h0, hbp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, rfl, trivial, wi_succ0 hc.headK hS1 (by rw [hlen, hL0])⟩
    · show _ ⊨ EMem W x R ra s.regs.rsp.toBitVec
      rw [← hmemE]; exact hm
  ·
    have h1 : s.regs.r10.toBitVec = 1#64 := by assumption
    have hl0 : (x.x.img.us.getD ((BitVec.setWidth 64 (x.x.img.us.getD (s.regs.r9.toBitVec.toNat + 3) 0#32)).toNat + 2) 0#32 == 0#32) = false := by assumption
    have hS1 : Succ1 x.fe cj (numA x.σ.store x.a.m) := ⟨hs1, by rw [hnA, h1]; rfl⟩
    rw [hLU] at hl0
    have hL0 : l.length ≠ 0 := fun e => by rw [e] at hl0; simp at hl0
    xcut (.go .slow)
    · exact ⟨h0, hbp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, rfl, trivial,
        wi_succL hc.headK hS1 (by rw [hlen]; exact fun e => hL0 (Option.some.inj e))⟩
    · show _ ⊨ EMem W x R ra s.regs.rsp.toBitVec
      rw [← hmemE]; exact hm

end Regions

end ConLecheX86.F2.Prove.F7.WmIota
