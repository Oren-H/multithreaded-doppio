import ConLecheX86.F2.Prove.Head.ProjCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig LiveE resOH resH KnotWords cStackSlack fuelTop)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head.Pj

theorem slack_eq : cStackSlack = 331776 := rfl

variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH) (C : EnvV → Bool → KnotH → WmFns)

set_option maxHeartbeats 1600000 in
theorem r_lvl {k : Nat} (hk : XInfixAt WmCode.code_wm_proj k) (np n mb : Nat) (y : KArgs (KView.withEnv W) PjA) (R : SepProp) (ra : Int64)
    (t : MachineData) (σ : RState) (x : KImg (KView.withEnv W)) (φ : Nat) (cur : Handle) :
    (pcuts L W K C np n mb y R ra t).Region ((wmProjC L W K C np n mb).Outcome 0 y R ra t) (.lvl σ x φ cur) := by
  xenter hk
  obtain ⟨hF, hdx, ⟨f, a, hv⟩, h, v, hf, hh, hna, h0, hS⟩ := hpre
  have hB : y.B = s.regs.r15.toBitVec := by rw [hF.r15, hF.h15]
  have hok := hS.rep.1
  obtain ⟨-, hfld, -, hend, h32⟩ := F5.HLB.live_facts2 hok hv
  have hu := Spine.units3 (.e (.app f a))
  have hrd : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hB ▸ hS.acc.1.2.1
  have hix : s.regs.rdx.toBitVec.toNat + 2 < x.img.us.length := by rw [hdx]; lia
  obtain ⟨hlt, -, hlf, -⟩ := Spine.app_kids hok.wf hv
  have hFf : x.img.us.getD (cur + 1) 0#32 = BitVec.ofNat 32 f := hfld.1
  have hf32 := Spine.live32 hok.wf hlf
  obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.mp hlf
  obtain ⟨-, -, -, hendf, -⟩ := F5.HLB.live_facts2 hok hvf
  have huf := Spine.units3 (.e vf)
  have htag := Spine.tag8F2 hok hvf
  have hrdx : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat = f := by
    rw [hdx, hFf]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
  have hix2 : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat < x.img.us.length := by rw [hrdx]; lia
  have hf' : Red.appFnS σ.store f = some h := by rw [← hf, Red.appFnS.eq_def σ.store cur, hv]; simp only [hlt, ite_true]
  simp only [PjMem]
  rw [Spine.KCells_eq, hB]
  xrun hk
  · rename_i h5
    rw [hrdx, htag] at h5
    obtain ⟨f', a', rfl⟩ := Spine.tag_app8 h5
    xcut (.lvl σ x φ f)
    · exact ⟨⟨hF.rsp, hF.df, hF.kept, hF.r14, hF.r15, hF.h14, hF.h15, hF.al, hF.area, hF.lo, hF.lim, hF.top, hF.m, hF.rbx, hF.rbp, hF.r12, hF.r13, hF.live, hF.sn⟩,
        hrdx, ⟨f', a', hvf⟩, h, v, hf', hh, hna, h0, hS⟩
    · simp only [PjMem]; rw [Spine.KCells_eq, hB]; xsep hm
    · exact Nat.add_lt_add_left hlt _
  · rename_i h5
    rw [hrdx, htag] at h5
    have hfh : f = h := by
      rw [Red.appFnS.eq_def σ.store f, hvf] at hf'
      cases vf <;> first | exact Option.some.inj hf' | exact absurd rfl (Spine.tag_not_app8 h5 _ _)
    subst hfh
    xcut (.lvh σ x φ f)
    · exact ⟨⟨hF.rsp, hF.df, hF.kept, hF.r14, hF.r15, hF.h14, hF.h15, hF.al, hF.area, hF.lo, hF.lim, hF.top, hF.m, hF.rbx, hF.rbp, hF.r12, hF.r13, hF.live, hF.sn⟩,
        hrdx, v, hh, h0, hS⟩
    · simp only [PjMem]; rw [Spine.KCells_eq, hB]; xsep hm
    · exact Nat.lt_of_lt_of_le (by decide : 5 < 2 ^ 32) (Nat.le_add_right _ _)

variable {W} in
/-- What a call from the frame needs, and the frame's own cells. -/
theorem PjFr.stk {m : Nat} {y : KArgs (KView.withEnv W) PjA} {t s : MachineData} (h : PjFr W m y t s) :
    s.regs.r14.toBitVec = y.S ∧ s.regs.r15.toBitVec = y.B ∧ t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧
      s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
      y.lo.toNat + cStackSlack ≤ s.regs.rsp.toBitVec.toNat + 40 ∧ StackArea y.lo (s.regs.rsp.toBitVec - 8#64) ∧
      StackAt 40 (s.regs.rsp.toBitVec + 40#64) := by
  have h1 := h.lo; have h2 := h.lim; have h3 := h.al
  rw [slack_eq] at h1 ⊢
  have hb := Spine.t_of_s h.rsp
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by rw [h.rsp]; exact Spine.sub40_toNat (by lia)
  refine ⟨by rw [h.r14]; exact h.h14, by rw [h.r15]; exact h.h15, hb, by lia, by lia, by lia, ?_, by rw [← hb]; exact h.area.guard (by lia)⟩
  have := h.area.below (n := 48) (by lia)
  rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by rw [h.rsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this

set_option maxHeartbeats 1600000 in
theorem r_ret {k : Nat} (hk : XInfixAt WmCode.code_wm_proj k) (np n mb : Nat) (y : KArgs (KView.withEnv W) PjA) (R : SepProp) (ra : Int64)
    (t : MachineData) (σ : RState) (x : KImg (KView.withEnv W)) (φ : Nat) (v : Option Handle) :
    (pcuts L W K C np n mb y R ra t).Region ((wmProjC L W K C np n mb).Outcome 0 y R ra t) (.ret σ x φ v) := by
  xenter hk
  obtain ⟨hF, hres, hS⟩ := hpre
  obtain ⟨h14, h15, hb, hsn, hal, hlo, harea, hsr, hsw⟩ := hF.stk
  rw [show s.regs.rsp.toBitVec + 40#64 - BitVec.ofNat 64 40 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hsw
  simp only [PjMem]
  rw [Spine.frame_rel hb, ← hF.rsp]
  simp only [Spine.FrameS]
  xrun hk
  xend
  refine rmC.out_ret _ v σ x φ ?_ hF.df ⟨rfl, rfl, rfl, rfl, hF.r14, hF.r15⟩ hF.kept
    ⟨hS.eq, ?_, hS.rep, hS.geom, hS.ext, hS.fuel, hS.pads⟩ ?_
  · show _ = t.regs.rsp.toBitVec + 8#64
    rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · exact hres
  · rw [hb]
    refine Spine.ret_mem_b (ra := ra.toBitVec) (v1 := t.regs.rbx.toBitVec) (v2 := t.regs.rbp.toBitVec)
      (v3 := t.regs.r12.toBitVec) (v4 := t.regs.r13.toBitVec)
      (A := KCells (KView.withEnv W) y.S y.B x) (B := KnotWords y.S y.lim φ y.e)
      (C := ({ regs := PjA.regs, res := resOH, need := np } : KSig PjA (Option Handle)).xcells y.a)
      (by rw [← hb]; rw [slack_eq] at hlo; lia) (by have := t.regs.rsp.toBitVec.isLt; lia)
      (SepProp.Satisfies.mono ?_ hm)
    xent

variable {W} in
/-- The frame's facts at a state that kept the registers. -/
theorem PjFr.same {m : Nat} {y : KArgs (KView.withEnv W) PjA} {t s s' : MachineData} (h : PjFr W m y t s) (e1 : s'.regs.rsp = s.regs.rsp)
    (e2 : s'.df = false) (e3 : Kept t s') (e4 : s'.regs.r14 = s.regs.r14) (e5 : s'.regs.r15 = s.regs.r15) (e6 : s'.regs.rbx = s.regs.rbx)
    (e7 : s'.regs.rbp = s.regs.rbp) (e8 : s'.regs.r12 = s.regs.r12) (e9 : s'.regs.r13 = s.regs.r13) : PjFr W m y t s' where
  rsp := by rw [e1]; exact h.rsp
  df := e2
  kept := e3
  r14 := e4.trans h.r14
  r15 := e5.trans h.r15
  h14 := h.h14
  h15 := h.h15
  al := h.al
  area := h.area
  lo := h.lo
  lim := h.lim
  top := h.top
  m := h.m
  rbx := by rw [e6]; exact h.rbx
  rbp := by rw [e7]; exact h.rbp
  r12 := by rw [e8]; exact h.r12
  r13 := by rw [e9]; exact h.r13
  live := h.live
  sn := h.sn

variable {L W K C} in
/-- The state behind a callee's answer. -/
theorem PjSt.next {n : Nat} {y : KArgs (KView.withEnv W) PjA} {σ σ' : RState} {x x' : KImg (KView.withEnv W)} {φ φ' : Nat}
    {rest rest' : RM (Option Handle)} (h : PjSt L W K C n y σ x φ rest) (he : rest σ = rest' σ') (hr : KRep (KView.withEnv W) y.fe x' σ')
    (hg : KGeom (KView.withEnv W) x x') (hx : σ.store.Ext σ'.store) (hf : φ' ≤ φ) (hp : KPadsKept σ.store σ'.store x.img x'.img) :
    PjSt L W K C n y σ' x' φ' rest' where
  eq := h.eq.trans he
  rep := hr
  geom := h.geom.trans hg
  ext := h.ext.trans hx
  fuel := Nat.le_trans hf h.fuel
  pads := KPadsKept.trans h.ext hx h.pads hp
  acc := h.acc.of_geom hg

set_option maxHeartbeats 1600000 in
theorem r_field {k : Nat} (hk : XInfixAt WmCode.code_wm_proj k) (np n mb : Nat) (y : KArgs (KView.withEnv W) PjA) (R : SepProp) (ra : Int64)
    (t : MachineData) (hrp : (rpC (KView.withEnv W) K mb).Meets 0 (Kraken.Labels.label! "reduce_proj"))
    (σ : RState) (x : KImg (KView.withEnv W)) (φ : Nat) (v : Handle) :
    (pcuts L W K C np n mb y R ra t).Region ((wmProjC L W K C np n mb).Outcome 0 y R ra t) (.field σ x φ v) := by
  xenter hk
  obtain ⟨hF, hax, hv, hS⟩ := hpre
  obtain ⟨h14, h15, hb, hsn, hal, hlo, harea, hsr, hsw⟩ := hF.stk
  have hφ := hS.fuel
  have hφm := hF.m
  have hφt := hF.top
  simp only [PjMem]
  rw [← hF.rsp]
  xrun hk
  wcallK2 hrp with (⟨y.S, y.B, y.fe, x, σ, φ, y.e, y.lo, y.lim, ⟨y.a.sn, y.a.i, v, y.a.d⟩⟩ :
    KArgs (KView.withEnv W) ConLecheX86.Prove.F7.RPArgs) (frame := F1)
  case hmem => simp only [KAt]; xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs =>
    refine ⟨hF.rbp, hF.r12, hax, hF.r13, ?_, hv⟩
    obtain ⟨nm, hnm⟩ := Option.isSome_iff_exists.1 hF.sn
    rw [ConLecheX86.Link.decodeN_ext hS.ext hnm]; rfl
  case hrep => exact hS.rep
  case hn => show φ ≤ mb; lia
  case htop => show φ ≤ fuelTop; lia
  case hlo => exact hF.lo
  case hneed => show y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; rw [slack_eq] at hlo; lia
  case hacc => exact hS.acc
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => exact hF.df
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of _ hg' hF.r14 hF.r15 hF.kept (Spine.end_any hm' (by xent))))
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hpad1
    simp only [KAt]
    xrun hk
    xcut (.ret σ1 x1 φ1 v1)
    · exact ⟨hF.same rfl rfl hF.kept rfl rfl rfl rfl rfl rfl, hres1, hS.next hm1 hrep1 hgeo1 hext1 hφ1 hpad1⟩
    · simp only [PjMem]; rw [← hF.rsp]; xsep hm

set_option maxHeartbeats 1600000 in
theorem r_old {k : Nat} (hk : XInfixAt WmCode.code_wm_proj k) (np n mb : Nat) (hmn : mb ≤ n) (y : KArgs (KView.withEnv W) PjA) (R : SepProp) (ra : Int64)
    (t : MachineData) (hw : (whnfC (KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "whnf"))
    (σ : RState) (x : KImg (KView.withEnv W)) (φ : Nat) :
    (pcuts L W K C np n mb y R ra t).Region ((wmProjC L W K C np n mb).Outcome 0 y R ra t) (.old σ x φ) := by
  xenter hk
  obtain ⟨hF, hS⟩ := hpre
  obtain ⟨h14, h15, hb, hsn, hal, hlo, harea, hsr, hsw⟩ := hF.stk
  have hφ := hS.fuel
  have hφm := hF.m
  have hφt := hF.top
  have hl := hF.live.ext hS.ext
  have h32 := Spine.live32 hS.rep.1.wf hl
  simp only [PjMem]
  rw [← hF.rsp]
  xrun hk
  wcallK2 hw with (⟨y.S, y.B, y.fe, x, σ, φ, y.e, y.lo, y.lim, ⟨y.a.pe, y.a.d⟩⟩ :
    KArgs (KView.withEnv W) ConLecheX86.Prove.F7.HD) (frame := F1)
  case hmem => simp only [KAt]; xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨Spine.zext32 hF.rbx h32, hF.r13, hl⟩
  case hrep => exact hS.rep
  case hn => show φ ≤ n; lia
  case htop => show φ ≤ fuelTop; lia
  case hlo => exact hF.lo
  case hneed => show y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; rw [slack_eq] at hlo; lia
  case hacc => exact hS.acc
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => exact hF.df
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of _ hg' hF.r14 hF.r15 hF.kept (Spine.end_any hm' (by xent))))
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hpad1
    simp only [KAt]
    xrun hk
    xcut (.field σ1 x1 φ1 v1)
    · exact ⟨hF.same rfl rfl hF.kept rfl rfl rfl rfl rfl rfl, Spine.zext32 hres1.1 (Spine.live32 hrep1.1.wf hres1.2), hres1.2,
        hS.next (old_run hm1) hrep1 hgeo1 hext1 hφ1 hpad1⟩
    · simp only [PjMem]; rw [← hF.rsp]; xsep hm

end ConLecheX86.F2.Prove.Head.Pj
