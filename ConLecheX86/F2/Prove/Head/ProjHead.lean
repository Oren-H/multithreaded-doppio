import ConLecheX86.F2.Prove.Head.ProjWalk

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig LiveE resOH resH KnotWords cStackSlack fuelTop)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head.Pj

variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH) (C : EnvV → Bool → KnotH → WmFns)

omit [XHost] in
/-- A nonzero answer in `rax` is a handle. -/
theorem res_some {v : Option Handle} {σ : RState} {s : MachineData} (h : resOH v σ s) (hz : (s.regs.rax.toBitVec == 0#64) = false) :
    ∃ w, v = some w := by
  cases v with
  | none => exact absurd (BitVec.eq_of_toNat_eq (h.trans rfl) : s.regs.rax.toBitVec = 0#64) (by simpa using hz)
  | some w => exact ⟨w, rfl⟩

omit [XHost] in
theorem live_ne0 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hl : LiveE st h) : h ≠ 0 := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hl
  have h3 := (F5.HLB.live_facts2 hok he).2.2.1
  omega

omit [XHost] in
theorem live_dec {st : Store} (hwf : st.WF) {h : Handle} (hl : LiveE st h) : (st.decodeE h).isSome := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hl
  exact ConLecheX86.Link.decodeE_isSome_of_view hwf he

omit [XHost] in
theorem res_none {v : Option Handle} {σ : RState} {s : MachineData} {img : StoreImg2} (hok : StoreImgOK2 σ.store img) (h : resOH v σ s)
    (hz : s.regs.rax.toBitVec = 0#64) : v = none := by
  cases v with
  | none => rfl
  | some w =>
    obtain ⟨h1, h2⟩ := h
    rw [hz] at h1
    exact absurd h1.symm (live_ne0 hok h2)

omit [XHost] in
/-- The answer of `wm_run`, read by `testl %eax, %eax`. -/
theorem run_none {r : Option (Handle × Bool)} {σ : RState} {s : MachineData} {img : StoreImg2} (hok : StoreImgOK2 σ.store img) (h : resRun r σ s)
    (hz : BitVec.setWidth 32 s.regs.rax.toBitVec = 0#32) : r = none := by
  cases r with
  | none => rfl
  | some w =>
    obtain ⟨w, f⟩ := w
    obtain ⟨h1, -, h2⟩ := h
    have h32 := Spine.live32 hok.wf h2
    have h3 := congrArg BitVec.toNat hz
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, h1] at h3
    exact absurd (by omega) (live_ne0 hok h2)

omit [XHost] in
theorem run_some {r : Option (Handle × Bool)} {σ : RState} {s : MachineData} (h : resRun r σ s)
    (hz : (BitVec.setWidth 32 s.regs.rax.toBitVec == 0#32) = false) : ∃ w f, r = some (w, f) := by
  cases r with
  | none =>
    have h0 : s.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (Eq.trans h rfl)
    rw [h0] at hz; exact absurd hz (by decide)
  | some w => exact ⟨w.1, w.2, rfl⟩

set_option maxHeartbeats 1600000 in
theorem r_lvh {k : Nat} (hk : XInfixAt WmCode.code_wm_proj k) (np n mb npl : Nat) (hnpl : npl + 48 ≤ cStackSlack) (hKv : KvLaw W)
    (y : KArgs (KView.withEnv W) PjA) (R : SepProp) (ra : Int64) (t : MachineData)
    (hpl : (ConLecheX86.Hand.Prove.F7.ProjLazy.plC W K L npl mb).Meets 0 (Kraken.Labels.label! "proj_lazy"))
    (hlr : ∀ fe e k, (C fe e k).lr = ConLecheX86.F2.Prove.F7.InstLr.lrH fe)
    (σ : RState) (x : KImg (KView.withEnv W)) (φ : Nat) (h : Handle) :
    (pcuts L W K C np n mb y R ra t).Region ((wmProjC L W K C np n mb).Outcome 0 y R ra t) (.lvh σ x φ h) := by
  xenter hk
  obtain ⟨hF, hdx, v, hv, h0, hS⟩ := hpre
  obtain ⟨h14, h15, hb, hsn, hal, hlo, harea, hsr, hsw⟩ := hF.stk
  have hφ := hS.fuel
  have hφm := hF.m
  have hφt := hF.top
  have hok := hS.rep.1
  obtain ⟨-, -, -, hend, h32⟩ := F5.HLB.live_facts2 hok hv
  have hu := Spine.units3 (.e v)
  have hrd : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := h15 ▸ hS.acc.1.2.1
  have hix : s.regs.rdx.toBitVec.toNat < x.img.us.length := by rw [hdx]; omega
  have htag := Spine.tag8F2 hok hv
  have hl := hF.live.ext hS.ext
  have hpe32 := Spine.live32 hok.wf hl
  simp only [PjMem]
  rw [Spine.KCells_eq, ← h15, ← hF.rsp]
  xstep 3
  case ht =>
    rename_i h4
    rw [hdx, htag] at h4
    xcut (.run σ x φ)
    · exact ⟨hF.same rfl hF.df hF.kept rfl rfl rfl rfl rfl rfl, h0,
        hS.next (congrFun (lv_go (Spine.tag_not_const8 h4)) σ) hS.rep (KGeom.refl _) (Store.Ext.refl _) (Nat.le_refl _) (KPadsKept.of_eq _ _ _)⟩
    · simp only [PjMem]; rw [Spine.KCells_eq, ← h15, ← hF.rsp]; xsep hm
  rename_i h4
  rw [hdx, htag] at h4
  obtain ⟨nn, us, rfl⟩ := Spine.tag_const8 h4
  rw [Spine.units_const] at hend
  have hix7 : s.regs.rdx.toBitVec.toNat + 7 < x.img.us.length := by rw [hdx]; omega
  obtain ⟨hcv, -⟩ := hKv hS.rep.2.2.2.2 h ⟨nn, us, ConLecheX86.Link.node?_of_viewE hv⟩
  rw [ConLecheX86.Prove.Kept.dec32_def, ConLecheX86.F2.Prove.Kept.cvalRead] at hcv
  xstep 2
  case ht =>
    rename_i h7
    rw [hdx] at h7
    have h7' : (x.img.us.getD (h + 7) 0#32).toNat ≠ 0 := by
      intro h0'
      rw [show x.img.us.getD (h + 7) 0#32 = 0#32 from BitVec.eq_of_toNat_eq h0'] at h7
      exact absurd h7 (by decide)
    rw [ite_eq_right h7'] at hcv
    xcut (.run σ x φ)
    · exact ⟨hF.same rfl hF.df hF.kept rfl rfl rfl rfl rfl rfl, h0,
        hS.next (lv_kept hcv) hS.rep (KGeom.refl _) (Store.Ext.refl _) (Nat.le_refl _) (KPadsKept.of_eq _ _ _)⟩
    · simp only [PjMem]; rw [Spine.KCells_eq, ← h15, ← hF.rsp]; xsep hm
  rename_i h7
  rw [hdx] at h7
  rw [h7, ite_eq_left (by rfl)] at hcv
  rw [slack_eq] at hnpl hlo
  xrun hk
  wcallK2 hpl with (⟨y.S, y.B, y.fe, x, σ, φ, y.e, y.lo, y.lim, ⟨y.a.pe, y.a.sn, y.a.i, y.a.d⟩⟩ :
    KArgs (KView.withEnv W) ConLecheX86.Hand.Prove.F7.ProjLazy.PL) (frame := F1)
  case hmem => simp only [KAt]; rw [Spine.KCells_eq, ← h15]; xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs =>
    refine ⟨Spine.zext32 hF.rbx hpe32, hF.rbp, hF.r12, hF.r13, ?_, hl, h0⟩
    obtain ⟨nm, hnm⟩ := Option.isSome_iff_exists.1 hF.sn
    rw [ConLecheX86.Link.decodeN_ext hS.ext hnm]; rfl
  case hrep => exact hS.rep
  case hn => show φ ≤ mb; omega
  case htop => show φ ≤ fuelTop; omega
  case hlo => exact hF.lo
  case hneed => show y.lo.toNat + npl + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hS.acc
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hF.df
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of _ hg' hF.r14 hF.r15 hF.kept (Spine.end_any hm' (by xent))))
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hpad1
    dsimp only at hm1 hrep1 hgeo1 hext1 hφ1 hpad1
    have hS1 := hS.next (lv_lazy (P := pP W K C n y) hcv (by show ConLecheX86.Hand.Model.ProjLazy.projLazyOHF2 L (C y.fe y.e (K y.fe n y.e)).lr y.fe y.e y.a.sn y.a.i y.a.pe σ = _; rw [hlr]; exact hm1)) hrep1 hgeo1 hext1 hφ1 hpad1
    simp only [KAt]
    xrun hk
    · rename_i hz
      obtain ⟨w, rfl⟩ := res_some hres1 hz
      xcut (.ret σ1 x1 φ1 (some w))
      · exact ⟨hF.same rfl rfl hF.kept rfl rfl rfl rfl rfl rfl, hres1, hS1⟩
      · simp only [PjMem]; rw [← hF.rsp]; xsep hm
    · rename_i hz
      obtain rfl := res_none hrep1.1 hres1 hz
      xcut (.run σ1 x1 φ1)
      · refine ⟨hF.same rfl rfl hF.kept rfl rfl rfl rfl rfl rfl, ?_, hS1⟩
        obtain ⟨X, hX⟩ := Option.isSome_iff_exists.1 (live_dec hok.wf hl)
        rw [lbr_ext hext1 hX]; exact h0
      · simp only [PjMem]; rw [← hF.rsp]; xsep hm

end ConLecheX86.F2.Prove.Head.Pj
