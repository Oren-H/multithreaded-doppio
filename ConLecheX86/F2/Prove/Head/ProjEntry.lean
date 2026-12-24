import ConLecheX86.F2.Prove.Head.ProjHead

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
theorem res32_some {v : Option Handle} {σ : RState} {s : MachineData} (h : resOH v σ s) (hz : (BitVec.setWidth 32 s.regs.rax.toBitVec == 0#32) = false) :
    ∃ w, v = some w := by
  cases v with
  | none =>
    have h0 : s.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (Eq.trans h rfl)
    rw [h0] at hz; exact absurd hz (by decide)
  | some w => exact ⟨w, rfl⟩

omit [XHost] in
theorem res32_none {v : Option Handle} {σ : RState} {s : MachineData} {img : StoreImg2} (hok : StoreImgOK2 σ.store img) (h : resOH v σ s)
    (hz : BitVec.setWidth 32 s.regs.rax.toBitVec = 0#32) : v = none := by
  cases v with
  | none => rfl
  | some w =>
    obtain ⟨h1, h2⟩ := h
    have h32 := Spine.live32 hok.wf h2
    have h3 := congrArg BitVec.toNat hz
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, h1] at h3
    exact absurd (by lia) (live_ne0 hok h2)

omit [XHost] in
theorem tag_proj {v : NodeE} (h : BitVec.ofNat 32 (tagOf (.e v)) = 11#32) : ∃ s j e, v = .proj s j e := by
  cases v <;> first | exact ⟨_, _, _, rfl⟩ | exact absurd h (ne_of_beq_false rfl)

omit [XHost] in
theorem tag_not_proj {v : NodeE} (h : (BitVec.ofNat 32 (tagOf (.e v)) == 11#32) = false) : ∀ s j e, v ≠ .proj s j e := by
  rintro s j e rfl; exact absurd (h.symm.trans rfl) Bool.false_ne_true

set_option maxHeartbeats 3200000 in
theorem r_entry {k : Nat} (hk : XInfixAt WmCode.code_wm_proj k) (np n mb ng : Nat) (hng : ng + 48 ≤ cStackSlack)
    (y : KArgs (KView.withEnv W) PjA) (R : SepProp) (ra : Int64) (t : MachineData)
    (hget : (Whnf.getC (KView.withEnv W) (fun fe e => probeU fe e .whnf) ng).Meets 0 (Kraken.Labels.label! "kr_x_get")) :
    (pcuts L W K C np n mb y R ra t).Region ((wmProjC L W K C np n mb).Outcome 0 y R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hsn, hlive⟩, hrep, hφn, hφt, hlim, -⟩,
    ⟨hacc, -, harea⟩⟩ := hpre
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  rw [← h14]
  xrun hk
  case ht =>
    xend
    exact rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept (Spine.end_any hm (by xent))
  rename_i hg
  have hge : y.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
    rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, Nat.not_lt] at hg; exact hg
  rw [slack_eq] at hlim hng
  have h40 : y.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by lia
  rw [memRegion_split_below (n := 40) h40]
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by lia)
  have hsub : (s.regs.rsp.toBitVec - 40#64).toNat = s.regs.rsp.toBitVec.toNat - 40 := Spine.sub40_toNat (by lia)
  xstep 11
  obtain ⟨vp, hvp⟩ := Option.isSome_iff_exists.mp hlive
  have hpe32 := Spine.live32 hrep.1.wf hlive
  have hsn32 := ConLecheX86.F2.Prove.F1.Apply.lt32_of_decodeN hrep.1 hsn
  have hrt : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
  have hF : ∀ s' : MachineData, s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 40#64 → s'.df = false → Kept t s' →
      s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 →
      s'.regs.rbx.toBitVec = BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) →
      s'.regs.rbp.toBitVec = BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) →
      s'.regs.r12.toBitVec = s.regs.rdx.toBitVec → s'.regs.r13.toBitVec = s.regs.rcx.toBitVec → PjFr W mb y t s' :=
    fun s' e1 e2 e3 e4 e5 e6 e7 e8 e9 => {
      rsp := by rw [e1, hrt]
      df := e2
      kept := e3
      r14 := e4.trans hsaved.2.2.2.2.1
      r15 := e5.trans hsaved.2.2.2.2.2
      h14 := by rw [← hsaved.2.2.2.2.1]; exact h14
      h15 := by rw [← hsaved.2.2.2.2.2]; exact h15
      al := by rw [hrt]; exact hal
      area := by rw [hrt]; exact harea
      lo := by rw [slack_eq]; exact hlim
      lim := by rw [hrt]; exact hge
      top := hφt
      m := hφn
      rbx := by rw [e6]; exact Spine.zext32 hdi hpe32
      rbp := by rw [e7]; exact Spine.zext32 hsi hsn32
      r12 := by rw [e8]; exact hdx
      r13 := by rw [e9]; exact hcx
      live := hlive
      sn := hsn }
  have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 40#64 - 8#64) := by
    have := harea.below (n := 48) (by lia)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 40#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  wcallK2 hget with (⟨y.S, y.B, y.fe, y.x, y.σ, y.φ, y.e, y.lo, y.lim, y.a.pe⟩ : KArgs (KView.withEnv W) Handle) (frame := F1)
  case hmem => simp only [KAt, Spine.knotWords_unf]; rw [← h14, hsub]; xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨hdi, rfl, hlive⟩
  case hrep => exact hrep
  case hn => show y.φ ≤ fuelTop; lia
  case htop => show y.φ ≤ fuelTop; lia
  case hlo => show y.lo.toNat + cStackSlack ≤ y.lim.toNat; rw [slack_eq]; exact hlim
  case hneed => show y.lo.toNat + ng + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat; lia
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact harea8
  case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; lia
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of _ hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept (Spine.end_any hm' (by xent))))
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hpad1
    dsimp only at hm1 hrep1 hgeo1 hext1 hφ1 hpad1
    have h0S : PjSt L W K C n y y.σ y.x y.φ (wmProjHF2 L (pP W K C n y) y.a.pe y.a.sn y.a.i) :=
      ⟨rfl, hrep, KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, KPadsKept.of_eq _ _ _, hacc⟩
    have hmem' : ∀ m : DataMem, m ⊨ KCells (KView.withEnv W) y.S y.B x1 ∗ KnotWords y.S y.lim φ1 y.e ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat) ∗ ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
          ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
          ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗ ((s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.r13.toBitVec) ∗
          memRegion (s.regs.rsp.toBitVec - 40#64) 8) ∗ R → m ⊨ PjMem W y R ra t x1 φ1 := by
      intro m hm
      simp only [PjMem, Spine.FrameCells]
      rw [hrt, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1]
      xsep hm
    simp only [KAt]
    xstep 2
    case ht =>
      rename_i hz
      obtain ⟨w, rfl⟩ := res32_some hres1 hz
      xcut (.field σ1 x1 φ1 w)
      · exact ⟨hF _ rfl rfl hkept rfl rfl rfl rfl rfl rfl, Spine.zext32 hres1.1 (Spine.live32 hrep1.1.wf hres1.2), hres1.2,
          h0S.next (pj_hit hm1) hrep1 hgeo1 hext1 hφ1 hpad1⟩
      · refine hmem' _ ?_
        xsep hm
    rename_i hz
    obtain rfl := res32_none hrep1.1 hres1 hz
    have hok1 := hrep1.1
    have hv1 := hext1.viewE? hvp
    have hl1 := hlive.ext hext1
    obtain ⟨-, -, -, hend, -⟩ := F5.HLB.live_facts2 hok1 hv1
    have hu := Spine.units3 (.e vp)
    have hrd : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := h15 ▸ (hacc.of_geom hgeo1).1.2.1
    have hbx : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = y.a.pe := Spine.zext32 hdi hpe32
    have hix : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat < x1.img.us.length := by rw [hbx]; lia
    have htag := Spine.tag32F2 hok1 hv1
    have hrng := rng16 hok1 hv1
    rw [Spine.KCells_eq, ← h15]
    xstep 2
    case ht =>
      rename_i h16
      rw [hbx] at h16
      have hne : σ1.store.lbr y.a.pe ≠ 0 := by
        rw [← hrng]; intro h0'
        rw [show BitVec.setWidth 16 (x1.img.us.getD y.a.pe 0#32 >>> 16) = 0#16 from BitVec.eq_of_toNat_eq h0'] at h16
        exact absurd h16 (by decide)
      xcut (.old σ1 x1 φ1)
      · exact ⟨hF _ rfl rfl hkept rfl rfl rfl rfl rfl rfl, h0S.next (pj_open hm1 hne) hrep1 hgeo1 hext1 hφ1 hpad1⟩
      · refine hmem' _ ?_
        rw [Spine.KCells_eq, ← h15]
        xsep hm
    rename_i h16
    rw [hbx] at h16
    have h0 : σ1.store.lbr y.a.pe = 0 := by rw [← hrng, h16]; rfl
    have htag8 := Spine.tag8F2 hok1 hv1
    have goLvh : (∀ f a, vp ≠ .app f a) → ((∃ n us, vp = .const n us) ∨ ∃ s j e, vp = .proj s j e) →
        PjSt L W K C n y σ1 x1 φ1 (pjLv L (pP W K C n y) y.a.pe y.a.sn y.a.i y.a.pe vp) := fun hna hk' =>
      h0S.next (pj_head hm1 h0 hv1 (Or.inr hk') (by
        rw [Red.appFnS.eq_def, hv1]; cases vp <;> first | rfl | exact absurd rfl (hna _ _)) hv1) hrep1 hgeo1 hext1 hφ1 hpad1
    have goLvl : (∃ f a, vp = .app f a) → (∃ f a, σ1.store.viewE? y.a.pe = some (.app f a)) ∧
        ∃ h v, Red.appFnS σ1.store y.a.pe = some h ∧ σ1.store.viewE? h = some v ∧ (∀ f a, v ≠ .app f a) ∧ σ1.store.lbr y.a.pe = 0 ∧
          PjSt L W K C n y σ1 x1 φ1 (pjLv L (pP W K C n y) y.a.pe y.a.sn y.a.i h v) := by
      rintro ⟨f, a, rfl⟩
      obtain ⟨hd, v, -, h1, h2, h3, -, -⟩ := Spine.head_total hok1.wf y.a.pe hl1 []
      exact ⟨⟨f, a, hv1⟩, hd, v, h1, h2, h3, h0, h0S.next (pj_head hm1 h0 hv1 (Or.inl ⟨f, a, rfl⟩) h1 h2) hrep1 hgeo1 hext1 hφ1 hpad1⟩
    xrun hk
    ·
      rename_i h4 h5 h11
      rw [hbx, htag] at h4 h5 h11
      xcut (.old σ1 x1 φ1)
      · exact ⟨hF _ rfl rfl hkept rfl rfl rfl rfl rfl rfl, h0S.next (pj_other hm1 h0 hv1 (Spine.tag_not_app h5) (Spine.tag_not_const h4) (tag_not_proj h11))
          hrep1 hgeo1 hext1 hφ1 hpad1⟩
      · refine hmem' _ ?_
        rw [Spine.KCells_eq, ← h15]
        xsep hm
    · rename_i ht h8
      rw [hbx, htag] at ht
      rw [hbx, htag8] at h8
      xcut (.lvh σ1 x1 φ1 y.a.pe)
      · exact ⟨hF _ rfl rfl hkept rfl rfl rfl rfl rfl rfl, hbx, vp, hv1, h0, goLvh (Spine.tag_not_app8 h8) (Or.inl (Spine.tag_const ht))⟩
      · refine hmem' _ ?_
        rw [Spine.KCells_eq, ← h15]
        xsep hm
    · rename_i h8
      rw [hbx, htag8] at h8
      xcut (.lvl σ1 x1 φ1 y.a.pe)
      · exact ⟨hF _ rfl rfl hkept rfl rfl rfl rfl rfl rfl, hbx, goLvl (Spine.tag_app8 h8)⟩
      · refine hmem' _ ?_
        rw [Spine.KCells_eq, ← h15]
        xsep hm
      · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hpe32 _) (by decide)
    · rename_i ht h8
      rw [hbx, htag] at ht
      rw [hbx, htag8] at h8
      xcut (.lvh σ1 x1 φ1 y.a.pe)
      · exact ⟨hF _ rfl rfl hkept rfl rfl rfl rfl rfl rfl, hbx, vp, hv1, h0, goLvh (Spine.tag_not_app8 h8) (absurd (Spine.tag_app ht) (fun ⟨f, a, he⟩ => Spine.tag_not_app8 h8 f a he))⟩
      · refine hmem' _ ?_
        rw [Spine.KCells_eq, ← h15]
        xsep hm
    · rename_i h8
      rw [hbx, htag8] at h8
      xcut (.lvl σ1 x1 φ1 y.a.pe)
      · exact ⟨hF _ rfl rfl hkept rfl rfl rfl rfl rfl rfl, hbx, goLvl (Spine.tag_app8 h8)⟩
      · refine hmem' _ ?_
        rw [Spine.KCells_eq, ← h15]
        xsep hm
      · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hpe32 _) (by decide)
    · rename_i ht h8
      rw [hbx, htag] at ht
      rw [hbx, htag8] at h8
      xcut (.lvh σ1 x1 φ1 y.a.pe)
      · exact ⟨hF _ rfl rfl hkept rfl rfl rfl rfl rfl rfl, hbx, vp, hv1, h0, goLvh (Spine.tag_not_app8 h8) (Or.inr (tag_proj ht))⟩
      · refine hmem' _ ?_
        rw [Spine.KCells_eq, ← h15]
        xsep hm
    · rename_i h8
      rw [hbx, htag8] at h8
      xcut (.lvl σ1 x1 φ1 y.a.pe)
      · exact ⟨hF _ rfl rfl hkept rfl rfl rfl rfl rfl rfl, hbx, goLvl (Spine.tag_app8 h8)⟩
      · refine hmem' _ ?_
        rw [Spine.KCells_eq, ← h15]
        xsep hm
      · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hpe32 _) (by decide)

end ConLecheX86.F2.Prove.Head.Pj
