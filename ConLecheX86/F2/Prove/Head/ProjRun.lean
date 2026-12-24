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

/-- The free word of the frame, as a cell. -/
theorem wpS_pad {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {b : BitVec 64}
    {A B D H I J K' M N : SepProp}
    (h : ∀ v : BitVec 64, wpS p Q E s (Satisfies ((b ↦₆₄ v) ∗ A ∗ B ∗ D ∗ (H ∗ I ∗ J ∗ K' ∗ M) ∗ N))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ D ∗ (H ∗ I ∗ J ∗ K' ∗ M ∗ memRegion b 8) ∗ N)) := by
  refine fun m hm => ?_
  have h1 : m ⊨ memRegion b 8 ∗ (A ∗ B ∗ D ∗ (H ∗ I ∗ J ∗ K' ∗ M) ∗ N) := Satisfies.mono (by xent) hm
  rw [memRegion_eight, sepExists_sepConj] at h1
  obtain ⟨h0, ⟨v, hv⟩, hr⟩ := h1
  exact h v m ⟨h0, hv, hr⟩

omit [XHost] in
/-- The cell is a free word again. -/
theorem pad_close {b v : BitVec 64} {A B D N : SepProp} {m : DataMem} (h : m ⊨ A ∗ B ∗ D ∗ (b ↦₆₄ v) ∗ N) : m ⊨ memRegion b 8 ∗ A ∗ B ∗ D ∗ N := by
  refine Satisfies.mono ?_ h
  refine entails_trans (show _ ⊢ (b ↦₆₄ v) ∗ A ∗ B ∗ D ∗ N by xent) (sepConj_mono_left (pointsTo64_memRegion _ _))

omit [XHost] in
theorem pad_rd (x : BitVec 64) (v : BitVec 32) : BitVec.setWidth 32 (putW x 0 Width.W32 v) = v := by
  rw [putW_lo32]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_append]
  have := v.isLt
  rw [Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt this]
  lia

omit [XHost] in
theorem pad_val {x r : BitVec 64} {w : Nat} (h : r.toNat = w) (hw : w < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (putW x 0 Width.W32 (BitVec.setWidth 32 r)))).toNat = w := by
  rw [pad_rd]; exact Spine.zext32 h hw

set_option maxHeartbeats 1600000 in
theorem r_run {k : Nat} (hk : XInfixAt WmCode.code_wm_proj k) (np n mb ns nr npu : Nat) (hns : ns + 48 ≤ cStackSlack) (hnr : nr + 48 ≤ cStackSlack)
    (hnpu : npu + 48 ≤ cStackSlack) (y : KArgs (KView.withEnv W) PjA) (R : SepProp) (ra : Int64) (t : MachineData)
    (hsb : (seenK W K C ns n).Meets 0 (Kraken.Labels.label! "asks_seen_by"))
    (hrun : (wmRunC L W K C nr n mb).Meets 0 (Kraken.Labels.label! "wm_run"))
    (hput : (Whnf.putC (KView.withEnv W) (fun fe e => putUMF2 L fe e .whnf) npu).Meets 0 (Kraken.Labels.label! "kr_x_put"))
    (σ : RState) (x : KImg (KView.withEnv W)) (φ : Nat) :
    (pcuts L W K C np n mb y R ra t).Region ((wmProjC L W K C np n mb).Outcome 0 y R ra t) (.run σ x φ) := by
  xenter hk
  obtain ⟨hF, h0, hS⟩ := hpre
  obtain ⟨h14, h15, hb, hsn, hal, hlo, harea, hsr, hsw⟩ := hF.stk
  have hφ := hS.fuel
  have hφm := hF.m
  have hφt := hF.top
  have hl := hF.live.ext hS.ext
  have h32 := Spine.live32 hS.rep.1.wf hl
  rw [slack_eq] at hns hnr hnpu hlo
  simp only [PjMem]
  rw [← hF.rsp]
  xrun hk
  wcallK2 hsb with (⟨y.S, y.B, y.fe, x, σ, φ, y.e, y.lo, y.lim, (y.a.pe, y.a.i % 2 ^ 32)⟩ : KArgs (KView.withEnv W) (Handle × Nat)) (frame := F1)
  case hmem => simp only [KAt]; xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs =>
    refine ⟨⟨Spine.zext32 hF.rbx h32, hl⟩, ?_⟩
    show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r12.toBitVec)).toNat = y.a.i % 2 ^ 32
    have := hF.r12
    simp only [BitVec.toNat_setWidth]; lia
  case hrep => exact hS.rep
  case hn => show φ ≤ fuelTop; lia
  case htop => show φ ≤ fuelTop; lia
  case hlo => exact hF.lo
  case hneed => show y.lo.toNat + ns + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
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
    dsimp only at hm1 hrep1 hgeo1 hext1 hφ1 hpad1
    obtain ⟨hax1, hv1⟩ := hres1
    replace hax1 : s1.regs.rax.toBitVec.toNat = v1 := hax1
    have hax1' : (BitVec.setWidth 32 s1.regs.rax.toBitVec).toNat = v1 := by rw [BitVec.toNat_setWidth, hax1]; lia
    simp only [KAt]
    xstep 2
    ·
      rename_i hc
      rw [BitVec.ult_eq_decide, decide_eq_true_eq, hax1'] at hc
      xcut (.old σ1 x1 φ1)
      · exact ⟨hF.same rfl rfl hF.kept rfl rfl rfl rfl rfl rfl, hS.next (go_seen hm1 hc) hrep1 hgeo1 hext1 hφ1 hpad1⟩
      · simp only [PjMem]; rw [← hF.rsp]; xsep hm
    · rename_i hc
      rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, hax1'] at hc
      have hl1 := hl.ext hext1
      obtain ⟨vp, hvp⟩ := Option.isSome_iff_exists.mp hl
      xrun hk
      wcallK2 (wmRunC.wished hrun) with (⟨y.S, y.B, y.fe, x1, σ1, φ1, y.e, y.lo, y.lim, ⟨⟨y.a.d, true, y.a.sn, y.a.i, y.a.rank, mb⟩, y.a.pe⟩⟩ :
        KArgs (KView.withEnv W) RunT) (frame := F2)
      case hmem => simp only [KAt]; xent
      case h14 => exact h14
      case h15 => exact h15
      case hregs =>
        refine ⟨⟨Spine.zext32 hF.rbx h32, hF.r13, rfl, hl1, ?_, fun _ => ⟨hF.rbp, hF.r12, ?_⟩⟩, rfl⟩
        · obtain ⟨X, hX⟩ := Option.isSome_iff_exists.1 (live_dec hS.rep.1.wf hl)
          show σ1.store.lbr y.a.pe = 0
          rw [lbr_ext hext1 hX]; exact h0
        · obtain ⟨nm, hnm⟩ := Option.isSome_iff_exists.1 hF.sn
          rw [ConLecheX86.Link.decodeN_ext (hS.ext.trans hext1) hnm]; rfl
      case hrep => exact hrep1
      case hn => show φ1 ≤ mb; lia
      case htop => show φ1 ≤ fuelTop; lia
      case hlo => exact hF.lo
      case hneed => show y.lo.toNat + nr + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
      case hacc => exact hS.acc.of_geom hgeo1
      case hxacc => trivial
      case harea => exact harea
      case hal => exact hal
      case hdf => first | rfl | exact hF.df
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (rmC.out_end_of _ hg' hF.r14 hF.r15 hF.kept (Spine.end_any hm' (by xent))))
      case hret =>
        intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hpad2
        dsimp only at hm2 hrep2 hgeo2 hext2 hφ2 hpad2
        have hS2 := hS.next (go_run hm1 hc hm2) hrep2 (hgeo1.trans hgeo2) (hext1.trans hext2) (Nat.le_trans hφ2 hφ1)
          (KPadsKept.trans hext1 hext2 hpad1 hpad2)
        simp only [KAt]
        xstep 2
        ·
          rename_i hz
          obtain rfl := run_none hrep2.1 hres2 hz
          xcut (.old σ2 x2 φ2)
          · exact ⟨hF.same rfl rfl hF.kept rfl rfl rfl rfl rfl rfl, hS2⟩
          · simp only [PjMem]; rw [← hF.rsp]; xsep hm
        rename_i hz
        obtain ⟨w, f, rfl⟩ := run_some hres2 hz
        obtain ⟨hw2, hdx2, hlw⟩ := hres2
        replace hw2 : s2.regs.rax.toBitVec.toNat = w := hw2
        replace hdx2 : s2.regs.rdx.toBitVec.toNat = f.toNat := hdx2
        have hw32 := Spine.live32 hrep2.1.wf hlw
        have hdx2' : BitVec.setWidth 32 s2.regs.rdx.toBitVec = BitVec.ofNat 32 f.toNat := BitVec.eq_of_toNat_eq (by
          rw [BitVec.toNat_setWidth, hdx2, BitVec.toNat_ofNat])
        xstep 2
        ·
          rename_i hf
          obtain rfl : f = true := by cases f <;> first | rfl | exact absurd hf (by rw [hdx2']; decide)
          xcut (.ret σ2 x2 φ2 (some w))
          · exact ⟨hF.same rfl rfl hF.kept rfl rfl rfl rfl rfl rfl, ⟨hw2, hlw⟩, hS2⟩
          · simp only [PjMem]; rw [← hF.rsp]; xsep hm
        rename_i hf
        obtain rfl : f = false := by cases f <;> first | rfl | exact absurd (hdx2'.symm.trans hf).symm (by decide)
        simp only [Spine.FrameCells]
        rw [← hF.rsp]
        refine wpS_pad ?_
        intro pd
        have hwS : WrOK s.regs.rsp.toBitVec 8 := by
          rw [show s.regs.rsp.toBitVec + 40#64 - BitVec.ofNat 64 40 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hsw
          have := hsw.sub 0 8 (by decide); rwa [show s.regs.rsp.toBitVec + BitVec.ofNat 64 0 = s.regs.rsp.toBitVec from BitVec.add_zero _] at this
        xrun hk
        wcallK2 hput with (⟨y.S, y.B, y.fe, x2, σ2, φ2, y.e, y.lo, y.lim, ⟨y.a.pe, w⟩⟩ :
          KArgs (KView.withEnv W) ConLecheX86.Prove.F7.Whnf.HV) (frame := F3)
        case hmem => simp only [KAt]; xent
        case h14 => exact h14
        case h15 => exact h15
        case hregs => exact ⟨Spine.zext32 hF.rbx h32, rfl, Spine.zext32 hw2 hw32, hl1.ext hext2, hlw⟩
        case hrep => exact hrep2
        case hn => show φ2 ≤ fuelTop; lia
        case htop => show φ2 ≤ fuelTop; lia
        case hlo => exact hF.lo
        case hneed => show y.lo.toNat + npu + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
        case hacc => exact (hS.acc.of_geom hgeo1).of_geom hgeo2
        case hxacc => trivial
        case harea => exact harea
        case hal => exact hal
        case hdf => first | rfl | exact hF.df
        case hend =>
          intro ra' a' s' hg' hm'
          exact Runs.done (Or.inl (rmC.out_end_of _ hg' hF.r14 hF.r15 hF.kept (Spine.end_any hm' (by xent))))
        case hret =>
          intro s3 v3 σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hpad3
          dsimp only at hm3 hrep3 hgeo3 hext3 hφ3 hpad3
          have hS3 := hS2.next (run_put hm3) hrep3 hgeo3 hext3 hφ3 hpad3
          simp only [KAt]
          have hpv := pad_val (x := pd) hw2 hw32
          generalize putW pd 0 Width.W32 (BitVec.setWidth 32 s2.regs.rax.toBitVec) = pw at hpv ⊢
          xrun hk
          xcut (.field σ3 x3 φ3 w)
          ·
            as_aux_lemma =>
              exact ⟨hF.same rfl rfl hF.kept rfl rfl rfl rfl rfl rfl, hpv, hlw.ext hext3, hS3⟩
          · simp only [PjMem, Spine.FrameCells]; rw [← hF.rsp]
            have hm2 := pad_close hm
            xsep hm2

end ConLecheX86.F2.Prove.Head.Pj
