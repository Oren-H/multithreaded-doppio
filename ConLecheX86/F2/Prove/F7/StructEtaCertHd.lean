import ConLecheX86.F2.Prove.F7.StructEtaCert
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aEtaCode
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecAt CRecOK KindAt BitIs TableAt tableWords)
open ConLecheX86.F2.Prove.Env (EnvRep envFindC envFindTableC FindArgs FindPre)

namespace ConLecheX86.F2.Prove.F7.StructEtaCert
open_if_ns ConLecheX86.Prove

/-! ## The tag of the head node, from the byte the text compares -/

/-- The tag of a live node from the zero-extended header byte the text compares with a literal. -/
theorem tag_eq_of_bv {v : NodeE} {m : Nat} {w : BitVec m} {c : Nat} (hc : c < 256)
    (htv : BitVec.setWidth 32 (BitVec.setWidth 8 w) = BitVec.ofNat 32 (tagOf (.e v)))
    (hb : BitVec.setWidth 32 (BitVec.setWidth 8 w) = BitVec.ofNat 32 c) : tagOf (.e v) = c := by
  have ht : tagOf (.e v) < 256 := by cases v <;> simp [tagOf]
  have h := congrArg BitVec.toNat (htv.symm.trans hb)
  simp only [BitVec.toNat_ofNat] at h
  lia

/-- A λ, a `let` or a bound variable at the head: `ioNeutralH` answers false. -/
theorem ioNeutralOf_false {v : NodeE} (h : tagOf (.e v) = 6 ∨ tagOf (.e v) = 8 ∨ tagOf (.e v) = 1) :
    ioNeutralOf v = false := by
  cases v <;> simp_all [tagOf, ioNeutralOf]

/-- No λ, `let` or bound variable at the head: `ioNeutralH` answers true. -/
theorem ioNeutralOf_true {v : NodeE} (h6 : tagOf (.e v) ≠ 6) (h8 : tagOf (.e v) ≠ 8)
    (h1 : tagOf (.e v) ≠ 1) : ioNeutralOf v = true := by
  cases v <;> simp_all [tagOf, ioNeutralOf]

section Cuts
variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 16000000 in
theorem r_hd {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.StructEtaCert.code k) (n : Nat)
    (hK : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
    (hexp : (structEtaExpandC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0
      (Kraken.Labels.label! "struct_eta_expand"))
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (φc : Nat) (mw : BitVec 64) :
    (cuts W K n x R ra t).Region ((structEtaCertC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 x R ra t)
      (.hd φc mw) := by
  xenter hk
  obtain ⟨hrsp, hdf, hkept, h14s, h15s, hbx, hbp, h12, hlive, hfn, h14, h15, hal, hslack, harea, hlim,
    hφn, hφt, hφx, hM, hrep, hacc, hla, hlb⟩ := hpre
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by
    rw [h15s, h15]; exact hacc.1.2.1
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlive
  obtain ⟨htag, hfl, hh1, hw2, hh32⟩ := F2.Prove.F5.Spine.live_facts hrep.1 hv
  have hdx' : s.regs.rdx.toBitVec.toNat = s.regs.rdx.toBitVec.toNat := rfl
  have htv := tag_valS hrep.1.arena hv
  have hb := t_of_sS hrsp
  refine wpS_entS (P' := FrameB ra t mw s.regs.rsp.toBitVec ∗
      ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∗ KnotWords x.S x.lim φc x.e ∗
        memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) ?_ ?_
  · rw [frameH_rel hb, ← hrsp]
    exact SepProp.entails_refl _
  obtain ⟨hsr, hsw⟩ : StackAt 40 t.regs.rsp.toBitVec :=
    harea.guard (slack := 40) (by unfold cStackSlack at hslack; lia)
  rw [hb] at hsr hsw
  simp only [FrameB, KCells, StoreCells2]
  rw [← h15, ← h15s]
  have h40 : x.lo.toNat + 40 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslack; lia
  have hr40 : (t.regs.rsp.toBitVec - 40#64).toNat = t.regs.rsp.toBitVec.toNat - 40 := sub40S (by lia)
  have e40 : s.regs.rsp.toBitVec + 40#64 = t.regs.rsp.toBitVec := by rw [hb]
  have e32 : s.regs.rsp.toBitVec + 32#64 = t.regs.rsp.toBitVec - 8#64 := by rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e24 : s.regs.rsp.toBitVec + 24#64 = t.regs.rsp.toBitVec - 16#64 := by rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e16 : s.regs.rsp.toBitVec + 16#64 = t.regs.rsp.toBitVec - 24#64 := by rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e08 : s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec - 32#64 := by rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  xrun hk
  ·
    rename_i hb5
    rw [htv] at hb5
    obtain ⟨f, a, rfl⟩ : ∃ f a, v = .app f a := by
      cases v <;> simp [tagOf] at hb5 ⊢
    have hw1 : x.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32 = BitVec.ofNat 32 f := hfl.1
    obtain ⟨hf, -, hlf, -⟩ := F2.Prove.F5.Spine.app_kids hrep.1.wf hv
    have hfval : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat = f := by
      rw [hw1]
      exact F2.Prove.F5.Spine.unit_zext (by lia)
    xcut (.hd φc mw)
    · exact ⟨hrsp, hdf, hkept, h14s, h15s, hbx, hbp, h12, by rw [hfval]; exact hlf,
        by rw [hfval]; exact (F2.Prove.F5.Spine.appFnS_app hv hf).symm.trans hfn,
        h14, h15, hal, hslack, harea, hlim, hφn, hφt, hφx, hM, hrep, hacc, hla, hlb⟩
    · rw [frameH_rel hb]
      simp only [FrameB, KCells, StoreCells2]
      rw [← h15, ← h15s, ← hrsp]
      exact hm
    · show (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat <
          s.regs.rdx.toBitVec.toNat
      rw [hfval]; lia
  ·
    rename_i hb5 hb6 hb8 hb1
    rw [htv] at hb5 hb6 hb8 hb1
    have hnb : ∀ c : Nat, (BitVec.ofNat 32 (tagOf (.e v)) == BitVec.ofNat 32 c) = false →
        tagOf (.e v) ≠ c := by
      intro c hb h; rw [h] at hb; simp at hb
    have hnn : ioNeutralOf v = true := ioNeutralOf_true (hnb 6 hb6) (hnb 8 hb8) (hnb 1 hb1)
    have hna : ∀ f a, v ≠ .app f a := by rintro f a rfl; simp [tagOf] at hb5
    have hio : ioNeutralH x.a.b x.σ = .ok (true, x.σ) := by
      rw [m_ioNeutral (hfn.symm.trans (F2.Prove.F5.Spine.appFnS_other hv hna)) hv, hnn]
    have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep.1.wf
    have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
    have h48 : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslack; lia
    have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
      have h := harea.below (n := 48) h48
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by
        rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
    have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by rw [hrsp]; exact hr40
    have hal' : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
    have hneed' : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by
      unfold cStackSlack at hslack; lia
    xcallK hK.infer with (⟨x.S, x.B, x.fe, x.x, x.σ, φc, x.e, x.lo, x.lim, ⟨x.a.a, true, x.a.d⟩⟩ : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (frame := F1)
    case hmem =>
      simp only [KAt, KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [← h15, ← h15s]
      xent
    case h14 => rw [h14s]; exact h14
    case h15 => rw [h15s]; exact h15
    case hregs => exact ⟨zx32 hbx ha32, rfl, h12, hla⟩
    case hrep => exact hrep
    case hn => exact hφn
    case htop => exact hφt
    case hlo => exact hlim
    case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hacc => exact hacc
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal'
    case hdf => exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14s h15s hkept
        (any_dropC hm' (by xent))))
    case hret =>
    intro s1 ta σ1 x1 φ1 hmi1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    obtain ⟨hrax1, hlta⟩ := hres1
    simp only [ite_true] at hmi1
    have hta32 : ta < 2 ^ 32 := hlta.lt32 hrep1.1.wf
    simp only [KAt, KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
    rw [← h15, ← h15s]
    xrun hk
    xcallK hK.infer with (⟨x.S, x.B, x.fe, x1, σ1, φ1, x.e, x.lo, x.lim, ⟨x.a.b, true, x.a.d⟩⟩ : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (frame := F2)
    case hmem =>
      simp only [KAt, KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [← h15, ← h15s]
      xent
    case h14 => rw [h14s]; exact h14
    case h15 => rw [h15s]; exact h15
    case hregs => exact ⟨zx32 hbp hb32, rfl, h12, LiveE.ext hext1 hlb⟩
    case hrep => exact hrep1
    case hn => exact Nat.le_trans hφ1 hφn
    case htop => exact Nat.le_trans hφ1 hφt
    case hlo => exact hlim
    case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hacc => exact hacc.of_geom hgeo1
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal'
    case hdf => rfl
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14s h15s hkept
        (any_dropC hm' (by xent))))
    case hret =>
    intro s2 tb σ2 x2 φ2 hmi2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
    obtain ⟨hrax2, hltb⟩ := hres2
    simp only [ite_true] at hmi2
    have htb32 : tb < 2 ^ 32 := hltb.lt32 hrep2.1.wf
    simp only [KAt, KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
    rw [← h15, ← h15s]
    xrun hk
    xcallK hK.defeq with (⟨x.S, x.B, x.fe, x2, σ2, φ2, x.e, x.lo, x.lim, ⟨tb, ta, x.a.d⟩⟩ : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (frame := F3)
    case hmem =>
      simp only [KAt, KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [← h15, ← h15s]
      xent
    case h14 => rw [h14s]; exact h14
    case h15 => rw [h15s]; exact h15
    case hregs =>
      exact ⟨zx32 hrax2 htb32, zx32 hrax1 hta32, h12, hltb, LiveE.ext hext2 hlta⟩
    case hrep => exact hrep2
    case hn => exact Nat.le_trans hφ2 (Nat.le_trans hφ1 hφn)
    case htop => exact Nat.le_trans hφ2 (Nat.le_trans hφ1 hφt)
    case hlo => exact hlim
    case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hacc => exact (hacc.of_geom hgeo1).of_geom hgeo2
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal'
    case hdf => rfl
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14s h15s hkept
        (any_dropC hm' (by xent))))
    case hret =>
    intro s3 v3 σ3 x3 φ3 hmd hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
    simp only [KAt, KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
    rw [← h15, ← h15s]
    xrun hk
    rotate_left
    ·
      rename_i hz _
      have hr3 : s3.regs.rax.toBitVec.toNat = v3.toNat := hres3
      have hv3 : v3 = false := by
        cases v3 with
        | false => rfl
        | true =>
          exfalso
          have h1 : BitVec.setWidth 32 s3.regs.rax.toBitVec = 0#32 := by assumption
          have h2 := congrArg BitVec.toNat h1
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h2
          simp only [Bool.toNat_true] at hr3
          lia
      subst hv3
      xend
      refine sc_ret W K false σ3 x3 φ3 (s := t) (Sl := (t.regs.rsp.toBitVec - 40#64) ↦₆₄ mw)
        (w1 := t.regs.r13.toBitVec) (w2 := t.regs.r12.toBitVec) (w3 := t.regs.rbp.toBitVec)
        (w4 := t.regs.rbx.toBitVec) (pointsTo64_memRegion _ _) rfl h40 (by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) rfl
        ⟨rfl, rfl, rfl, rfl, h14s, h15s⟩ hkept
        (hM.trans (t_defeq_false hio hmi1 hmi2 hmd)) rfl hrep3
        ((hgeo1.trans hgeo2).trans hgeo3) ((hext1.trans hext2).trans hext3)
        (Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφx))) (ConLecheX86.F2.Prove.F7.KPadsKept.trans (hext1.trans hext2) hext3 (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk) hext3_pk) ?_
      rw [e40, e32, e24, e16, e08, hrsp, h15s, h15] at hm
      simp only [KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
      xsep hm
    rename_i hz _
    have hr3 : s3.regs.rax.toBitVec.toNat = v3.toNat := hres3
    have hv3 : v3 = true := by
      cases v3 with
      | true => rfl
      | false =>
        exfalso
        have h1 : (BitVec.setWidth 32 s3.regs.rax.toBitVec == 0#32) = false := by assumption
        simp only [Bool.toNat_false] at hr3
        rw [show BitVec.setWidth 32 s3.regs.rax.toBitVec = 0#32 from by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          lia] at h1
        simp at h1
    subst hv3
    xcallK hexp with (⟨x.S, x.B, x.fe, x3, σ3, φ3, x.e, x.lo, x.lim, ⟨x.a.a, x.a.b, ta, mw.toNat, x.a.d⟩⟩ : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) ExpArgs) (frame := F4)
    case hmem =>
      simp only [KAt, KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [← h15, ← h15s]
      xent
    case h14 => rw [h14s]; exact h14
    case h15 => rw [h15s]; exact h15
    case hregs =>
      exact ⟨zx32 hbx ha32, zx32 hbp hb32, zx32 hrax1 hta32, rfl, h12,
        LiveE.ext ((hext1.trans hext2).trans hext3) hla,
        LiveE.ext ((hext1.trans hext2).trans hext3) hlb,
        LiveE.ext (hext2.trans hext3) hlta⟩
    case hrep => exact hrep3
    case hn => exact Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφn))
    case htop => exact Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφt))
    case hlo => exact hlim
    case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hacc => exact ((hacc.of_geom hgeo1).of_geom hgeo2).of_geom hgeo3
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal'
    case hdf => rfl
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14s h15s hkept
        (any_dropC hm' (by xent))))
    case hret =>
    intro s4 v4 σ4 x4 φ4 hme hres4 hrep4 hgeo4 hext4 hφ4 hext4_pk
    simp only [KAt, KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
    rw [← h15, ← h15s]
    xrun hk
    xend
    refine sc_ret W K v4 σ4 x4 φ4 (s := t) (Sl := (t.regs.rsp.toBitVec - 40#64) ↦₆₄ mw)
      (w1 := t.regs.r13.toBitVec) (w2 := t.regs.r12.toBitVec) (w3 := t.regs.rbp.toBitVec)
      (w4 := t.regs.rbx.toBitVec) (pointsTo64_memRegion _ _) rfl h40 (by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) rfl
      ⟨rfl, rfl, rfl, rfl, h14s, h15s⟩ hkept
      (hM.trans ((t_expand hio hmi1 hmi2 hmd).trans hme)) hres4 hrep4
      (((hgeo1.trans hgeo2).trans hgeo3).trans hgeo4)
      (((hext1.trans hext2).trans hext3).trans hext4)
      (Nat.le_trans hφ4 (Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφx)))) (ConLecheX86.F2.Prove.F7.KPadsKept.trans ((hext1.trans hext2).trans hext3) hext4 (ConLecheX86.F2.Prove.F7.KPadsKept.trans (hext1.trans hext2) hext3 (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk) hext3_pk) hext4_pk) ?_
    rw [e40, e32, e24, e16, e08, hrsp, h15s, h15] at hm
    simp only [KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
    xsep hm
  ·
    rename_i _ hb6 _
    have htc : tagOf (.e v) = 6 := tag_eq_of_bv (by decide) htv hb6
    have hna : ∀ f a, v ≠ .app f a := by rintro f a rfl; simp [tagOf] at htc
    have hio : ioNeutralH x.a.b x.σ = .ok (false, x.σ) := by
      rw [m_ioNeutral (hfn.symm.trans (F2.Prove.F5.Spine.appFnS_other hv hna)) hv,
        ioNeutralOf_false (Or.inl htc)]
    xrun hk
    xend
    refine sc_ret W K false x.σ x.x φc (s := t) (Sl := (t.regs.rsp.toBitVec - 40#64) ↦₆₄ mw)
      (w1 := t.regs.r13.toBitVec) (w2 := t.regs.r12.toBitVec) (w3 := t.regs.rbp.toBitVec)
      (w4 := t.regs.rbx.toBitVec) (pointsTo64_memRegion _ _) rfl h40 (by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf
      ⟨rfl, rfl, rfl, rfl, h14s, h15s⟩ hkept
      (hM.trans (t_notneutral hio)) rfl hrep (ConLecheX86.F2.Prove.F7.KGeom.refl _) (Store.Ext.refl _) hφx (fun _ _ _ => rfl) ?_
    rw [e40, e32, e24, e16, e08, hrsp, h15s, h15] at hm
    simp only [KnotWords, LimitCell, FuelCell, TowerCell] at hm
    simp only [KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
    xsep hm
  ·
    rename_i _ _ hb8 _
    have htc : tagOf (.e v) = 8 := tag_eq_of_bv (by decide) htv hb8
    have hna : ∀ f a, v ≠ .app f a := by rintro f a rfl; simp [tagOf] at htc
    have hio : ioNeutralH x.a.b x.σ = .ok (false, x.σ) := by
      rw [m_ioNeutral (hfn.symm.trans (F2.Prove.F5.Spine.appFnS_other hv hna)) hv,
        ioNeutralOf_false (Or.inr (Or.inl htc))]
    xrun hk
    xend
    refine sc_ret W K false x.σ x.x φc (s := t) (Sl := (t.regs.rsp.toBitVec - 40#64) ↦₆₄ mw)
      (w1 := t.regs.r13.toBitVec) (w2 := t.regs.r12.toBitVec) (w3 := t.regs.rbp.toBitVec)
      (w4 := t.regs.rbx.toBitVec) (pointsTo64_memRegion _ _) rfl h40 (by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf
      ⟨rfl, rfl, rfl, rfl, h14s, h15s⟩ hkept
      (hM.trans (t_notneutral hio)) rfl hrep (ConLecheX86.F2.Prove.F7.KGeom.refl _) (Store.Ext.refl _) hφx (fun _ _ _ => rfl) ?_
    rw [e40, e32, e24, e16, e08, hrsp, h15s, h15] at hm
    simp only [KnotWords, LimitCell, FuelCell, TowerCell] at hm
    simp only [KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
    xsep hm
  ·
    rename_i _ _ _ hb1 _
    have htc : tagOf (.e v) = 1 := tag_eq_of_bv (by decide) htv hb1
    have hna : ∀ f a, v ≠ .app f a := by rintro f a rfl; simp [tagOf] at htc
    have hio : ioNeutralH x.a.b x.σ = .ok (false, x.σ) := by
      rw [m_ioNeutral (hfn.symm.trans (F2.Prove.F5.Spine.appFnS_other hv hna)) hv,
        ioNeutralOf_false (Or.inr (Or.inr htc))]
    xrun hk
    xend
    refine sc_ret W K false x.σ x.x φc (s := t) (Sl := (t.regs.rsp.toBitVec - 40#64) ↦₆₄ mw)
      (w1 := t.regs.r13.toBitVec) (w2 := t.regs.r12.toBitVec) (w3 := t.regs.rbp.toBitVec)
      (w4 := t.regs.rbx.toBitVec) (pointsTo64_memRegion _ _) rfl h40 (by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf
      ⟨rfl, rfl, rfl, rfl, h14s, h15s⟩ hkept
      (hM.trans (t_notneutral hio)) rfl hrep (ConLecheX86.F2.Prove.F7.KGeom.refl _) (Store.Ext.refl _) hφx (fun _ _ _ => rfl) ?_
    rw [e40, e32, e24, e16, e08, hrsp, h15s, h15] at hm
    simp only [KnotWords, LimitCell, FuelCell, TowerCell] at hm
    simp only [KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
    xsep hm

/-! ## The top: the two cuts together -/

/-- **`IndNameOK` holds at every view `KView.withEnv W`**: `KRep`'s environment part is `EnvRep ∧ NamesOK`, and `CNames` of a constructor record is that its inductive is a NAME node. -/
theorem indNameOK : IndNameOK W := fun _ _ _ hr c _ _ _ _ hf => hr.2.2.1.2 c _ hf

theorem struct_eta_cert_meets_code {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.StructEtaCert.code k) (n : Nat)
    (hK : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
    (hSL : F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hEF : F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hET : F2.Prove.Env.envFindTableC.Meets 0 (Kraken.Labels.label! "env_find_table"))
    (hfull : (structEtaFullC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "struct_eta_full"))
    (hexp : (structEtaExpandC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0
      (Kraken.Labels.label! "struct_eta_expand")) :
    (structEtaCertC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "struct_eta_cert") := by
  intro y R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, -⟩ := hcall
  refine (cuts W K n y R ra t).runs_label
    (fun | .entry => r_entry W K hk n (indNameOK W) hSL hEF hET hfull y R ra t
         | .hd φc mw => r_hd W K hk n hK hexp y R ra t φc mw) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ ?_
  simp only [cuts]
  refine SepProp.Satisfies.mono ?_ hmem
  simp only [structEtaCertC, armC, rmC, sigHHDB, KnotWords, LimitCell, FuelCell, TowerCell,
    BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  xent

end Cuts

end ConLecheX86.F2.Prove.F7.StructEtaCert
