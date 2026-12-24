import ConLecheX86.F2.Prove.F7.StructEtaFullEntryB2Goals
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aEtaCode
import ConLecheX86.F2.Prove.F7.G7aEtaSpec
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.WordsAt2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.F7.StructEtaFullCounts ConLecheX86.Prove.F7.StructEtaFullSuffix

namespace ConLecheX86.F2.Prove.F7.StructEtaFull
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7.StructEtaFull

section Entry
variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 100000000 in
/-- The front of `r_entry_pf`, up to whnf's return. -/
theorem r_entry_p1 (w121_hcut : r_entry_G2) {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.StructEtaFull.code k) (n : Nat)
    (hK : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
    (hSL : F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hEF : F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hET : F2.Prove.Env.envFindTableC.Meets 0 (Kraken.Labels.label! "env_find_table"))
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts W K n x R ra t).Region ((structEtaFullC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hdx, hla, hlb⟩, hrep, hφn, hφt, hlim, -⟩,
    ⟨hacc, -, harea⟩⟩ := hpre
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  have hcs : cStackSlack = 331776 := rfl
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  simp only [KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
  rw [← h14, ← h15, ← hsp]
  xrun hk
  case ht =>
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
      (any_absorb (any_frame hm))
  case h.hf =>
  rename_i hg
  have hge : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hg; exact hg
  have h104 : x.lo.toNat + 104 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have h112 : x.lo.toNat + 112 ≤ s.regs.rsp.toBitVec.toNat := by lia
  rw [frame13 h104]
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 104) (by lia)
  have hr104 : (s.regs.rsp.toBitVec - 104#64).toNat = s.regs.rsp.toBitVec.toNat - 104 :=
    sub_toNat (by lia) (by decide)
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 104#64 - 8#64) := by
    have := harea.below (n := 112) h112
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 104#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hal' : (s.regs.rsp.toBitVec - 104#64).toNat % 16 = 0 := by lia
  have hlo8 : x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 104#64).toNat := by lia
  have hsA := hacc.1
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15]; exact hsA.2.1
  have hspb : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  have hbxr : s.regs.rbx = t.regs.rbx := hsaved.1
  have hbpr : s.regs.rbp = t.regs.rbp := hsaved.2.1
  have h12r : s.regs.r12 = t.regs.r12 := hsaved.2.2.1
  have h13r : s.regs.r13 = t.regs.r13 := hsaved.2.2.2.1
  have h14r : s.regs.r14 = t.regs.r14 := hsaved.2.2.2.2.1
  have h15r : s.regs.r15 = t.regs.r15 := hsaved.2.2.2.2.2
  have h14t : t.regs.r14.toBitVec = x.S := by rw [← h14r]; exact h14
  have h15t : t.regs.r15.toBitVec = x.B := by rw [← h15r]; exact h15
  have hget : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by rw [← hspb]; exact hge
  have hareat : StackArea x.lo t.regs.rsp.toBitVec := by rw [← hspb]; exact harea
  have hφ64 : x.φ < 2 ^ 64 := by unfold fuelTop at hφt; lia
  xrun hk
  refine wpS_callSpineLen (ConLecheX86.F2.Prove.F7.KView.withEnv W) (F := ?fr1) (by xtgt) hSL x x.x x.σ x.φ emp x.a.a
    ?mem1 ?e141 ?e151 ?erdi1 ?ehd1 ?erep1 ?eacc1 ?earea1 ?elo81 ?eal1 ?edf1 ?ret1
  case mem1 =>
    simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    rw [← h14, ← h15]
    xent
  case e141 => exact h14
  case e151 => exact h15
  case erdi1 => exact hdi
  case ehd1 => exact hla
  case erep1 => exact hrep
  case eacc1 => exact hacc
  case earea1 => exact harea'
  case elo81 => exact hlo8
  case eal1 => exact hal'
  case edf1 => exact hdf
  case ret1 =>
  intro s1 hr1
  obtain ⟨na, hh1, hn1, hfn1, hrax1, hrdx1, hhv1⟩ := hr1
  simp only [KAt, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
  rw [← h14, ← h15]
  obtain ⟨v1, hv1⟩ := Option.isSome_iff_exists.mp hhv1
  obtain ⟨htag1, hfl1, hp1, hw2, hh32⟩ := F2.Prove.F5.Spine.live_facts hrep.1 hv1
  have hax1' : s1.regs.rax.toBitVec.toNat = na := hrax1
  have hdx1' : s1.regs.rdx.toBitVec.toNat = hh1 := hrdx1
  have hhl : hh1 < x.x.img.us.length := by lia
  have htv1 := tag_valS hrep.1.arena hv1
  xrun hk
  ·
    rename_i hb
    rw [hdx1', htv1] at hb
    have hnc : ∀ c us, v1 ≠ .const c us := by rintro c us rfl; simp [tagOf] at hb
    xcut (.fls x.σ x.x x.φ)
    case pre =>
      refine ⟨?_, rfl, hkept, h14r, h15r, h14t, h15t, hget, hareat, hlim,
        s_notconst hfn1 hv1 hnc, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩
      rw [← hspb]
    case mem =>
      refine Satisfies.mono ?_ hm
      simp only [FrameZ, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      rw [← h14, ← h15, ← hspb, ← hbxr, ← hbpr, ← h12r, ← h13r]
      xent
  rename_i hb
  rw [hdx1', htv1] at hb
  obtain ⟨c, us, rfl⟩ : ∃ c us, v1 = .const c us := by cases v1 <;> simp [tagOf] at hb ⊢
  obtain ⟨vc, hvc⟩ := const_name hrep.1.wf hv1
  have hc32 := (handle_bounds hrep.1.wf hvc).2
  have hpk : u64At x.x.img.us (hh1 + 2) = pack c us := hfl1
  have hrc : (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32)).toNat = c := by
    rw [hdx1', ← WordsU.u64At_lo, hpk, pack_loU]; exact F2.Prove.F5.Spine.unit_zext hc32
  have hw4 : hh1 + 4 ≤ x.x.img.us.length := const_units hrep.1 hv1
  xrun hk
  clear hw4
  refine wpS_callEnvFind W (F := ?fr2) (by xtgt) hEF x x.x x.σ x.φ emp c ?mem2 h14 h15 hrc ⟨vc, hvc⟩ hrep hφ64
    hacc harea' hlo8 hal' rfl ?ret2 ?end2
  case mem2 =>
    simp only [KAt, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    rw [← h14, ← h15]
    xent
  case end2 =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14r h15r hkept (any_dropF hm' (by xent))))
  case ret2 =>
  intro s2 φ2 hφ2 hfa2 _ _ _ _
  simp only [KAt, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
  rw [← h14, ← h15]
  unfold FindAns at hfa2
  have hER : EnvRep x.σ.store x.fe x.x.img x.x.env := hrep.2.2.1.1
  cases hfv : x.fe.findV x.σ.store c with
  | none =>
    simp only [hfv] at hfa2
    have hax2 : s2.regs.rax.toBitVec = 0#64 := hfa2.1
    xrun hk
    xcut (.fls x.σ x.x φ2)
    case pre =>
      refine ⟨?_, rfl, hkept, h14r, h15r, h14t, h15t, hget, hareat, hlim,
        s_notctor hfn1 hv1 (fun cvF2 np nf T h => by rw [hfv] at h; cases h), hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _,
        Store.Ext.refl _, hφ2, fun _ _ _ => rfl⟩
      rw [← hspb]
    case mem =>
      refine Satisfies.mono ?_ hm
      simp only [FrameZ, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      rw [← h14, ← h15, ← hspb, ← hbxr, ← hbpr, ← h12r, ← h13r]
      xent
  | some ciF2 =>
    simp only [hfv] at hfa2
    obtain ⟨base, ws, lim, o, Oth, hraxN, hdxN, hcr, hlim', hbg, hb0, hOr, hEC⟩ :=
      crec_gen2 (S := s.regs.r14.toBitVec) hfa2 hER
    have hEA : EnvAcc x.x.env := hacc.2.2.1
    have hraxN' : s2.regs.rax.toBitVec.toNat = base.toNat + 8 * o := hraxN
    have hrb : RdOK base (8 * ws.length) := by
      rcases hOr with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
      · exact RdOK.of_wr hEA.1
      · exact RdOK.of_wr hEA.2.2.2
    have ho6 := hcr.1
    have hEnv : (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env =
      (base ↦₆₄* ws) ∗ Oth := hEC
    rw [hEnv]
    have i0 : (s2.regs.rax.toBitVec - base).toNat / 8 = o := by
      rw [BitVec.toNat_sub, hraxN']; lia
    have i12 : (s2.regs.rax.toBitVec + 12#64 - base).toNat / 8 = o + 1 := by
      rw [BitVec.toNat_sub, BitVec.toNat_add, hraxN']; simp only [BitVec.toNat_ofNat]; lia
    have m12 : (s2.regs.rax.toBitVec + 12#64 - base).toNat % 8 = 4 := by
      rw [BitVec.toNat_sub, BitVec.toNat_add, hraxN']; simp only [BitVec.toNat_ofNat]; lia
    have i24 : (s2.regs.rax.toBitVec + 24#64 - base).toNat / 8 = o + 3 := by
      rw [BitVec.toNat_sub, BitVec.toNat_add, hraxN']; simp only [BitVec.toNat_ofNat]; lia
    have i28 : (s2.regs.rax.toBitVec + 28#64 - base).toNat / 8 = o + 3 := by
      rw [BitVec.toNat_sub, BitVec.toNat_add, hraxN']; simp only [BitVec.toNat_ofNat]; lia
    have m28 : (s2.regs.rax.toBitVec + 28#64 - base).toNat % 8 = 4 := by
      rw [BitVec.toNat_sub, BitVec.toNat_add, hraxN']; simp only [BitVec.toNat_ofNat]; lia
    xrun hk
    ·
      rename_i h0
      exfalso
      have := congrArg BitVec.toNat h0
      rw [hraxN', BitVec.toNat_ofNat] at this
      lia
    ·
      rename_i hb5
      rw [i0] at hb5
      have hk5 : Store.fld (ws.getD o 0) 0 8 ≠ 5 := by
        intro h5
        have e : BitVec.setWidth 8 (ws.getD o 0#64) = 5#8 :=
          BitVec.eq_of_toNat_eq (by rw [ConLecheX86.Prove.F5.Spine.tag_byte]; exact h5)
        rw [e] at hb5; exact absurd hb5 (by decide)
      xcut (.fls x.σ x.x φ2)
      case pre =>
        refine ⟨?_, rfl, hkept, h14r, h15r, h14t, h15t, hget, hareat, hlim,
          s_notctor hfn1 hv1 (fun cvF2 np nf T0 h =>
            kind_ne5 hcr hk5 cvF2 np nf T0 (Option.some.inj (hfv.symm.trans h))), hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _,
          Store.Ext.refl _, hφ2, fun _ _ _ => rfl⟩
        rw [← hspb]
      case mem =>
        refine Satisfies.mono ?_ hm
        simp only [FrameZ, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
        rw [← h14, ← h15, ← hspb, ← hbxr, ← hbpr, ← h12r, ← h13r, hEnv]
        xent
    ·
      rename_i hb5 hne
      rw [i0] at hb5
      obtain ⟨cvF2, np, nf, T0, rfl, hnp, hnf, hT⟩ := ctor_of hcr hb5
      rw [i28, m28, i24] at hne
      have hne' : na ≠ np + nf := by
        intro hh
        have h2 := ne_of_beqF hne
        rw [hax1', sum_val (w := ws.getD (o + 3) 0#64) (k := 8 * 4) rfl hnp hnf] at h2
        lia
      xcut (.fls x.σ x.x φ2)
      case pre =>
        refine ⟨?_, rfl, hkept, h14r, h15r, h14t, h15t, hget, hareat, hlim,
          s_ne hfn1 hv1 hfv hn1 hne', hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, hφ2, fun _ _ _ => rfl⟩
        rw [← hspb]
      case mem =>
        refine Satisfies.mono ?_ hm
        simp only [FrameZ, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
        rw [← h14, ← h15, ← hspb, ← hbxr, ← hbpr, ← h12r, ← h13r, hEnv]
        xent
    rename_i hb5 heq
    rw [i0] at hb5
    obtain ⟨cvF2, np, nf, T0, rfl, hnp, hnf, hT⟩ := ctor_of hcr hb5
    rw [i28, m28, i24] at heq
    have hna' : na = np + nf := by
      have hc := congrArg BitVec.toNat heq
      rw [hax1', sum_val (w := ws.getD (o + 3) 0#64) (k := 8 * 4) rfl hnp hnf] at hc
      lia
    obtain ⟨aargs, haa⟩ := appArgs_of_num (acc := []) hn1
    xcallF hK.infer with (⟨x.S, x.B, x.fe, x.x, x.σ, φ2, x.e, x.lo, x.lim, ⟨x.a.b, true, x.a.d⟩⟩ : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (frame := F3)
    case hmem =>
      simp only [KAt, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      rw [← h14, ← h15, hEnv]
      xent
    case h14 => exact h14
    case h15 => exact h15
    case hregs => exact ⟨zx32 hsi hb32, rfl, hdx, hlb⟩
    case hrep => exact hrep
    case hn => exact Nat.le_trans hφ2 hφn
    case htop => exact Nat.le_trans hφ2 hφt
    case hlo => exact hlim
    case hneed => show x.lo.toNat + 0 + 8 ≤ (s.regs.rsp.toBitVec - 104#64).toNat; lia
    case hacc => exact hacc
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal'
    case hdf => rfl
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14r h15r hkept (any_dropF hm' (by xent))))
    case hret =>
    intro s3 tb σ3 x3 φ3 hmi hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
    obtain ⟨hrax3, hltb⟩ := hres3
    simp only [ite_true] at hmi
    have htb32 : tb < 2 ^ 32 := hltb.lt32 hrep3.1.wf
    have henv3 : x3.env = x.x.env := hgeo3.2.2.1
    simp only [KAt, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    rw [← h14, ← h15, henv3, hEnv]
    xrun hk
    xcallF hK.whnf with (⟨x.S, x.B, x.fe, x3, σ3, φ3, x.e, x.lo, x.lim, ⟨tb, x.a.d⟩⟩ : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HD) (frame := F4)
    case hmem =>
      simp only [KAt, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      rw [← h14, ← h15, henv3, hEnv]
      xent
    case h14 => exact h14
    case h15 => exact h15
    case hregs => exact ⟨zx32 hrax3 htb32, hdx, hltb⟩
    case hrep => exact hrep3
    case hn => exact Nat.le_trans hφ3 (Nat.le_trans hφ2 hφn)
    case htop => exact Nat.le_trans hφ3 (Nat.le_trans hφ2 hφt)
    case hlo => exact hlim
    case hneed => show x.lo.toNat + 0 + 8 ≤ (s.regs.rsp.toBitVec - 104#64).toNat; lia
    case hacc => exact hacc.of_geom hgeo3
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal'
    case hdf => rfl
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14r h15r hkept (any_dropF hm' (by xent))))
    case hret =>
    w121_cut_close w121_hcut

end Entry

end ConLecheX86.F2.Prove.F7.StructEtaFull

/-! Axiom guards. -/
