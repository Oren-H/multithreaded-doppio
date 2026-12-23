import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.Prove.F7.G7eCode
import ConLecheX86Text.F2
import ConLecheX86.M3c.Defeq
import ConLecheX86.M3a.Shared
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.StuckIrrel
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7.StuckIrrel

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- `proof_irrel`'s model in the arm order. -/
noncomputable abbrev proofIrrelA : Bool → KnotH → EnvV → Nat → Handle → Handle → RM Bool :=
  fun e k fe d a b => ConLecheX86.Model.proofIrrelHF2 fe e k d a b

inductive Cut | entry

def cuts (n : Nat) (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "stuck_irrel"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (armC V K M3c.stuckIrrelHF2 n).args x s ∧
        (armC V K M3c.stuckIrrelHF2 n).acc x s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells V x.S x.B x.x ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗
          ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
          R))
  meas
    | .entry => fun _ => 0

/-- The model's tail after each step (`stuckIrrelH`'s `else` branches). -/
noncomputable def tl5 (e : Bool) (k : KnotH) (fe : EnvV) (d : Nat) (a b : Handle) : RM Bool :=
  ConLecheX86.Model.proofIrrelHF2 fe e k d a b
noncomputable def tl4 (e : Bool) (k : KnotH) (fe : EnvV) (d : Nat) (a b : Handle) : RM Bool := do
  if ← M3c.structUnitCertHF2 e k fe d a b then pure true else tl5 e k fe d a b
noncomputable def tl3 (e : Bool) (k : KnotH) (fe : EnvV) (d : Nat) (a b : Handle) : RM Bool := do
  if ← M3c.structEtaCertHF2 e k fe d b a then pure true else tl4 e k fe d a b
noncomputable def tl2 (e : Bool) (k : KnotH) (fe : EnvV) (d : Nat) (a b : Handle) : RM Bool := do
  if ← M3c.structEtaCertHF2 e k fe d a b then pure true else tl3 e k fe d a b
noncomputable def tl1 (e : Bool) (k : KnotH) (fe : EnvV) (d : Nat) (a b : Handle) : RM Bool := do
  if ← M3c.recEtaCertHF2 e k fe d b a then pure true else tl2 e k fe d a b

omit [XHost] in
theorem stuck_eq (e : Bool) (k : KnotH) (fe : EnvV) (d : Nat) (a b : Handle) :
    M3c.stuckIrrelHF2 e k fe d a b = (do if ← M3c.recEtaCertHF2 e k fe d a b then pure true else tl1 e k fe d a b) :=
  rfl

/-- **The return** of `stuck_irrel` (the frame of three pushed words given back to the stack area). -/
theorem si_ret {n : Nat} {x : KArgs V HHD} {R : SepProp} {ra : Int64} {t s st : MachineData}
    (v : Bool) (σ' : RState) (x' : KImg V) (φ' : Nat) {w1 w2 w3 : BitVec 64}
    (hsp : s.regs.rsp = t.regs.rsp) (h24 : x.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hM : M3c.stuckIrrelHF2 x.e (K x.fe n x.e) x.fe x.a.d x.a.a x.a.b x.σ = .ok (v, σ'))
    (hrax : st.regs.rax.toBitVec.toNat = v.toNat)
    (hrep : KRep V x.fe x' σ') (hgeo : KGeom V x.x x') (hext : x.σ.store.Ext σ'.store) (hφ : φ' ≤ x.φ) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img)
    (hm : st.dmem ⊨ KCells V x.S x.B x' ∗ ((x.S + 56#64) ↦₆₄ x.lim ∗ (x.S + 64#64) ↦₆₄ BitVec.ofNat 64 φ' ∗
        (x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat) ∗
      memRegion x.lo ((s.regs.rsp.toBitVec - 24#64).toNat - x.lo.toNat) ∗ ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ w1) ∗
      ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ w2) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ w3) ∗
      (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R) :
    (armC V K M3c.stuckIrrelHF2 n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret V v σ' x' φ' (by rw [hrsp, hsp]) hdf hsaved hkept ⟨hM, hrax, hrep, hgeo, hext, hφ, hext_pk⟩ ?_
  rw [← hsp, frame3 h24]
  have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _)))))))) hm
  simp only [KnotWords, LimitCell, FuelCell, TowerCell, sigHHDB, emp_sepConj]
  xsep hm'

theorem r_entry {k : Nat} (hk : XInfixAt StuckIrrel.code k) (n : Nat)
    (hrec : (armC V K M3c.recEtaCertHF2 n).Meets 0 (Kraken.Labels.label! "rec_eta_cert"))
    (hse : (armC V K M3c.structEtaCertHF2 n).Meets 0 (Kraken.Labels.label! "struct_eta_cert"))
    (hsu : (armC V K M3c.structUnitCertHF2 n).Meets 0 (Kraken.Labels.label! "struct_unit_cert"))
    (hpi : (armC V K proofIrrelA n).Meets 0 (Kraken.Labels.label! "proof_irrel"))
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V K n x R ra t).Region ((armC V K M3c.stuckIrrelHF2 n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hdx, hla, hlb⟩, hrep, hφn, hφt, hlim, -⟩,
    ⟨hacc, -, harea⟩⟩ := hpre
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  rw [← h14]
  xrun hk
  case ht =>
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end V Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
      (any_absorb (any_frame hm))
  case h.hf =>
    rename_i hg
    have hge : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hg; exact hg
    have h24 : x.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlim; omega
    have h32 : x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlim; omega
    rw [memRegion_split_below (n := 24) h24]
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 24) (by omega)
    have hr24 : (s.regs.rsp.toBitVec - 24#64).toNat = s.regs.rsp.toBitVec.toNat - 24 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hneed' : x.lo.toNat + sigHHDB.need + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat := by
      show x.lo.toNat + 0 + 8 ≤ _; omega
    have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 24#64 - 8#64) := by
      have := harea.below (n := 32) h32
      rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 24#64 - 8#64 by bv_omega] at this
    have hal' : (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0 := by omega
    xrun hk
    xcallK hrec with x (frame := F1)
    case hmem =>
      simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [← h14, hr24]
      xent
    case h14 => exact h14
    case h15 => exact h15
    case hregs => exact ⟨hdi, hsi, hdx, hla, hlb⟩
    case hrep => exact hrep
    case hn => exact hφn
    case htop => exact hφt
    case hlo => exact hlim
    case hneed => exact hneed'
    case hacc => exact hacc
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal'
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
        (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
    case hret =>
      intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
      have hG1 : KGeom V x.x x1 := hgeo1
      have hX1 : x.σ.store.Ext σ1.store := hext1
      have hX1_pk := hext1_pk
      have hΦ1 : φ1 ≤ x.φ := hφ1
      xrun hk
      rotate_left
      · rename_i hb
        have hv := resB_true hres1 hb
        subst hv
        xend
        exact si_ret V K true σ1 x1 φ1 hsp h24 rfl (by first | rfl | exact hdf) hsaved hkept
          ((congrFun (stuck_eq ..) x.σ).trans (RM.ite_true hm1)) rfl hrep1 hG1 hX1 hΦ1 hX1_pk hm
      rename_i hb
      have hv := resB_false hres1 hb
      subst hv
      have hM1 := (congrFun (stuck_eq ..) x.σ).trans (RM.ite_false hm1)
      xcallK hrec with { x with x := x1, σ := σ1, φ := φ1, a := ⟨x.a.b, x.a.a, x.a.d⟩ } (frame := F2)
      case hmem =>
        simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
        xent
      case h14 => exact h14
      case h15 => exact h15
      case hregs => exact ⟨(zx32 hsi hb32), (zx32 hdi ha32), hdx, (hlb.ext hX1), (hla.ext hX1)⟩
      case hrep => exact hrep1
      case hn => exact (Nat.le_trans hΦ1 hφn)
      case htop => exact (Nat.le_trans hΦ1 hφt)
      case hlo => exact hlim
      case hneed => exact hneed'
      case hacc => exact (hacc.of_geom hG1)
      case hxacc => trivial
      case harea => exact harea'
      case hal => exact hal'
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
          (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
      case hret =>
        intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
        simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
        have hG2 : KGeom V x.x x2 := hG1.trans hgeo2
        have hX2 : x.σ.store.Ext σ2.store := hX1.trans hext2
        have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 hext2 hX1_pk hext2_pk)
        have hΦ2 : φ2 ≤ x.φ := Nat.le_trans hφ2 hΦ1
        xrun hk
        rotate_left
        · rename_i hb
          have hv := resB_true hres2 hb
          subst hv
          xend
          exact si_ret V K true σ2 x2 φ2 hsp h24 rfl (by first | rfl | exact hdf) hsaved hkept
            (hM1.trans (RM.ite_true hm2)) rfl hrep2 hG2 hX2 hΦ2 hX2_pk hm
        rename_i hb
        have hv := resB_false hres2 hb
        subst hv
        have hM2 := hM1.trans (RM.ite_false hm2)
        xcallK hse with { x with x := x2, σ := σ2, φ := φ2, a := x.a } (frame := F3)
        case hmem =>
          simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
          xent
        case h14 => exact h14
        case h15 => exact h15
        case hregs => exact ⟨(zx32 hdi ha32), (zx32 hsi hb32), hdx, (hla.ext hX2), (hlb.ext hX2)⟩
        case hrep => exact hrep2
        case hn => exact (Nat.le_trans hΦ2 hφn)
        case htop => exact (Nat.le_trans hΦ2 hφt)
        case hlo => exact hlim
        case hneed => exact hneed'
        case hacc => exact (hacc.of_geom hG2)
        case hxacc => trivial
        case harea => exact harea'
        case hal => exact hal'
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
            (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
        case hret =>
          intro s3 v3 σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
          simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
          have hG3 : KGeom V x.x x3 := hG2.trans hgeo3
          have hX3 : x.σ.store.Ext σ3.store := hX2.trans hext3
          have hX3_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hext3 hX2_pk hext3_pk)
          have hΦ3 : φ3 ≤ x.φ := Nat.le_trans hφ3 hΦ2
          xrun hk
          rotate_left
          · rename_i hb
            have hv := resB_true hres3 hb
            subst hv
            xend
            exact si_ret V K true σ3 x3 φ3 hsp h24 rfl (by first | rfl | exact hdf) hsaved hkept
              (hM2.trans (RM.ite_true hm3)) rfl hrep3 hG3 hX3 hΦ3 hX3_pk hm
          rename_i hb
          have hv := resB_false hres3 hb
          subst hv
          have hM3 := hM2.trans (RM.ite_false hm3)
          xcallK hse with { x with x := x3, σ := σ3, φ := φ3, a := ⟨x.a.b, x.a.a, x.a.d⟩ } (frame := F4)
          case hmem =>
            simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
            xent
          case h14 => exact h14
          case h15 => exact h15
          case hregs => exact ⟨(zx32 hsi hb32), (zx32 hdi ha32), hdx, (hlb.ext hX3), (hla.ext hX3)⟩
          case hrep => exact hrep3
          case hn => exact (Nat.le_trans hΦ3 hφn)
          case htop => exact (Nat.le_trans hΦ3 hφt)
          case hlo => exact hlim
          case hneed => exact hneed'
          case hacc => exact (hacc.of_geom hG3)
          case hxacc => trivial
          case harea => exact harea'
          case hal => exact hal'
          case hdf => first | rfl | exact hdf
          case hend =>
            intro ra' a' s' hg' hm'
            exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
              (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
          case hret =>
            intro s4 v4 σ4 x4 φ4 hm4 hres4 hrep4 hgeo4 hext4 hφ4 hext4_pk
            simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
            have hG4 : KGeom V x.x x4 := hG3.trans hgeo4
            have hX4 : x.σ.store.Ext σ4.store := hX3.trans hext4
            have hX4_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX3 hext4 hX3_pk hext4_pk)
            have hΦ4 : φ4 ≤ x.φ := Nat.le_trans hφ4 hΦ3
            xrun hk
            rotate_left
            · rename_i hb
              have hv := resB_true hres4 hb
              subst hv
              xend
              exact si_ret V K true σ4 x4 φ4 hsp h24 rfl (by first | rfl | exact hdf) hsaved hkept
                (hM3.trans (RM.ite_true hm4)) rfl hrep4 hG4 hX4 hΦ4 hX4_pk hm
            rename_i hb
            have hv := resB_false hres4 hb
            subst hv
            have hM4 := hM3.trans (RM.ite_false hm4)
            xcallK hsu with { x with x := x4, σ := σ4, φ := φ4, a := x.a } (frame := F5)
            case hmem =>
              simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
              xent
            case h14 => exact h14
            case h15 => exact h15
            case hregs => exact ⟨(zx32 hdi ha32), (zx32 hsi hb32), hdx, (hla.ext hX4), (hlb.ext hX4)⟩
            case hrep => exact hrep4
            case hn => exact (Nat.le_trans hΦ4 hφn)
            case htop => exact (Nat.le_trans hΦ4 hφt)
            case hlo => exact hlim
            case hneed => exact hneed'
            case hacc => exact (hacc.of_geom hG4)
            case hxacc => trivial
            case harea => exact harea'
            case hal => exact hal'
            case hdf => first | rfl | exact hdf
            case hend =>
              intro ra' a' s' hg' hm'
              exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
                (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
            case hret =>
              intro s5 v5 σ5 x5 φ5 hm5 hres5 hrep5 hgeo5 hext5 hφ5 hext5_pk
              simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
              have hG5 : KGeom V x.x x5 := hG4.trans hgeo5
              have hX5 : x.σ.store.Ext σ5.store := hX4.trans hext5
              have hX5_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX4 hext5 hX4_pk hext5_pk)
              have hΦ5 : φ5 ≤ x.φ := Nat.le_trans hφ5 hΦ4
              xrun hk
              rotate_left
              · rename_i hb
                have hv := resB_true hres5 hb
                subst hv
                xend
                exact si_ret V K true σ5 x5 φ5 hsp h24 rfl (by first | rfl | exact hdf) hsaved hkept
                  (hM4.trans (RM.ite_true hm5)) rfl hrep5 hG5 hX5 hΦ5 hX5_pk hm
              rename_i hb
              have hv := resB_false hres5 hb
              subst hv
              have hM5 := hM4.trans (RM.ite_false hm5)
              xcallK hpi with { x with x := x5, σ := σ5, φ := φ5, a := x.a } (frame := F6)
              case hmem =>
                simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
                xent
              case h14 => exact h14
              case h15 => exact h15
              case hregs => exact ⟨(zx32 hdi ha32), (zx32 hsi hb32), hdx, (hla.ext hX5), (hlb.ext hX5)⟩
              case hrep => exact hrep5
              case hn => exact (Nat.le_trans hΦ5 hφn)
              case htop => exact (Nat.le_trans hΦ5 hφt)
              case hlo => exact hlim
              case hneed => exact hneed'
              case hacc => exact (hacc.of_geom hG5)
              case hxacc => trivial
              case harea => exact harea'
              case hal => exact hal'
              case hdf => first | rfl | exact hdf
              case hend =>
                intro ra' a' s' hg' hm'
                exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
                  (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
              case hret =>
                intro s6 v6 σ6 x6 φ6 hm6 hres6 hrep6 hgeo6 hext6 hφ6 hext6_pk
                simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
                have hG6 : KGeom V x.x x6 := hG5.trans hgeo6
                have hX6 : x.σ.store.Ext σ6.store := hX5.trans hext6
                have hX6_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX5 hext6 hX5_pk hext6_pk)
                have hΦ6 : φ6 ≤ x.φ := Nat.le_trans hφ6 hΦ5
                xrun hk
                xend
                exact si_ret V K v6 σ6 x6 φ6 hsp h24 rfl (by first | rfl | exact hdf) hsaved hkept
                  (hM5.trans hm6) hres6 hrep6 hG6 hX6 hΦ6 hX6_pk hm

/-- **`stuck_irrel` meets its contract** on every host that holds its code, at every placement `k`, when the code at
its four callees meets their contracts at the same rank. -/
theorem stuckIrrel_meets_code {k : Nat} (hk : XInfixAt StuckIrrel.code k) (n : Nat)
    (hrec : (armC V K M3c.recEtaCertHF2 n).Meets 0 (Kraken.Labels.label! "rec_eta_cert"))
    (hse : (armC V K M3c.structEtaCertHF2 n).Meets 0 (Kraken.Labels.label! "struct_eta_cert"))
    (hsu : (armC V K M3c.structUnitCertHF2 n).Meets 0 (Kraken.Labels.label! "struct_unit_cert"))
    (hpi : (armC V K proofIrrelA n).Meets 0 (Kraken.Labels.label! "proof_irrel")) :
    (armC V K M3c.stuckIrrelHF2 n).Meets 0 (Kraken.Labels.label! "stuck_irrel") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  simp only [armC, rmC, KnotWords, LimitCell, FuelCell, TowerCell, sigHHDB, BitVec.ofNat_eq_ofNat, BitVec.sub_zero,
    memRegion_zero, emp_sepConj] at hmem
  exact (cuts V K n x R ra t).runs_label (fun | .entry => r_entry V K hk n hrec hse hsu hpi x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

omit [XHost] in
theorem code_eq_text_rec : StuckIrrel.code = ConLecheX86.Text.F2.fn.stuck_irrel := by rfl

/-- **`stuck_irrel` meets its contract.** The code the reader reads from the pinned text of `stuck_irrel`,
placed anywhere in any host program, meets `armC V K stuckIrrelH n` whenever the code at `rec_eta_cert`, `struct_eta_cert`, `struct_unit_cert` and
`proof_irrel` meets theirs at the same rank: for every model state the bytes stand for (`KRep`) and every pair of
live expression handles `a`, `b` in `rdi`, `rsi` and depth `d` in `rdx`, the call returns `rax` = the value of
`stuckIrrelH eager (K fe n eager) fe d a b` with the new state's image in memory, or ends at a give-up. -/
theorem stuck_irrel_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.stuck_irrel k) (n : Nat)
    (hrec : (armC V K M3c.recEtaCertHF2 n).Meets 0 (Kraken.Labels.label! "rec_eta_cert"))
    (hse : (armC V K M3c.structEtaCertHF2 n).Meets 0 (Kraken.Labels.label! "struct_eta_cert"))
    (hsu : (armC V K M3c.structUnitCertHF2 n).Meets 0 (Kraken.Labels.label! "struct_unit_cert"))
    (hpi : (armC V K proofIrrelA n).Meets 0 (Kraken.Labels.label! "proof_irrel")) :
    (armC V K M3c.stuckIrrelHF2 n).Meets 0 (Kraken.Labels.label! "stuck_irrel") :=
  stuckIrrel_meets_code V K (code_eq_text_rec ▸ hk) n hrec hse hsu hpi

end ConLecheX86.F2.Prove.F7.StuckIrrel
