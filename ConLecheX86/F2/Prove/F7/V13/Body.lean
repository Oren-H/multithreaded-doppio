import ConLecheX86.F2.Prove.F7.V13.BodyPlain
import ConLecheX86.F2.Prove.F7.V13.BodyEager

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.DefeqC

namespace ConLecheX86.F2.Prove.F7.V13.BodyM
open_if_ns ConLecheX86.Prove
open ConLecheX86.F2.Prove.F7.DefeqBody (t1T t2T hitA hitB secT body_t1 body_sec t1_none t1_some t2_none t2_some sec_t2 sec_lazy hitA_true hitA_false hitA_none hitB_true hitB_false hitB_none fv_true2 fv_false2 tower_ne tower_eq on_none on_some ob_none eq32 ne32 sub40_add add40_lits MidPre MidMem mid_ret)
variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)
  (PI : KnotH → EnvV → Nat → H → H → RM Bool) (LDS : Bool → KnotH → EnvV → Nat → H → H → RM DeltaStepH)
  (LR : Bool → KnotH → EnvV → Nat → H → H → RM LazyResH)

/-- **`defeq_body` meets its contract** on every host that holds its code, at every placement, for every proof-irrelevance test
`PI` and lazy-delta step `LDS`: the knot's entries at rank `n` (`whnf` is called), the leaves at `fuelTop` with a `need` that
fits the slack, `defeq_lazy` for two different handles over the same generic chain. -/
theorem defeqBody_meets_code {k : Nat} (hk : XInfixAt DefeqBody.code k) (n : Nat) (hK : KnotMeets V K n)
    {nt nf na : Nat} (hnt : nt + 512 ≤ cStackSlack) (hnf : nf + 512 ≤ cStackSlack) (hna : na + 512 ≤ cStackSlack)
    (hct : (CtorT.ctorTargetNK V nt).Meets 0 (Kraken.Labels.label! "defeq_ctor_target"))
    (hcf : (ctorTargetK V nf).Meets 0 (Kraken.Labels.label! "defeq_ctor_target_fv"))
    (hca : (ctorAgainstK V na).Meets 0 (Kraken.Labels.label! "defeq_ctor_against"))
    (hlz : (armNeC V K (fun e k fe => M3c.defeqLazyLHF2 e k fe (PI k fe) (LDS e k fe) (LR e k fe)) n).Meets 0
      (Kraken.Labels.label! "defeq_lazy")) :
    (armNeC V K (fun e k fe => M3c.defeqBodyLH e k fe (M3c.defeqLazyLHF2 e k fe (PI k fe) (LDS e k fe) (LR e k fe))) n).Meets 0
      (Kraken.Labels.label! "defeq_body") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  simp only [armNeC, rmC, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, BitVec.sub_zero,
    memRegion_zero, emp_sepConj] at hmem
  exact (cuts V K PI LDS LR n x R ra t).runs_label
    (fun
      | .entry => r_entry V K PI LDS LR hk n hlz x R ra t
      | .full false => Plain.r_full V K PI LDS LR hk n hK hnt hna hct hca x R ra t
      | .full true => Eager.r_full V K PI LDS LR hk n hK hnf hna hcf hca x R ra t
      | .second false x' σ' φ' => Plain.r_second V K PI LDS LR hk n hK hnt hna hct hca x R ra t x' σ' φ'
      | .second true x' σ' φ' => Eager.r_second V K PI LDS LR hk n hK hnf hna hcf hca x R ra t x' σ' φ'
      | .lazy false x' σ' φ' a' b' => Plain.r_lazy V K PI LDS LR hk n hlz x R ra t x' σ' φ' a' b' hacc.2.2 hal
      | .lazy true x' σ' φ' a' b' => Eager.r_lazy V K PI LDS LR hk n hlz x R ra t x' σ' φ' a' b' hacc.2.2 hal)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

/-- **`defeq_body` meets the arm of the knot's comparison body for two different handles**: `defeqBody_meets_code` at the knot's
proof-irrelevance test `propIrrelSHF2 k fe`, for any step `LDS` and any loop `LR`. -/
theorem defeq_body_meets_code {k : Nat} (hk : XInfixAt DefeqBody.code k) (n : Nat) (hK : KnotMeets V K n)
    {nt nf na : Nat} (hnt : nt + 512 ≤ cStackSlack) (hnf : nf + 512 ≤ cStackSlack) (hna : na + 512 ≤ cStackSlack)
    (hct : (CtorT.ctorTargetNK V nt).Meets 0 (Kraken.Labels.label! "defeq_ctor_target"))
    (hcf : (ctorTargetK V nf).Meets 0 (Kraken.Labels.label! "defeq_ctor_target_fv"))
    (hca : (ctorAgainstK V na).Meets 0 (Kraken.Labels.label! "defeq_ctor_against"))
    (hlz : (armNeC V K (fun e k fe => M3c.defeqLazyLHF2 e k fe (M3c.propIrrelSHF2 k fe) (LDS e k fe) (LR e k fe)) n).Meets 0
      (Kraken.Labels.label! "defeq_lazy")) :
    (armNeC V K (fun e k fe => M3c.defeqBodyLH e k fe (M3c.defeqLazyLHF2 e k fe (M3c.propIrrelSHF2 k fe) (LDS e k fe) (LR e k fe)))
      n).Meets 0 (Kraken.Labels.label! "defeq_body") :=
  defeqBody_meets_code V K (fun k fe => M3c.propIrrelSHF2 k fe) LDS LR hk n hK
    hnt hnf hna hct hcf hca hlz

end ConLecheX86.F2.Prove.F7.V13.BodyM
