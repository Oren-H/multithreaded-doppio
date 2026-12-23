import ConLecheX86.F2.Prove.F7.M2c.Cuts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.M2c.Code
import ConLecheX86.F2.Prove.F7.MajorC
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLeche
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.M2c
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.M2c

open_if_ns ConLecheX86.F2.Prove.F7

section Runs

variable {fe : EnvV} {e : Bool} {k : KnotH} {d : Nat} {c : Handle} {isK : Bool} {rules : List RecRuleH}
  {major : Handle} {σ σ₁ : RState} {v : MajorViewH}

theorem findC_run (fe : EnvV) (n : Handle) (σ : RState) :
    Red.findC fe n σ = .ok (fe.findV σ.store n, σ) := rfl

theorem findTable_run (fe : EnvV) (n : Handle) (σ : RState) :
    Red.findTable fe n σ = .ok (fe.findTableV σ.store n, σ) := rfl

/-- The major is a constructor application: the view is the answer. -/
theorem mtc_ctor (h1 : ctorViewH fe major σ = .ok (v, σ₁)) (hv : v.isCtor = true) :
    majorToCtorHF2 fe e k d c isK rules major σ = .ok (v, σ₁) := by
  unfold majorToCtorHF2
  rw [RM.bind_ok h1]
  simp only [hv, if_true]
  rfl

/-- Not one rule: stuck. -/
theorem mtc_rules (h1 : ctorViewH fe major σ = .ok (v, σ₁)) (hv : v.isCtor = false)
    (hr : ∀ rl, rules ≠ [rl]) : majorToCtorHF2 fe e k d c isK rules major σ = .ok (.stuck major, σ₁) := by
  unfold majorToCtorHF2
  rw [RM.bind_ok h1]
  simp only [hv]
  match rules, hr with
  | [], _ => rfl
  | [rl], hr => exact absurd rfl (hr rl)
  | _ :: _ :: _, _ => rfl

/-- The rule's constructor is not a constructor of the view: stuck. -/
theorem mtc_noCtor {rl : RecRuleH} (h1 : ctorViewH fe major σ = .ok (v, σ₁)) (hv : v.isCtor = false)
    (hf : ∀ cvj cnP cnF T, fe.findV σ₁.store rl.ctor ≠ some (.ctorInfo cvj cnP cnF T)) :
    majorToCtorHF2 fe e k d c isK [rl] major σ = .ok (.stuck major, σ₁) := by
  unfold majorToCtorHF2
  rw [RM.bind_ok h1]
  simp only [hv, Bool.false_eq_true, if_false]
  rw [RM.bind_ok (findC_run fe rl.ctor σ₁)]
  revert hf
  cases fe.findV σ₁.store rl.ctor with
  | none => intro _; rfl
  | some ciF2 =>
    intro hf
    cases ciF2 with
    | ctorInfo cvj cnP cnF T => exact absurd rfl (hf cvj cnP cnF T)
    | _ => rfl

/-- The constructor's type is not an inductive type of the view: stuck. -/
theorem mtc_noInd {rl : RecRuleH} {cvj : CValH} {cnP cnF : Nat} {T : Handle}
    (h1 : ctorViewH fe major σ = .ok (v, σ₁)) (hv : v.isCtor = false)
    (hf1 : fe.findV σ₁.store rl.ctor = some (.ctorInfo cvj cnP cnF T))
    (hf : ∀ cvT caps, fe.findV σ₁.store T ≠ some (.indInfo cvT caps)) :
    majorToCtorHF2 fe e k d c isK [rl] major σ = .ok (.stuck major, σ₁) := by
  unfold majorToCtorHF2
  rw [RM.bind_ok h1]
  simp only [hv, Bool.false_eq_true, if_false]
  rw [RM.bind_ok (findC_run fe rl.ctor σ₁)]
  simp only [hf1]
  rw [RM.bind_ok (findC_run fe T σ₁)]
  revert hf
  cases fe.findV σ₁.store T with
  | none => intro _; rfl
  | some ciF2 =>
    intro hf
    cases ciF2 with
    | indInfo cvT caps => exact absurd rfl (hf cvT caps)
    | _ => rfl

/-- The K recursor: the K rescue (`kTail`) from the state after the view. -/
theorem mtc_K {rl : RecRuleH} {cvj : CValH} {cnP cnF : Nat} {T : Handle} {cvT : CValH} {caps : IndCapsH}
    (h1 : ctorViewH fe major σ = .ok (v, σ₁)) (hv : v.isCtor = false)
    (hf1 : fe.findV σ₁.store rl.ctor = some (.ctorInfo cvj cnP cnF T))
    (hf2 : fe.findV σ₁.store T = some (.indInfo cvT caps)) :
    majorToCtorHF2 fe e k d c true [rl] major σ = kTail fe e k d major rl.ctor cvj cnP T σ₁ := by
  unfold majorToCtorHF2
  rw [RM.bind_ok h1]
  simp only [hv, Bool.false_eq_true, if_false]
  rw [RM.bind_ok (findC_run fe rl.ctor σ₁)]
  simp only [hf1]
  rw [RM.bind_ok (findC_run fe T σ₁)]
  simp only [hf2, if_true]
  rfl

/-- Not K: the η test with the table of `T` (`etaOr`). -/
theorem mtc_notK {rl : RecRuleH} {cvj : CValH} {cnP cnF : Nat} {T : Handle} {cvT : CValH} {caps : IndCapsH}
    (h1 : ctorViewH fe major σ = .ok (v, σ₁)) (hv : v.isCtor = false)
    (hf1 : fe.findV σ₁.store rl.ctor = some (.ctorInfo cvj cnP cnF T))
    (hf2 : fe.findV σ₁.store T = some (.indInfo cvT caps)) :
    majorToCtorHF2 fe e k d c false [rl] major σ =
      etaOr fe k d major rl.ctor cvj T cvT caps (fe.findTableV σ₁.store T) σ₁ := by
  unfold majorToCtorHF2
  rw [RM.bind_ok h1]
  simp only [hv, Bool.false_eq_true, if_false]
  rw [RM.bind_ok (findC_run fe rl.ctor σ₁)]
  simp only [hf1]
  rw [RM.bind_ok (findC_run fe T σ₁)]
  simp only [hf2, Bool.false_eq_true, if_false]
  rw [RM.bind_ok (findTable_run fe T σ₁)]
  rfl

end Runs

end ConLecheX86.F2.Prove.F7.M2c
