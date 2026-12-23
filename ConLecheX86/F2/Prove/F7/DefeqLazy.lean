import ConLecheX86Text.Version14
import ConLecheX86.Hand.Prove.F7.DefeqLazyCuts
import ConLecheX86.Hand.Prove.F7.DefeqLazyMid
import ConLecheX86.Hand.Prove.F7.KTailNext
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.DefeqC
import ConLecheX86.F2.Prove.F7.DefeqTie
import ConLecheX86.F2.Prove.F7.G7eCode
import ConLecheX86.Prove.F5.SpineC
import ConLecheX86.M3c.Defeq
import ConLecheX86Text.F2
import ConLecheX86.M3b.Runs
import ConLecheX86.M3a.RedLink
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F7.LeafGuardC
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.DefeqArms
import ConLecheX86.F2.Model2.U5
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.Hand.Prove.F5.HeadWalk

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.DefeqC
open ConLeche

namespace ConLecheX86.F2.Prove.F7.DefeqLazy
open_if_ns ConLecheX86.Prove

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH) (PI : KnotH → EnvV → Nat → H → H → RM Bool)
  (LDS : Bool → KnotH → EnvV → Nat → H → H → RM DeltaStepH)
  (LR : Bool → KnotH → EnvV → Nat → H → H → RM LazyResH)

/-- The writes of a stack area below a point and of the bytes above it, as one stack area. -/
theorem wrOK_join {lo r : BitVec 64} {m : Nat} (hlo : lo.toNat ≤ r.toNat) (h1 : WrOK lo (r.toNat - lo.toNat))
    (h2 : WrOK r m) : WrOK lo (r.toNat + m - lo.toNat) := by
  intro j hj
  by_cases hc : j < r.toNat - lo.toNat
  · exact h1 j hc
  · have h := h2 (j - (r.toNat - lo.toNat)) (by omega)
    have e : r.toNat + (j - (r.toNat - lo.toNat)) = lo.toNat + j := by omega
    rwa [e] at h

theorem area_up {lo b : BitVec 64} (h8 : lo.toNat + 8 ≤ b.toNat) (hb : b.toNat + 48 ≤ 2 ^ 64)
    (harea : StackArea lo (b - 8#64)) (hsw : WrOK b 48) : StackArea lo (b + 40#64) := by
  have e : (b + 40#64).toNat = b.toNat + 40 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e8 : (b - 8#64).toNat = b.toNat - 8 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  obtain ⟨-, -, hw⟩ := harea
  rw [e8, show b.toNat - 8 + 8 - lo.toNat = b.toNat - lo.toNat by omega] at hw
  refine ⟨by rw [e]; omega, by rw [e]; omega, ?_⟩
  rw [e, show b.toNat + 40 + 8 - lo.toNat = b.toNat + 48 - lo.toNat by omega]
  exact wrOK_join (by omega) hw hsw

theorem up40 {b r : BitVec 64} (hsp : b.toNat + 40 = r.toNat) (hal : b.toNat % 16 = 0) :
    r = b + 40#64 ∧ (b + 40#64).toNat = b.toNat + 40 ∧ (b + 40#64).toNat % 16 = 8 ∧ b.toNat + 48 ≤ 2 ^ 64 := by
  have hlt := r.isLt
  have e : (b + 40#64).toNat = b.toNat + 40 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  exact ⟨BitVec.eq_of_toNat_eq (by rw [e]; omega), e, by rw [e]; omega, by omega⟩

/-! ## The routine -/

theorem propIrrelSH_at (e : Bool) (k : KnotH) (fe : EnvV) :
    (fun k fe => M3c.propIrrelSHF2 k fe : KnotH → EnvV → Nat → H → H → RM Bool) k fe =
      ConLecheX86.F2.Prove.F7.PropIrrel.propIrrelP (fun fe a => M3c.proofPWLHF2 fe a) e k fe :=
  congrFun (congrFun (congrFun ConLecheX86.F2.Prove.F7.PropIrrel.propIrrelSH_eq_P e) k) fe

end ConLecheX86.F2.Prove.F7.DefeqLazy
