import ConLecheX86.F2.Prove.F11.TpdForm
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.TpdModel
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.TpdForm

open Kraken.X64

set_option linter.unusedSectionVars false

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.PartTpd
open_if_ns ConLecheX86.Prove.F11.PartTpd
noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.PartTpd

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.TargetParamsDefeq
open ConLecheX86.Prove.F11.TargetParamsDefeq (Args cells regs acc sig)

variable (T : TierI) [XHost]

/-- The whole step of the pair at `i` (the loop head's debt, once the pair is known to exist). -/
def tpdStepAt (a : Args) (fe : EnvV) (i : Nat) : RM Bool :=
  @tpdStep RState T.I a.mode fe (ConLecheX86.Prove.F11.PartTpd.dArg a) a.p.memberNames a.lv (IbList.hs a.hv) a.M.pfvs
    (ConLecheX86.Prove.F11.PartTpd.pairA a i) (ConLecheX86.Prove.F11.PartTpd.pairB a i) (rest T a fe (i + 1))

/-! ## The loop head: the pair exists, so the model's progress is a debt at the step -/

/-- At `i` below both lengths, the loop head's `Done` is `Owe` at the step of the pair at `i`. -/
theorem owe_step (a : Args) (fe : EnvV) (i : Nat) (σ0 σ : RState)
    (hA : i < a.M.ds.length) (hB : i < a.eds.length) (hdone : Done T a fe σ0 i σ) :
    Owe T a fe σ0 (tpdStepAt T a fe i) σ := by
  have eA : ConLecheX86.Prove.F11.PartTpd.pairA a i = a.M.ds[i] := by
    simp only [ConLecheX86.Prove.F11.PartTpd.pairA, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hA, Option.getD_some]
  have eB : ConLecheX86.Prove.F11.PartTpd.pairB a i = a.eds[i] := by
    simp only [ConLecheX86.Prove.F11.PartTpd.pairB, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hB, Option.getD_some]
  intro v σ' hrun
  refine hdone v σ' ?_
  unfold rest
  rw [@tpd_drop_succ RState T.I _ _ _ _ _ _ _ _ _ _ hA hB, ← eA, ← eB]
  exact hrun

/-! ## The four closedness calls: the pass and the reject of each -/

theorem owe_A1 (a : Args) (fe : EnvV) (i : Nat) (σ0 σ σ' : RState)
    (hb : @bvarB RState T.I coreWalkFuel (ConLecheX86.Prove.F11.PartTpd.pairA a i) σ = .ok (0, σ'))
    (h : Owe T a fe σ0 (tpdStepAt T a fe i) σ) : Owe T a fe σ0 (restA1 T a fe i) σ' := by
  intro v σ'' hrun
  refine h v σ'' ?_
  unfold tpdStepAt tpdStep
  rw [AM.bind_ok hb]
  simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
  exact hrun

theorem ans_A1 (a : Args) (fe : EnvV) (i : Nat) (σ0 σ σ' : RState) (r : Nat)
    (hb : @bvarB RState T.I coreWalkFuel (ConLecheX86.Prove.F11.PartTpd.pairA a i) σ = .ok (r, σ')) (hr : r ≠ 0)
    (h : Owe T a fe σ0 (tpdStepAt T a fe i) σ) :
    ConLecheX86.F2.Prove.F11.TargetParamsDefeq.model T a fe σ0 = .ok (false, σ') := by
  refine h false σ' ?_
  unfold tpdStepAt tpdStep
  rw [AM.bind_ok hb]
  simp only [bne_iff_ne, ne_eq, hr, not_false_eq_true]
  rfl

theorem owe_A2 (a : Args) (fe : EnvV) (i : Nat) (σ0 σ σ' : RState)
    (hb : @bvarB RState T.I coreWalkFuel (ConLecheX86.Prove.F11.PartTpd.pairB a i) σ = .ok (0, σ'))
    (h : Owe T a fe σ0 (restA1 T a fe i) σ) : Owe T a fe σ0 (restA2 T a fe i) σ' := by
  intro v σ'' hrun
  refine h v σ'' ?_
  unfold restA1
  rw [AM.bind_ok hb]
  simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
  exact hrun

theorem ans_A2 (a : Args) (fe : EnvV) (i : Nat) (σ0 σ σ' : RState) (r : Nat)
    (hb : @bvarB RState T.I coreWalkFuel (ConLecheX86.Prove.F11.PartTpd.pairB a i) σ = .ok (r, σ')) (hr : r ≠ 0)
    (h : Owe T a fe σ0 (restA1 T a fe i) σ) :
    ConLecheX86.F2.Prove.F11.TargetParamsDefeq.model T a fe σ0 = .ok (false, σ') := by
  refine h false σ' ?_
  unfold restA1
  rw [AM.bind_ok hb]
  simp only [bne_iff_ne, ne_eq, hr, not_false_eq_true]
  rfl

theorem owe_A3 (a : Args) (fe : EnvV) (i : Nat) (σ0 σ σ' : RState) (r : Nat)
    (hf : @fvarB RState T.I coreWalkFuel (ConLecheX86.Prove.F11.PartTpd.pairA a i) σ = .ok (r, σ')) (hr : r ≤ a.M.pfvs.length)
    (h : Owe T a fe σ0 (restA2 T a fe i) σ) : Owe T a fe σ0 (restA3 T a fe i) σ' := by
  intro v σ'' hrun
  refine h v σ'' ?_
  unfold restA2
  rw [AM.bind_ok hf]
  simp only [Nat.not_lt.mpr hr, ite_false]
  exact hrun

theorem ans_A3 (a : Args) (fe : EnvV) (i : Nat) (σ0 σ σ' : RState) (r : Nat)
    (hf : @fvarB RState T.I coreWalkFuel (ConLecheX86.Prove.F11.PartTpd.pairA a i) σ = .ok (r, σ')) (hr : ¬ r ≤ a.M.pfvs.length)
    (h : Owe T a fe σ0 (restA2 T a fe i) σ) :
    ConLecheX86.F2.Prove.F11.TargetParamsDefeq.model T a fe σ0 = .ok (false, σ') := by
  refine h false σ' ?_
  unfold restA2
  rw [AM.bind_ok hf]
  simp only [Nat.not_le.mp hr]
  rfl

theorem owe_A4 (a : Args) (fe : EnvV) (i : Nat) (σ0 σ σ' : RState) (r : Nat)
    (hf : @fvarB RState T.I coreWalkFuel (ConLecheX86.Prove.F11.PartTpd.pairB a i) σ = .ok (r, σ')) (hr : r ≤ a.M.pfvs.length)
    (h : Owe T a fe σ0 (restA3 T a fe i) σ) : Owe T a fe σ0 (tpdRestAt T a fe i) σ' := by
  intro v σ'' hrun
  refine h v σ'' ?_
  unfold restA3
  rw [AM.bind_ok hf]
  simp only [hr, decide_true]
  exact hrun

theorem ans_A4 (a : Args) (fe : EnvV) (i : Nat) (σ0 σ σ' : RState) (r : Nat)
    (hf : @fvarB RState T.I coreWalkFuel (ConLecheX86.Prove.F11.PartTpd.pairB a i) σ = .ok (r, σ')) (hr : ¬ r ≤ a.M.pfvs.length)
    (h : Owe T a fe σ0 (restA3 T a fe i) σ) :
    ConLecheX86.F2.Prove.F11.TargetParamsDefeq.model T a fe σ0 = .ok (false, σ') := by
  refine h false σ' ?_
  unfold restA3
  rw [AM.bind_ok hf]
  simp only [hr, decide_false]
  rfl

end
end ConLecheX86.F2.Prove.F11.PartTpd
