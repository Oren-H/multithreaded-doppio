import ConLecheX86.M4b.GenRec
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.M3b.Runs
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P7
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P7

/-- The domain test of `classRuleCheck`: resolves at `fe` and names none of `pushed`. -/
noncomputable def domOk (I : IndCtx RState) (fe : EnvV) (pushed : List Handle) (b : Handle) : RM Bool := do
  if ← @constsResolveFFastF2 RState I fe b then pure !(← @mentionsAnyConst RState I pushed b) else pure false

theorem rc_run {I : IndCtx RState} {mode : ConLeche.CheckMode} {fe : EnvV} {pushed : List Handle} {cvR : CValH}
    {n : Nat} {gen : Handle} {s0 s1 s2 s3 s4 s5 : RState} {ty : Handle} {rbs : List Handle} {body : Handle}
    (hA : @looseBVarsBoundedFast RState I coreWalkFuel 0 gen s0 = .ok (true, s0))
    (hB : @hasFvarFast RState I coreWalkFuel gen s0 = .ok (false, s0))
    (hC : @allLevelParamsDefined RState I cvR.levelParams gen s0 = .ok (true, s1))
    (hD : @constsResolveFFastF2 RState I fe gen s1 = .ok (true, s2))
    (hI : @inferTypeCore RState I mode fe checkFuel 0 gen s2 = .ok (ty, s3))
    (hS : @stripLams RState I n gen s3 = .ok (some (rbs, body), s4))
    (hAll : rbs.allM (domOk I fe pushed) s4 = .ok (true, s5)) :
    @classRuleCheckF2 RState I mode fe pushed cvR n gen s0 = .ok ((), s5) := by
  unfold classRuleCheckF2
  rw [RM.bind_ok hA]
  try dsimp only
  try rw [ite_eq_left rfl]
  rw [RM.bind_ok hB]
  try dsimp only
  try rw [ite_eq_right Bool.false_ne_true]
  rw [RM.bind_ok hC]
  try dsimp only
  try rw [ite_eq_left rfl]
  rw [RM.bind_ok hD]
  try dsimp only
  try rw [ite_eq_left rfl]
  rw [RM.bind_ok hI]
  try dsimp only
  rw [RM.bind_ok (show (flushCaches : AM RState Unit) s3 = .ok ((), s3) from rfl)]
  try dsimp only
  rw [RM.bind_ok hS]
  try dsimp only
  refine (RM.bind_ok hAll).trans ?_
  rfl

/-- **The domains done after `i`**: every run of the test on the rest from `σi` is a run on all from `σ0`. -/
def AllDone (I : IndCtx RState) (fe : EnvV) (pushed : List Handle) (rbs : List Handle) (σ0 : RState) (i : Nat)
    (σi : RState) : Prop :=
  ∀ v σ', (rbs.drop i).allM (domOk I fe pushed) σi = .ok (v, σ') → rbs.allM (domOk I fe pushed) σ0 = .ok (v, σ')

theorem AllDone.zero (I : IndCtx RState) (fe : EnvV) (pushed rbs : List Handle) (σ0 : RState) :
    AllDone I fe pushed rbs σ0 0 σ0 := by
  intro v σ' h; simpa using h

theorem allM_cons_true {I : IndCtx RState} {fe : EnvV} {pushed : List Handle} {b : Handle} {bs : List Handle}
    {σ σ' : RState} (h : domOk I fe pushed b σ = .ok (true, σ')) :
    (b :: bs).allM (domOk I fe pushed) σ = bs.allM (domOk I fe pushed) σ' := by
  simp only [List.allM]
  rw [RM.bind_ok h]

theorem AllDone.step {I : IndCtx RState} {fe : EnvV} {pushed rbs : List Handle} {σ0 σi σj : RState} {i : Nat}
    (hi : i < rbs.length) (hd : AllDone I fe pushed rbs σ0 i σi)
    (hc : domOk I fe pushed rbs[i] σi = .ok (true, σj)) : AllDone I fe pushed rbs σ0 (i + 1) σj := by
  intro v σ' h
  apply hd
  rw [List.drop_eq_getElem_cons hi, allM_cons_true hc]
  exact h

theorem AllDone.last {I : IndCtx RState} {fe : EnvV} {pushed rbs : List Handle} {σ0 σn : RState}
    (hd : AllDone I fe pushed rbs σ0 rbs.length σn) : rbs.allM (domOk I fe pushed) σ0 = .ok (true, σn) :=
  hd true σn (by rw [List.drop_length]; rfl)

/-- A domain that resolves and names none of `pushed` passes the test. -/
theorem domOk_true {I : IndCtx RState} {fe : EnvV} {pushed : List Handle} {b : Handle} {σ σ1 σ2 : RState}
    (h1 : @constsResolveFFastF2 RState I fe b σ = .ok (true, σ1))
    (h2 : @mentionsAnyConst RState I pushed b σ1 = .ok (false, σ2)) : domOk I fe pushed b σ = .ok (true, σ2) := by
  unfold domOk
  rw [RM.bind_ok h1]
  try dsimp only
  try rw [ite_eq_left rfl]
  rw [RM.bind_ok h2]
  rfl

end ConLecheX86.F2.Prove.F11.G4.P7
