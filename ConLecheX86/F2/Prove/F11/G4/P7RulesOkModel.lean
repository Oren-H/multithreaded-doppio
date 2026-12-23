import ConLecheX86.F2.Prove.F11.G4.P7Spec
import ConLecheX86.Prove.F11.G2.Ctors
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4.P7RulesOkModel

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P7.RulesOk
open_if_ns ConLecheX86.Prove.F11.G4.P7.RulesOk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P7

open_if_ns ConLecheX86.F2.Prove.F11

/-! ## The monad -/

section Monad
variable {σ : Type}

end Monad

/-! ## The model's steps -/

section Model
variable {I : IndCtx RState}

theorem targetMajorAt_in {ms : List TargetMajor} {c : Nat} (hc : c < ms.length) (s : RState) :
    @targetMajorAtF2 RState I ms c s = .ok (ms[c], s) := by
  simp only [targetMajorAtF2, List.getElem?_eq_getElem hc]
  rfl

/-- **`classRulesOk` makes one rule per constructor.** -/
theorem classRulesOk_length (mode : ConLeche.CheckMode) (fe : EnvV) (pushed : List Handle) (g : ClassGen)
    (recCls : List Nat) (cvGs : List CValH) (cvR : CValH) (c : Nat) :
    ∀ (xs : List ClassCtor) (s s' : RState) (rs : List Handle),
      @classRulesOkMkF2 RState I mode fe pushed g recCls cvGs cvR c xs s = .ok (rs, s') → rs.length = xs.length
  | [], s, s', rs, h => by
    simp only [classRulesOkMkF2] at h
    obtain ⟨e, -⟩ := ConLecheX86.Prove.F11.G4.P7.RulesOk.am_pure_inv h
    subst e; rfl
  | x :: xs, s, s', rs, h => by
    simp only [classRulesOkMkF2] at h
    obtain ⟨rl, s1, -, h⟩ := ConLecheX86.Prove.F11.G4.P7.RulesOk.am_bind_inv h
    obtain ⟨o, s2, -, h⟩ := ConLecheX86.Prove.F11.G4.P7.RulesOk.am_bind_inv h
    cases o with
    | none => cases h
    | some gen =>
      obtain ⟨r, s3, -, h⟩ := ConLecheX86.Prove.F11.G4.P7.RulesOk.am_bind_inv h
      obtain ⟨rs', s4, h4, h⟩ := ConLecheX86.Prove.F11.G4.P7.RulesOk.am_bind_inv h
      obtain ⟨e, -⟩ := ConLecheX86.Prove.F11.G4.P7.RulesOk.am_pure_inv h
      subst e
      simp only [List.length_cons, classRulesOk_length mode fe pushed g recCls cvGs cvR c xs s3 s4 rs' h4]

def MDone (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (pushed : List Handle) (g : ClassGen)
    (recCls : List Nat) (cvGs : List CValH) (σ0 : RState) (i : Nat) (σ : RState)
    (v : List (CValH × TargetMajor × List Handle)) : Prop :=
  ∀ w σ', @classRecsRulesOkF2 RState I mode fe pushed g recCls cvGs (cvGs.drop i) (recCls.drop i) σ = .ok (w, σ') →
    @classRecsRulesOkF2 RState I mode fe pushed g recCls cvGs cvGs recCls σ0 = .ok (v ++ w, σ')

theorem MDone.zero (mode : ConLeche.CheckMode) (fe : EnvV) (pushed : List Handle) (g : ClassGen)
    (recCls : List Nat) (cvGs : List CValH) (σ0 : RState) : MDone I mode fe pushed g recCls cvGs σ0 0 σ0 [] :=
  fun w σ' h => by simpa using h

/-- **One recursor**: its rules (`classRulesOk` at its class `recCls[i]`, what `ib_class_rules_of` runs) and its
class's TMAJ (in range: a read). -/
theorem MDone.step {mode : ConLeche.CheckMode} {fe : EnvV} {pushed : List Handle} {g : ClassGen}
    {recCls : List Nat} {cvGs : List CValH} {σ0 σ σ1 : RState} {i : Nat}
    {v : List (CValH × TargetMajor × List Handle)} {rhs : List Handle}
    (hi : i < cvGs.length) (hi' : i < recCls.length) (hc : recCls[i] < g.cls.length)
    (h : MDone I mode fe pushed g recCls cvGs σ0 i σ v)
    (hr : @classRulesOkMkF2 RState I mode fe pushed g recCls cvGs cvGs[i] recCls[i] (g.ctors.getD recCls[i] []) σ =
      .ok (rhs, σ1)) :
    MDone I mode fe pushed g recCls cvGs σ0 (i + 1) σ1 (v ++ [(cvGs[i], g.cls[recCls[i]], rhs)]) := by
  intro w σ' hw
  have e := h ((cvGs[i], g.cls[recCls[i]], rhs) :: w) σ' (by
    rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hi']
    simp only [classRecsRulesOkF2]
    rw [ConLecheX86.Prove.F11.G4.P7.RulesOk.am_bind_ok hr, ConLecheX86.Prove.F11.G4.P7.RulesOk.am_bind_ok (targetMajorAt_in hc σ1), ConLecheX86.Prove.F11.G4.P7.RulesOk.am_bind_ok hw]
    rfl)
  simpa only [List.append_assoc, List.singleton_append] using e

/-- **The loop's end**: after every recursor the whole run is done. -/
theorem MDone.last {mode : ConLeche.CheckMode} {fe : EnvV} {pushed : List Handle} {g : ClassGen}
    {recCls : List Nat} {cvGs : List CValH} {σ0 σ : RState} {i : Nat}
    {v : List (CValH × TargetMajor × List Handle)}
    (hn : cvGs.length ≤ i) (h : MDone I mode fe pushed g recCls cvGs σ0 i σ v) :
    @classRecsRulesOkF2 RState I mode fe pushed g recCls cvGs cvGs recCls σ0 = .ok (v, σ) := by
  have e := h [] σ (by
    rw [List.drop_eq_nil_of_le hn]
    simp only [classRecsRulesOkF2]
    rfl)
  simpa using e

end Model

/-! ## Liveness under the store's growth -/

end ConLecheX86.F2.Prove.F11.G4.P7.RulesOk
