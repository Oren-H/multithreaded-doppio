-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Leaf.FieldSortsModel
open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Leaf.FieldSorts
open_if_ns ConLecheX86.Prove.F11.Leaf.FieldSorts
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Leaf ConLecheX86.Prove.F11.Leaf.FieldSorts

/-! ## Runs of the tier's monad -/

section Runs

variable {σ : Type} [IndCtx σ]
set_option linter.unusedSectionVars false

/-! ## The model's recursion, by `rfl` -/

theorem cfs_succ (mode : ConLeche.CheckMode) (fe : EnvV) (isProp large : Bool) (s : Handle) (nP : Nat)
    (fvs idx : List Handle) (j : Nat) :
    (checkStructFieldSortsIF2 mode fe isProp large s nP fvs idx (j + 1) : AM σ Unit) = (do
      let fv ← unwrapOr fvs[j]? (.internal "direct sum: field index")
      let ty ← inferTypeCore mode fe checkFuel (nP + j) (← fvarTypeD fv)
      let u ← ensureSortCore mode fe checkFuel (nP + j) ty
      if !isProp then do
        unless ← liftFueled "level comparison" (← lvlLeq? u s) do
          fail (.invalid "a constructor field lives in a larger universe than its inductive type")
      else if large then do
        let z ← zeroLevelF2
        unless (← lvlEq? u z) == some true || idx.contains fv do
          fail (.invalid "direct sum: large eliminator with a non-propositional field outside the indices")
      checkStructFieldSortsIF2 mode fe isProp large s nP fvs idx j) := rfl

/-! ## One field on the passing branches -/

variable {mode : ConLeche.CheckMode} {fe : EnvV} {isProp large : Bool} {s : Handle} {nP : Nat} {fvs idx : List Handle}
  {j : Nat} {fv a ty u : Handle} {s0 s1 s2 : σ}

/-- **Not propositional**: `lvlLeq? u s` answers `some true`; the rest runs from its state. -/
theorem cfs_leq {s3 : σ} (hj : fvs[j]? = some fv) (hfv : (fvarTypeD fv : AM σ Handle) s0 = .ok (a, s0))
    (hinf : (IndCtx.infer fe (nP + j) a : AM σ Handle) s0 = .ok (ty, s1))
    (hes : (IndCtx.ensureSort fe (nP + j) ty : AM σ Handle) s1 = .ok (u, s2)) (hp : isProp = false)
    (hleq : (IndCtx.leqL u s : AM σ (Option Bool)) s2 = .ok (some true, s3)) :
    (checkStructFieldSortsIF2 mode fe isProp large s nP fvs idx (j + 1) : AM σ Unit) s0 =
      (checkStructFieldSortsIF2 mode fe isProp large s nP fvs idx j : AM σ Unit) s3 := by
  rw [cfs_succ, hj]
  show ((pure fv : AM σ Handle) >>= _) s0 = _
  rw [ConLecheX86.Prove.F11.Leaf.FieldSorts.AM.pure_bind, ConLecheX86.Prove.F11.Leaf.FieldSorts.AM.bind_ok hfv, ConLecheX86.Prove.F11.Leaf.FieldSorts.AM.bind_ok (m := inferTypeCore mode fe checkFuel (nP + j) a) hinf,
    ConLecheX86.Prove.F11.Leaf.FieldSorts.AM.bind_ok (m := ensureSortCore mode fe checkFuel (nP + j) ty) hes]
  subst hp
  simp only [Bool.not_false, ite_true]
  rw [ConLecheX86.Prove.F11.Leaf.FieldSorts.AM.bind_ok (m := lvlLeq? u s) hleq]
  rfl

/-- **Propositional and not large**: nothing more; the rest runs from the state after `ensureSort`. -/
theorem cfs_small (hj : fvs[j]? = some fv) (hfv : (fvarTypeD fv : AM σ Handle) s0 = .ok (a, s0))
    (hinf : (IndCtx.infer fe (nP + j) a : AM σ Handle) s0 = .ok (ty, s1))
    (hes : (IndCtx.ensureSort fe (nP + j) ty : AM σ Handle) s1 = .ok (u, s2)) (hp : isProp = true)
    (hl : large = false) :
    (checkStructFieldSortsIF2 mode fe isProp large s nP fvs idx (j + 1) : AM σ Unit) s0 =
      (checkStructFieldSortsIF2 mode fe isProp large s nP fvs idx j : AM σ Unit) s2 := by
  rw [cfs_succ, hj]
  show ((pure fv : AM σ Handle) >>= _) s0 = _
  rw [ConLecheX86.Prove.F11.Leaf.FieldSorts.AM.pure_bind, ConLecheX86.Prove.F11.Leaf.FieldSorts.AM.bind_ok hfv, ConLecheX86.Prove.F11.Leaf.FieldSorts.AM.bind_ok (m := inferTypeCore mode fe checkFuel (nP + j) a) hinf,
    ConLecheX86.Prove.F11.Leaf.FieldSorts.AM.bind_ok (m := ensureSortCore mode fe checkFuel (nP + j) ty) hes]
  subst hp hl
  rfl

/-- **Propositional and large**: `zeroLevelF2`, then `lvlEq? u z`; the test passes; the rest runs from the state
after `lvlEq?`. -/
theorem cfs_large {s3 s4 : σ} {z : Handle} {ob : Option Bool} (hj : fvs[j]? = some fv)
    (hfv : (fvarTypeD fv : AM σ Handle) s0 = .ok (a, s0))
    (hinf : (IndCtx.infer fe (nP + j) a : AM σ Handle) s0 = .ok (ty, s1))
    (hes : (IndCtx.ensureSort fe (nP + j) ty : AM σ Handle) s1 = .ok (u, s2)) (hp : isProp = true)
    (hl : large = true) (hz : (zeroLevelF2 : AM σ Handle) s2 = .ok (z, s3))
    (heq : (IndCtx.isEquivL u z : AM σ (Option Bool)) s3 = .ok (ob, s4))
    (hok : (ob == some true || idx.contains fv) = true) :
    (checkStructFieldSortsIF2 mode fe isProp large s nP fvs idx (j + 1) : AM σ Unit) s0 =
      (checkStructFieldSortsIF2 mode fe isProp large s nP fvs idx j : AM σ Unit) s4 := by
  rw [cfs_succ, hj]
  show ((pure fv : AM σ Handle) >>= _) s0 = _
  rw [ConLecheX86.Prove.F11.Leaf.FieldSorts.AM.pure_bind, ConLecheX86.Prove.F11.Leaf.FieldSorts.AM.bind_ok hfv, ConLecheX86.Prove.F11.Leaf.FieldSorts.AM.bind_ok (m := inferTypeCore mode fe checkFuel (nP + j) a) hinf,
    ConLecheX86.Prove.F11.Leaf.FieldSorts.AM.bind_ok (m := ensureSortCore mode fe checkFuel (nP + j) ty) hes]
  subst hp hl
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
  rw [ConLecheX86.Prove.F11.Leaf.FieldSorts.AM.bind_ok hz, ConLecheX86.Prove.F11.Leaf.FieldSorts.AM.bind_ok (m := lvlEq? u z) heq]
  simp only [hok, ite_true]

/-! ## `fvarTypeD` of a live node -/

end Runs

/-! ## Levels that decode -/

end ConLecheX86.F2.Prove.F11.Leaf.FieldSorts
