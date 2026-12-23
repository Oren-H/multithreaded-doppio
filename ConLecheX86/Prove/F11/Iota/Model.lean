-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.M4b.IotaRead
import ConLecheX86.M3b.Runs
import ConLecheX86.M3k.Core
import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.Prove.Store.Views

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLeche ConLecheX86.Link

namespace ConLecheX86.Prove.F11.Iota

/-- **What group 6 uses of the inductive tier's context on `RState`**: its store is the state's store, its level
compare is M3k's `isEquivLH`. -/
structure ILaw (I : IndCtx RState) : Prop where
  store : ∀ s, @IndCtx.store RState I s = s.store
  eqv : ∀ u v, @IndCtx.isEquivL RState I u v = isEquivLH u v

/-- The kind of an expression node (con-ron's tag: both literal kinds are `lit`). -/
def etag : NodeE → ETag
  | .bvar _ => .bvar | .fvar .. => .fvar | .sort _ => .sort | .const .. => .const | .app .. => .app
  | .lam .. => .lam | .forallE .. => .forallE | .letE .. => .letE | .natLit _ | .strLit _ => .lit
  | .proj .. => .proj

/-- Both nodes are of one arm of `lvlEq` (sort, const, app, lam, forallE, letE, proj). -/
def lvlArm : NodeE → NodeE → Bool
  | .sort _, .sort _ | .const .., .const .. | .app .., .app .. | .lam .., .lam .. | .forallE .., .forallE ..
  | .letE .., .letE .. | .proj .., .proj .. => true
  | _, _ => false

/-- Nodes whose machine tags differ are of no common arm. -/
theorem lvlArm_of_tag_ne {va vb : NodeE}
    (h : ConLecheX86.Prove.Store.tagOf (.e va) ≠ ConLecheX86.Prove.Store.tagOf (.e vb)) :
    lvlArm va vb = false := by
  cases va <;> cases vb <;> first | rfl | exact absurd rfl h

/-- A `Bool` continuation whose test answered `true`. -/
theorem cont_true {x y : AM RState Bool} {σ σ₁ : RState} (h : x σ = .ok (true, σ₁)) :
    ((do if ← x then y else pure false) : AM RState Bool) σ = y σ₁ := by
  rm_simp [h]

/-- A `Bool` continuation whose test answered `false`. -/
theorem cont_false {x y : AM RState Bool} {σ σ₁ : RState} (h : x σ = .ok (false, σ₁)) :
    ((do if ← x then y else pure false) : AM RState Bool) σ = .ok (false, σ₁) := by
  rm_simp [h]

/-- `pure (r == some true)` after a successful `Option Bool` run. -/
theorem cont_ob {x : AM RState (Option Bool)} {σ σ₁ : RState} {r : Option Bool} (h : x σ = .ok (r, σ₁)) :
    ((do pure ((← x) == some true)) : AM RState Bool) σ = .ok (r == some true, σ₁) := by
  rm_simp [h]

variable [I : IndCtx RState]

theorem getStore_run (σ : RState) : (getStore : AM RState Store) σ = .ok (IndCtx.store σ, σ) := rfl

theorem viewApp_def (h : Handle) : (viewApp h : AM RState (Option (Handle × Handle))) =
    (do match (← getStore).viewE? h with | some (.app f a) => pure (some (f, a)) | _ => pure none) := rfl

theorem viewBind_def (h : Handle) : (viewBind h : AM RState (Option (Handle × Handle))) =
    (do match (← getStore).viewE? h with
      | some (.lam t b) | some (.forallE t b) => pure (some (t, b)) | _ => pure none) := rfl

theorem viewLet_def (h : Handle) : (viewLet h : AM RState (Option (Handle × Handle × Handle))) =
    (do match (← getStore).viewE? h with | some (.letE t v b) => pure (some (t, v, b)) | _ => pure none) := rfl

theorem viewProj_def (h : Handle) : (viewProj h : AM RState (Option (Handle × Nat × Handle))) =
    (do match (← getStore).viewE? h with | some (.proj n i e) => pure (some (n, i, e)) | _ => pure none) := rfl

theorem viewSort_def (h : Handle) : (viewSort h : AM RState (Option Handle)) =
    (do match (← getStore).viewE? h with | some (.sort u) => pure (some u) | _ => pure none) := rfl

theorem viewConst_def (h : Handle) : (viewConst h : AM RState (Option (Handle × Handle))) =
    (do match (← getStore).viewE? h with | some (.const n us) => pure (some (n, us)) | _ => pure none) := rfl

theorem lvlEqQ_def (u v : Handle) : (lvlEq? u v : AM RState (Option Bool)) = IndCtx.isEquivL u v := rfl

theorem lvlsEqH_cons (u v : Handle) (us vs : List Handle) :
    (lvlsEqH? (u :: us) (v :: vs) : AM RState (Option Bool)) = (do
      match ← lvlEq? u v with
      | none => pure none
      | some false => pure (some false)
      | some true => lvlsEqH? us vs) := rfl

/-- `lvlEq` at fuel `F + 1`: its body. -/
theorem lvlEq_succ (F : Nat) (a b : Handle) : (lvlEq (F + 1) a b : AM RState Bool) = (do
    if a == b then pure true
    else if (← tagOf a) == (← tagOf b) then
    if (← tagOf a) == ETag.sort then
      match ← viewSort a, ← viewSort b with
      | some u, some v => do
        pure ((← lvlEq? u v) == some true)
      | _, _ => failDanglingE
    else if (← tagOf a) == ETag.const then
      match ← viewConst a, ← viewConst b with
      | some (n, us), some (m, vs) => do
        if n == m then do
          pure ((← lvlsEq? us vs) == some true)
        else pure false
      | _, _ => failDanglingE
    else if (← tagOf a) == ETag.app then
      match ← viewApp a, ← viewApp b with
      | some (f, x), some (g, y) => do
        if ← lvlEq F f g then lvlEq F x y else pure false
      | _, _ => failDanglingE
    else if (← tagOf a) == ETag.lam || (← tagOf a) == ETag.forallE then
      match ← viewBind a, ← viewBind b with
      | some (t, x), some (t', y) => do
        if ← lvlEq F t t' then lvlEq F x y else pure false
      | _, _ => failDanglingE
    else if (← tagOf a) == ETag.letE then
      match ← viewLet a, ← viewLet b with
      | some (t, v, x), some (t', v', y) => do
        if ← lvlEq F t t' then
          if ← lvlEq F v v' then lvlEq F x y else pure false
        else pure false
      | _, _ => failDanglingE
    else if (← tagOf a) == ETag.proj then
      match ← viewProj a, ← viewProj b with
      | some (s, i, x), some (s', i', y) => do
        if s == s' then
          if i == i' then lvlEq F x y else pure false
        else pure false
      | _, _ => failDanglingE
    else pure false
    else pure false : AM RState Bool) := rfl

section Runs

variable (hI : ILaw I)
include hI

end Runs

/-- `lvlEq` at a handle against itself. -/
theorem lvlEq_same (F : Nat) (a : Handle) (σ : RState) :
    (lvlEq (F + 1) a a : AM RState Bool) σ = .ok (true, σ) := by
  rw [lvlEq_succ]; rm_simp [beq_self_eq_true]

end ConLecheX86.Prove.F11.Iota
