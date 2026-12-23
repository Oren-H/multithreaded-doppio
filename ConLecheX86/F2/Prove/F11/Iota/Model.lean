import ConLecheX86.M4b.IotaRead
import ConLecheX86.M3b.Runs
import ConLecheX86.M3k.Core
import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.Prove.Store.Views
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Iota.Model

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLeche ConLecheX86.Link

namespace ConLecheX86.F2.Prove.F11.Iota
open_if_ns ConLecheX86.Prove.F11.Iota
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

/-- **What group 6 uses of the inductive tier's context on `RState`**: its store is the state's store, its level
compare is M3k's `isEquivLH`. -/
structure ILaw (I : IndCtx RState) : Prop where
  store : ∀ s, @IndCtx.store RState I s = s.store
  eqv : ∀ u v, @IndCtx.isEquivL RState I u v = isEquivLHF2 u v

variable [I : IndCtx RState]

section Runs

variable (hI : ILaw I)
include hI

theorem tagOf_run {σ : RState} {h : Handle} {v : NodeE} (hv : σ.store.viewE? h = some v) :
    (tagOf h : AM RState ETag) σ = .ok (ConLecheX86.Prove.F11.Iota.etag v, σ) := by
  delta tagOf
  rm_simp [ConLecheX86.Prove.F11.Iota.getStore_run, hI.store, hv]
  cases v <;> rfl

theorem lvlEq_app_eq {F : Nat} {a b f x g y : Handle} {σ : RState} (hne : a ≠ b)
    (ha : σ.store.viewE? a = some (.app f x)) (hb : σ.store.viewE? b = some (.app g y)) :
    (lvlEq (F + 1) a b : AM RState Bool) σ =
      ((do if ← lvlEq F f g then lvlEq F x y else pure false) : AM RState Bool) σ := by
  have hta := tagOf_run hI ha
  have htb := tagOf_run hI hb
  rw [ConLecheX86.Prove.F11.Iota.lvlEq_succ]
  rm_simp [hne, hta, htb, ConLecheX86.Prove.F11.Iota.etag, ConLecheX86.Prove.F11.Iota.viewApp_def, ConLecheX86.Prove.F11.Iota.getStore_run, hI.store, ha, hb]

theorem lvlEq_lam_eq {F : Nat} {a b t x t' y : Handle} {σ : RState} (hne : a ≠ b)
    (ha : σ.store.viewE? a = some (.lam t x)) (hb : σ.store.viewE? b = some (.lam t' y)) :
    (lvlEq (F + 1) a b : AM RState Bool) σ =
      ((do if ← lvlEq F t t' then lvlEq F x y else pure false) : AM RState Bool) σ := by
  have hta := tagOf_run hI ha
  have htb := tagOf_run hI hb
  rw [ConLecheX86.Prove.F11.Iota.lvlEq_succ]
  rm_simp [hne, hta, htb, ConLecheX86.Prove.F11.Iota.etag, ConLecheX86.Prove.F11.Iota.viewBind_def, ConLecheX86.Prove.F11.Iota.getStore_run, hI.store, ha, hb]

theorem lvlEq_pi_eq {F : Nat} {a b t x t' y : Handle} {σ : RState} (hne : a ≠ b)
    (ha : σ.store.viewE? a = some (.forallE t x)) (hb : σ.store.viewE? b = some (.forallE t' y)) :
    (lvlEq (F + 1) a b : AM RState Bool) σ =
      ((do if ← lvlEq F t t' then lvlEq F x y else pure false) : AM RState Bool) σ := by
  have hta := tagOf_run hI ha
  have htb := tagOf_run hI hb
  rw [ConLecheX86.Prove.F11.Iota.lvlEq_succ]
  rm_simp [hne, hta, htb, ConLecheX86.Prove.F11.Iota.etag, ConLecheX86.Prove.F11.Iota.viewBind_def, ConLecheX86.Prove.F11.Iota.getStore_run, hI.store, ha, hb]

theorem lvlEq_let_eq {F : Nat} {a b t v x t' v' y : Handle} {σ : RState} (hne : a ≠ b)
    (ha : σ.store.viewE? a = some (.letE t v x)) (hb : σ.store.viewE? b = some (.letE t' v' y)) :
    (lvlEq (F + 1) a b : AM RState Bool) σ =
      ((do if ← lvlEq F t t' then (if ← lvlEq F v v' then lvlEq F x y else pure false) else pure false) :
        AM RState Bool) σ := by
  have hta := tagOf_run hI ha
  have htb := tagOf_run hI hb
  rw [ConLecheX86.Prove.F11.Iota.lvlEq_succ]
  rm_simp [hne, hta, htb, ConLecheX86.Prove.F11.Iota.etag, ConLecheX86.Prove.F11.Iota.viewLet_def, ConLecheX86.Prove.F11.Iota.getStore_run, hI.store, ha, hb]

theorem lvlEq_proj_eq {F : Nat} {a b s i x s' i' y : Handle} {σ : RState} (hne : a ≠ b)
    (ha : σ.store.viewE? a = some (.proj s i x)) (hb : σ.store.viewE? b = some (.proj s' i' y)) :
    (lvlEq (F + 1) a b : AM RState Bool) σ =
      if s = s' ∧ i = i' then (lvlEq F x y : AM RState Bool) σ else .ok (false, σ) := by
  have hta := tagOf_run hI ha
  have htb := tagOf_run hI hb
  rw [ConLecheX86.Prove.F11.Iota.lvlEq_succ]
  by_cases h1 : s = s' <;> by_cases h2 : i = i' <;>
    rm_simp [hne, hta, htb, ConLecheX86.Prove.F11.Iota.etag, ConLecheX86.Prove.F11.Iota.viewProj_def, ConLecheX86.Prove.F11.Iota.getStore_run, hI.store, ha, hb, h1, h2]

theorem lvlEq_sort_eq {F : Nat} {a b u v : Handle} {σ σ₁ : RState} {r : Option Bool} (hne : a ≠ b)
    (ha : σ.store.viewE? a = some (.sort u)) (hb : σ.store.viewE? b = some (.sort v))
    (hq : isEquivLHF2 u v σ = .ok (r, σ₁)) :
    (lvlEq (F + 1) a b : AM RState Bool) σ = .ok (r == some true, σ₁) := by
  have hta := tagOf_run hI ha
  have htb := tagOf_run hI hb
  rw [ConLecheX86.Prove.F11.Iota.lvlEq_succ]
  rm_simp [hne, hta, htb, ConLecheX86.Prove.F11.Iota.etag, ConLecheX86.Prove.F11.Iota.viewSort_def, ConLecheX86.Prove.F11.Iota.getStore_run, hI.store, ha, hb, ConLecheX86.Prove.F11.Iota.lvlEqQ_def, hI.eqv, hq]

theorem lvlsEqH_eq : ∀ (us vs : List Handle), (lvlsEqH? us vs : AM RState (Option Bool)) = isEquivListLHF2 us vs
  | [], [] => by rfl
  | [], _ :: _ => by rfl
  | _ :: _, [] => by rfl
  | u :: us, v :: vs => by
    rw [ConLecheX86.Prove.F11.Iota.lvlsEqH_cons, ConLecheX86.Prove.F11.Iota.lvlEqQ_def, hI.eqv, lvlsEqH_eq us vs]
    rfl

theorem lvlsEq_eq {us vs : Handle} {σ : RState} {a b : List Handle}
    (hu : σ.store.viewLs? us = some a) (hv : σ.store.viewLs? vs = some b) :
    (lvlsEq? us vs : AM RState (Option Bool)) σ = isEquivListLHF2 a b σ := by
  delta lvlsEq? viewLs
  rm_simp [ConLecheX86.Prove.F11.Iota.getStore_run, hI.store, hu, hv, lvlsEqH_eq hI]

theorem lvlEq_const_eq {F : Nat} {a b n us m vs : Handle} {σ : RState} (hne : a ≠ b)
    (ha : σ.store.viewE? a = some (.const n us)) (hb : σ.store.viewE? b = some (.const m vs)) :
    (lvlEq (F + 1) a b : AM RState Bool) σ =
      if n = m then ((do pure ((← lvlsEq? us vs) == some true)) : AM RState Bool) σ else .ok (false, σ) := by
  have hta := tagOf_run hI ha
  have htb := tagOf_run hI hb
  rw [ConLecheX86.Prove.F11.Iota.lvlEq_succ]
  by_cases h1 : n = m <;>
    rm_simp [hne, hta, htb, ConLecheX86.Prove.F11.Iota.etag, ConLecheX86.Prove.F11.Iota.viewConst_def, ConLecheX86.Prove.F11.Iota.getStore_run, hI.store, ha, hb, h1]

/-- **No common arm**: `false`, the state unchanged. -/
theorem lvlEq_no {F : Nat} {a b : Handle} {va vb : NodeE} {σ : RState} (hne : a ≠ b)
    (ha : σ.store.viewE? a = some va) (hb : σ.store.viewE? b = some vb) (hno : ConLecheX86.Prove.F11.Iota.lvlArm va vb = false) :
    (lvlEq (F + 1) a b : AM RState Bool) σ = .ok (false, σ) := by
  have hta := tagOf_run hI ha
  have htb := tagOf_run hI hb
  rw [ConLecheX86.Prove.F11.Iota.lvlEq_succ]
  cases va <;> cases vb <;> simp only [ConLecheX86.Prove.F11.Iota.lvlArm, Bool.true_eq_false] at hno <;>
    rm_simp [hne, hta, htb, ConLecheX86.Prove.F11.Iota.etag]

end Runs

end ConLecheX86.F2.Prove.F11.Iota
