import ConLecheX86.M3c.Iface
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open ConLeche ConLecheX86.Model

namespace ConLecheX86.F2.Prove.Lvl.EquivRun
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Lvl

/-- The end of a miss: a verdict `some b` is put into `eqv` at the unsimplified pair, `none` is not. -/
def fin (u v : Handle) : Option Bool → RState → Except Stop (Option Bool × RState)
  | some b, σ => .ok (some b, σ.putEqv (u, v) b)
  | none, σ => .ok (none, σ)

theorem eqv_same (u : Handle) (σ : RState) : isEquivLHF2 u u σ = .ok (some true, σ) := by
  unfold isEquivLHF2
  simp only [beq_self_eq_true, ↓reduceIte, Pure.pure, StateT.pure, Except.pure]

theorem eqv_hit {u v : Handle} {σ : RState} {b : Bool} (huv : u ≠ v) (h : σ.eqv.get? (u, v) = some b) :
    isEquivLHF2 u v σ = .ok (some b, σ) := by
  have hb : (u == v) = false := by simp [huv]
  unfold isEquivLHF2
  simp only [hb, Bool.false_eq_true, ↓reduceIte, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    Pure.pure, StateT.pure, Except.pure, Except.bind, h]

theorem eqv_miss_eq {u v w : Handle} {σ σ₁ σ₂ : RState} (huv : u ≠ v) (h : σ.eqv.get? (u, v) = none)
    (h1 : simplifyLHF2 u σ = .ok (w, σ₁)) (h2 : simplifyLHF2 v σ₁ = .ok (w, σ₂)) :
    isEquivLHF2 u v σ = .ok (some true, σ₂.putEqv (u, v) true) := by
  have hb : (u == v) = false := by simp [huv]
  unfold isEquivLHF2
  simp only [hb, Bool.false_eq_true, ↓reduceIte, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    Pure.pure, StateT.pure, Except.pure, Except.bind, h, h1, h2, beq_self_eq_true, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet]

theorem eqv_miss_form {u v u' v' : Handle} {σ σ₁ σ₂ : RState} (huv : u ≠ v) (h : σ.eqv.get? (u, v) = none)
    (h1 : simplifyLHF2 u σ = .ok (u', σ₁)) (h2 : simplifyLHF2 v σ₁ = .ok (v', σ₂)) (hne : u' ≠ v')
    (hc : formAtLH σ₂.store u' v' ≠ 0) :
    isEquivLHF2 u v σ = .ok (some (formAtLH σ₂.store u' v' == 7), σ₂.putEqv (u, v) (formAtLH σ₂.store u' v' == 7)) := by
  have hb : (u == v) = false := by simp [huv]
  have hb' : (u' == v') = false := by simp [hne]
  unfold isEquivLHF2
  simp only [hb, hb', Bool.false_eq_true, ↓reduceIte, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    Pure.pure, StateT.pure, Except.pure, Except.bind, h, h1, h2, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    ne_eq, hc, not_false_eq_true]

theorem eqv_miss_one {u v u' v' : Handle} {σ σ₁ σ₂ σ₃ : RState} {o : Option Bool} (huv : u ≠ v)
    (h : σ.eqv.get? (u, v) = none) (h1 : simplifyLHF2 u σ = .ok (u', σ₁)) (h2 : simplifyLHF2 v σ₁ = .ok (v', σ₂))
    (hne : u' ≠ v') (hc : formAtLH σ₂.store u' v' = 0) (h3 : leqSplitLHF2 Level.splitFuel u' v' σ₂ = .ok (o, σ₃)) (ho : o ≠ some true) :
    isEquivLHF2 u v σ = fin u v o σ₃ := by
  have hb : (u == v) = false := by simp [huv]
  have hb' : (u' == v') = false := by simp [hne]
  unfold isEquivLHF2
  simp only [hb, hb', Bool.false_eq_true, ↓reduceIte, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, Pure.pure, StateT.pure, Except.pure, Except.bind, h, h1, h2, hc, ne_eq, not_true_eq_false, h3, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet]
  rcases o with _ | _ | _
  · rfl
  · rfl
  · exact absurd rfl ho

theorem eqv_miss_two {u v u' v' : Handle} {σ σ₁ σ₂ σ₃ σ₄ : RState} {o : Option Bool} (huv : u ≠ v)
    (h : σ.eqv.get? (u, v) = none) (h1 : simplifyLHF2 u σ = .ok (u', σ₁)) (h2 : simplifyLHF2 v σ₁ = .ok (v', σ₂))
    (hne : u' ≠ v') (hc : formAtLH σ₂.store u' v' = 0) (h3 : leqSplitLHF2 Level.splitFuel u' v' σ₂ = .ok (some true, σ₃))
    (h4 : leqSplitLHF2 Level.splitFuel v' u' σ₃ = .ok (o, σ₄)) :
    isEquivLHF2 u v σ = fin u v o σ₄ := by
  have hb : (u == v) = false := by simp [huv]
  have hb' : (u' == v') = false := by simp [hne]
  unfold isEquivLHF2
  simp only [hb, hb', Bool.false_eq_true, ↓reduceIte, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, Pure.pure, StateT.pure, Except.pure, Except.bind, h, h1, h2, hc, ne_eq, not_true_eq_false, h3, h4, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet]
  rcases o with _ | _ | _ <;> rfl

/-! ## Lists -/

theorem eqvL_nil (σ : RState) : isEquivListLHF2 [] [] σ = .ok (some true, σ) := by
  simp only [isEquivListLHF2, Pure.pure, StateT.pure, Except.pure]

theorem eqvL_nil_cons (v : Handle) (vs : List Handle) (σ : RState) :
    isEquivListLHF2 [] (v :: vs) σ = .ok (some false, σ) := by
  simp only [isEquivListLHF2, Pure.pure, StateT.pure, Except.pure]

theorem eqvL_cons_nil (u : Handle) (us : List Handle) (σ : RState) :
    isEquivListLHF2 (u :: us) [] σ = .ok (some false, σ) := by
  simp only [isEquivListLHF2, Pure.pure, StateT.pure, Except.pure]

/-- One of the two lists empty: `some true` iff both are. -/
theorem eqvL_end {us vs : List Handle} (h : us = [] ∨ vs = []) (σ : RState) :
    isEquivListLHF2 us vs σ = .ok (some (us.length == vs.length), σ) := by
  rcases h with rfl | rfl
  · cases vs with
    | nil => exact eqvL_nil σ
    | cons v vs => exact eqvL_nil_cons v vs σ
  · cases us with
    | nil => exact eqvL_nil σ
    | cons u us => exact eqvL_cons_nil u us σ

/-- A pair whose `isEquivLH` answers `some true`: on to the rest. -/
theorem eqvL_cons_true {u v : Handle} {us vs : List Handle} {σ σ' : RState}
    (h : isEquivLHF2 u v σ = .ok (some true, σ')) : isEquivListLHF2 (u :: us) (v :: vs) σ = isEquivListLHF2 us vs σ' := by
  simp only [isEquivListLHF2, bind, StateT.bind, Except.bind, h]

/-- A pair whose `isEquivLH` answers anything else: that answer. -/
theorem eqvL_cons_stop {u v : Handle} {us vs : List Handle} {σ σ' : RState} {o : Option Bool}
    (h : isEquivLHF2 u v σ = .ok (o, σ')) (ho : o ≠ some true) :
    isEquivListLHF2 (u :: us) (v :: vs) σ = .ok (o, σ') := by
  simp only [isEquivListLHF2, bind, StateT.bind, Except.bind, h, Pure.pure, StateT.pure, Except.pure]
  rcases o with _ | _ | _
  · rfl
  · rfl
  · exact absurd rfl ho

/-- A list against itself: `some true`, the state kept. -/
theorem eqvL_self : ∀ (us : List Handle) (σ : RState), isEquivListLHF2 us us σ = .ok (some true, σ)
  | [], σ => eqvL_nil σ
  | u :: us, σ => by rw [eqvL_cons_true (eqv_same u σ)]; exact eqvL_self us σ

/-! ## Handles of level lists (M3c) -/

theorem levelsH_ok {us : Handle} {σ : RState} {l : List Handle} (h : σ.store.viewLs? us = some l) :
    M3c.levelsH us σ = .ok (l, σ) := by
  unfold M3c.levelsH
  simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.pure,
    Except.bind, h]

theorem eqvLs_eq {us vs : Handle} {σ : RState} {l₁ l₂ : List Handle} (h₁ : σ.store.viewLs? us = some l₁)
    (h₂ : σ.store.viewLs? vs = some l₂) : M3c.isEquivLsHF2 us vs σ = isEquivListLHF2 l₁ l₂ σ := by
  unfold M3c.isEquivLsHF2
  simp only [bind, StateT.bind, Except.bind, levelsH_ok h₁, levelsH_ok h₂]

theorem eqvLs_self {us : Handle} {σ : RState} {l : List Handle} (h : σ.store.viewLs? us = some l) :
    M3c.isEquivLsHF2 us us σ = .ok (some true, σ) := by
  rw [eqvLs_eq h h, eqvL_self]

end ConLecheX86.F2.Prove.Lvl.EquivRun
