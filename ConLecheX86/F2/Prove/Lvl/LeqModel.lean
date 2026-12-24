-- Follows con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE) in part.
-- Follows con-agua (https://github.com/leanprover/con-agua, commit 1dece27ea7fc; Apache License 2.0: LICENSES/con-agua-LICENSE) in part.
import ConLecheX86.M3k.Model
import ConLecheX86.F2.Model2.Copy1

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

namespace ConLecheX86.F2.Prove.Lvl.LeqModel

/-! ## The monad -/

theorem rm_bind_ok {α β : Type} {x : RM α} {f : α → RM β} {σ σ₁ : RState} {a : α}
    (h : x σ = .ok (a, σ₁)) : (x >>= f) σ = f a σ₁ := by
  show (StateT.bind x f) σ = _
  simp only [StateT.bind, h]; rfl

theorem rm_pure {α : Type} (a : α) (σ : RState) : (pure a : RM α) σ = .ok (a, σ) := rfl

theorem rm_get_bind {β : Type} (f : RState → RM β) (σ : RState) : ((get : RM RState) >>= f) σ = f σ σ := rfl

theorem rm_ite {α : Type} (c : Prop) [Decidable c] (a b : RM α) (σ : RState) :
    (if c then a else b) σ = if c then a σ else b σ := by
  split <;> rfl

/-! ## `leqCoreLH` -/

theorem leqCore_zero (l r : Handle) (d : Int) (σ : RState) : leqCoreLHF2 0 l r d σ = .ok (none, σ) := by
  rw [leqCoreLHF2]; rfl

theorem leqCore_succ (f : Nat) (l r : Handle) (d : Int) (σ : RState) {vl vr : NodeL}
    (hl : σ.store.viewL? l = some vl) (hr : σ.store.viewL? r = some vr) :
    leqCoreLHF2 (f + 1) l r d σ =
      (if vl = .zero ∧ d ≥ 0 then pure (some true)
       else if vr = .zero ∧ d < 0 then pure (some false) else restLHF2 f l r vl vr d) σ := by
  rw [leqCoreLHF2, rm_get_bind]
  simp only [hl, hr]

/-- The first short cut: `l` is `zero` and `diff ≥ 0`. -/
theorem leqCore_zl (f : Nat) (l r : Handle) (d : Int) (σ : RState) {vr : NodeL}
    (hl : σ.store.viewL? l = some .zero) (hr : σ.store.viewL? r = some vr) (hd : 0 ≤ d) :
    leqCoreLHF2 (f + 1) l r d σ = .ok (some true, σ) := by
  rw [leqCore_succ f l r d σ hl hr]; simp only [true_and, hd]; rfl

/-- The second short cut: `l` is not `zero` or `diff < 0`; `r` is `zero` and `diff < 0`. -/
theorem leqCore_zr (f : Nat) (l r : Handle) (d : Int) (σ : RState) {vl : NodeL}
    (hl : σ.store.viewL? l = some vl) (hr : σ.store.viewL? r = some .zero) (hd : d < 0) :
    leqCoreLHF2 (f + 1) l r d σ = .ok (some false, σ) := by
  rw [leqCore_succ f l r d σ hl hr]
  have : ¬ (0 : Int) ≤ d := by omega
  simp only [true_and, hd, ge_iff_le, this, and_false, ite_false]; rfl

/-- Past the short cuts: `rest`. -/
theorem leqCore_rest (f : Nat) (l r : Handle) (d : Int) (σ : RState) {vl vr : NodeL}
    (hl : σ.store.viewL? l = some vl) (hr : σ.store.viewL? r = some vr)
    (h1 : ¬ (vl = .zero ∧ d ≥ 0)) (h2 : ¬ (vr = .zero ∧ d < 0)) :
    leqCoreLHF2 (f + 1) l r d σ = restLHF2 f l r vl vr d σ := by
  rw [leqCore_succ f l r d σ hl hr]; simp only [h1, h2, ite_false]

/-! ## `restLH`, arm by arm (con-leche's order) -/

section rest
variable (f : Nat) (l r : Handle) (d : Int)

theorem rest_pp (a x : Handle) :
    restLHF2 f l r (.param a) (.param x) d = pure (some (a == x && decide (d ≥ 0))) := by
  rw [restLHF2.eq_def]; try rfl

theorem rest_pz (a : Handle) : restLHF2 f l r (.param a) .zero d = pure (some false) := by
  rw [restLHF2.eq_def]; try rfl

theorem rest_zp (x : Handle) : restLHF2 f l r .zero (.param x) d = pure (some (decide (d ≥ 0))) := by
  rw [restLHF2.eq_def]; try rfl

theorem rest_sl (s : Handle) (vr : NodeL) : restLHF2 f l r (.succ s) vr d = leqCoreLHF2 f s r (d - 1) := by
  rw [restLHF2.eq_def]

theorem rest_sr (vl : NodeL) (s : Handle) (hvl : ∀ c, vl ≠ .succ c) :
    restLHF2 f l r vl (.succ s) d = leqCoreLHF2 f l s (d + 1) := by
  rw [restLHF2.eq_def]
  cases vl with
  | succ c => exact absurd rfl (hvl c)
  | _ => rfl

theorem rest_ml (a b : Handle) (vr : NodeL) (hvr : ∀ c, vr ≠ .succ c) :
    restLHF2 f l r (.max a b) vr d = (do
      match ← leqCoreLHF2 f a r d with
      | some true => leqCoreLHF2 f b r d
      | o => pure o) := by
  rw [restLHF2.eq_def]
  cases vr with
  | succ c => exact absurd rfl (hvr c)
  | _ => rfl

theorem rest_pm (p x y : Handle) :
    restLHF2 f l r (.param p) (.max x y) d = (do
      match ← leqCoreLHF2 f l x d with
      | some false => leqCoreLHF2 f l y d
      | o => pure o) := by
  rw [restLHF2.eq_def]; try rfl

theorem rest_zm (x y : Handle) :
    restLHF2 f l r .zero (.max x y) d = (do
      match ← leqCoreLHF2 f l x d with
      | some false => leqCoreLHF2 f l y d
      | o => pure o) := by
  rw [restLHF2.eq_def]; try rfl

theorem rest_ii (a b x y : Handle) :
    restLHF2 f l r (.imax a b) (.imax x y) d =
      if a == x && b == y && decide (d ≥ 0) then pure (some true)
      else imaxRulesLHF2 f l r (.imax a b) (.imax x y) d := by
  rw [restLHF2.eq_def]; try rfl

/-- The pairs that go to `imaxRules` (besides `imax, imax`): `l` zero, param or imax, `r` zero, param, imax or
max, none of the arms above. -/
theorem rest_ir (vl vr : NodeL)
    (h : (vl = .zero ∧ vr = .zero) ∨ (vl = .zero ∧ ∃ x y, vr = .imax x y) ∨
      ((∃ a, vl = .param a) ∧ ∃ x y, vr = .imax x y) ∨ ((∃ a b, vl = .imax a b) ∧ vr = .zero) ∨
      ((∃ a b, vl = .imax a b) ∧ ∃ x, vr = .param x) ∨ ((∃ a b, vl = .imax a b) ∧ ∃ x y, vr = .max x y)) :
    restLHF2 f l r vl vr d = imaxRulesLHF2 f l r vl vr d := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, x, y, rfl⟩ | ⟨⟨a, rfl⟩, x, y, rfl⟩ | ⟨⟨a, b, rfl⟩, rfl⟩ |
    ⟨⟨a, b, rfl⟩, x, rfl⟩ | ⟨⟨a, b, rfl⟩, x, y, rfl⟩ <;> (rw [restLHF2.eq_def]; try rfl)

end rest

/-! ## `imaxRulesLH`, rule by rule -/

/-- The view of an `imax`'s right child (`imaxRules`' `cl` / `cr`). -/
def rc (σ : RState) : NodeL → Option NodeL
  | .imax _ b => σ.store.viewL? b
  | _ => none

/-- A right-child view that one of the rules takes: a param, an imax or a max. -/
def taken : Option NodeL → Bool
  | some (.param _) => true
  | some (.imax _ _) => true
  | some (.max _ _) => true
  | _ => false

def isParam : Option NodeL → Bool
  | some (.param _) => true
  | _ => false

section ir
variable (f : Nat) (l r : Handle) (d : Int) (σ : RState)

theorem ir_unfold (vl vr : NodeL) :
    imaxRulesLHF2 f l r vl vr d σ = (match vl, rc σ vl, vr, rc σ vr with
      | .imax _ q, some (.param p), _, _ => byCasesLHF2 f q p l r d
      | _, _, .imax _ q, some (.param p) => byCasesLHF2 f q p l r d
      | .imax a b, some (.imax _ y), _, _ => do
        let t ← internLHF2 (.imax a y)
        let m ← internLHF2 (.max t b)
        leqCoreLHF2 f m r d
      | .imax a _, some (.max x y), _, _ => do
        let t₁ ← internLHF2 (.imax a x)
        let t₂ ← internLHF2 (.imax a y)
        let m ← internLHF2 (.max t₁ t₂)
        let ms ← simplifyLHF2 m
        leqCoreLHF2 f ms r d
      | _, _, .imax x c, some (.imax _ k) => do
        let t ← internLHF2 (.imax x k)
        let m ← internLHF2 (.max t c)
        leqCoreLHF2 f l m d
      | _, _, .imax x _, some (.max j k) => do
        let t₁ ← internLHF2 (.imax x j)
        let t₂ ← internLHF2 (.imax x k)
        let m ← internLHF2 (.max t₁ t₂)
        let ms ← simplifyLHF2 m
        leqCoreLHF2 f l ms d
      | _, _, _, _ => pure none) σ := by
  rw [imaxRulesLHF2, rm_get_bind]
  cases vl <;> cases vr <;> rfl

theorem ir_r1 (a q p : Handle) (vr : NodeL) (hq : σ.store.viewL? q = some (.param p)) :
    imaxRulesLHF2 f l r (.imax a q) vr d σ = byCasesLHF2 f q p l r d σ := by
  rw [ir_unfold]; simp only [rc, hq]

theorem ir_r2 (vl : NodeL) (x q p : Handle) (h1 : isParam (rc σ vl) = false)
    (hq : σ.store.viewL? q = some (.param p)) :
    imaxRulesLHF2 f l r vl (.imax x q) d σ = byCasesLHF2 f q p l r d σ := by
  rw [ir_unfold]
  simp only [rc, hq]
  cases vl with
  | imax a b =>
    simp only [rc] at h1
    rcases hb : σ.store.viewL? b with _ | ((_ | _ | ⟨_, _⟩ | ⟨_, _⟩ | _)) <;> simp_all [isParam]
  | _ => rfl

theorem ir_r3 (a b x y : Handle) (vr : NodeL) (h2 : isParam (rc σ vr) = false)
    (hb : σ.store.viewL? b = some (.imax x y)) :
    imaxRulesLHF2 f l r (.imax a b) vr d σ = (do
      let t ← internLHF2 (.imax a y)
      let m ← internLHF2 (.max t b)
      leqCoreLHF2 f m r d) σ := by
  rw [ir_unfold]; simp only [rc, hb]
  cases vr with
  | imax x' q =>
    simp only [rc] at h2
    rcases hq : σ.store.viewL? q with _ | ((_ | _ | ⟨_, _⟩ | ⟨_, _⟩ | _)) <;> simp_all [isParam]
  | _ => rfl

theorem ir_r4 (a b x y : Handle) (vr : NodeL) (h2 : isParam (rc σ vr) = false)
    (hb : σ.store.viewL? b = some (.max x y)) :
    imaxRulesLHF2 f l r (.imax a b) vr d σ = (do
      let t₁ ← internLHF2 (.imax a x)
      let t₂ ← internLHF2 (.imax a y)
      let m ← internLHF2 (.max t₁ t₂)
      let ms ← simplifyLHF2 m
      leqCoreLHF2 f ms r d) σ := by
  rw [ir_unfold]; simp only [rc, hb]
  cases vr with
  | imax x' q =>
    simp only [rc] at h2
    rcases hq : σ.store.viewL? q with _ | ((_ | _ | ⟨_, _⟩ | ⟨_, _⟩ | _)) <;> simp_all [isParam]
  | _ => rfl

theorem ir_r5 (vl : NodeL) (x k j kk : Handle) (h1 : taken (rc σ vl) = false)
    (hk : σ.store.viewL? k = some (.imax j kk)) :
    imaxRulesLHF2 f l r vl (.imax x k) d σ = (do
      let t ← internLHF2 (.imax x kk)
      let m ← internLHF2 (.max t k)
      leqCoreLHF2 f l m d) σ := by
  rw [ir_unfold]
  simp only [rc, hk]
  cases vl with
  | imax a b =>
    simp only [rc] at h1
    rcases hb : σ.store.viewL? b with _ | ((_ | _ | ⟨_, _⟩ | ⟨_, _⟩ | _)) <;> simp_all [taken]
  | _ => rfl

theorem ir_r6 (vl : NodeL) (x k j kk : Handle) (h1 : taken (rc σ vl) = false)
    (hk : σ.store.viewL? k = some (.max j kk)) :
    imaxRulesLHF2 f l r vl (.imax x k) d σ = (do
      let t₁ ← internLHF2 (.imax x j)
      let t₂ ← internLHF2 (.imax x kk)
      let m ← internLHF2 (.max t₁ t₂)
      let ms ← simplifyLHF2 m
      leqCoreLHF2 f l ms d) σ := by
  rw [ir_unfold]
  simp only [rc, hk]
  cases vl with
  | imax a b =>
    simp only [rc] at h1
    rcases hb : σ.store.viewL? b with _ | ((_ | _ | ⟨_, _⟩ | ⟨_, _⟩ | _)) <;> simp_all [taken]
  | _ => rfl

theorem ir_none (vl vr : NodeL) (h1 : taken (rc σ vl) = false) (h2 : taken (rc σ vr) = false) :
    imaxRulesLHF2 f l r vl vr d σ = .ok (none, σ) := by
  rw [ir_unfold]
  cases vl with
  | imax a b =>
    simp only [rc] at h1 ⊢
    cases vr with
    | imax x k =>
      simp only [rc] at h2 ⊢
      rcases hb : σ.store.viewL? b with _ | ((_ | _ | ⟨_, _⟩ | ⟨_, _⟩ | _)) <;>
      rcases hk : σ.store.viewL? k with _ | ((_ | _ | ⟨_, _⟩ | ⟨_, _⟩ | _)) <;> simp_all [taken] <;> rfl
    | _ =>
      rcases hb : σ.store.viewL? b with _ | ((_ | _ | ⟨_, _⟩ | ⟨_, _⟩ | _)) <;> simp_all [taken] <;> rfl
  | _ =>
    cases vr with
    | imax x k =>
      simp only [rc] at h2 ⊢
      rcases hk : σ.store.viewL? k with _ | ((_ | _ | ⟨_, _⟩ | ⟨_, _⟩ | _)) <;> simp_all [taken] <;> rfl
    | _ => rfl

end ir

/-! ## `byCasesLH`, `substSimpLH`, `leqLH` -/

theorem byCases_eq (f : Nat) (q p l r : Handle) (d : Int) :
    byCasesLHF2 f q p l r d = (do
      let z ← internLHF2 .zero
      let l₀ ← substSimpLHF2 p z l
      let r₀ ← substSimpLHF2 p z r
      match ← leqCoreLHF2 f l₀ r₀ d with
      | some true =>
        let sq ← internLHF2 (.succ q)
        let ls ← substSimpLHF2 p sq l
        let rs ← substSimpLHF2 p sq r
        leqCoreLHF2 f ls rs d
      | o => pure o) := by
  rw [byCasesLHF2.eq_def]; try rfl

theorem substSimp_ok {p z u h : Handle} {σ : RState} {st' : Store}
    (hs : substLWF2 σ.store [p] [z] u = some (h, st')) :
    substSimpLHF2 p z u σ = simplifyLHF2 h { σ with store := st' } := by
  rw [substSimpLHF2, rm_get_bind]
  simp only [hs]
  rfl

theorem leq_eq (u v : Handle) :
    leqLHF2 u v = (do
      let u' ← simplifyLHF2 u
      let v' ← simplifyLHF2 v
      let c := formAtLH (← get).store u' v'
      if c ≠ 0 then pure (some (c % 2 == 1)) else
      leqSplitLHF2 Level.splitFuel u' v') := by
  rw [leqLHF2.eq_def]; try rfl

/-- `lvl_leq` where the two simplified levels have a form: its bit 0. -/
theorem leq_form {u v u' v' : Handle} {σ σ₁ σ₂ : RState} (h1 : simplifyLHF2 u σ = .ok (u', σ₁)) (h2 : simplifyLHF2 v σ₁ = .ok (v', σ₂))
    (hc : formAtLH σ₂.store u' v' ≠ 0) : leqLHF2 u v σ = .ok (some (formAtLH σ₂.store u' v' % 2 == 1), σ₂) := by
  rw [leq_eq]
  simp only [bind, StateT.bind, Except.bind, h1, h2, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.pure]
  rw [ite_eq_left hc]; rfl

/-- `lvl_leq` where they have none: the search. -/
theorem leq_noform {u v u' v' : Handle} {σ σ₁ σ₂ : RState} (h1 : simplifyLHF2 u σ = .ok (u', σ₁)) (h2 : simplifyLHF2 v σ₁ = .ok (v', σ₂))
    (hc : formAtLH σ₂.store u' v' = 0) : leqLHF2 u v σ = leqSplitLHF2 Level.splitFuel u' v' σ₂ := by
  rw [leq_eq]
  simp only [bind, StateT.bind, Except.bind, h1, h2, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.pure]
  rw [ite_eq_right (not_not_intro hc)]

end ConLecheX86.F2.Prove.Lvl.LeqModel
