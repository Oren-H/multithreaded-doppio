-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-agua (https://github.com/leanprover/con-agua, commit 1dece27ea7fc; Apache License 2.0: LICENSES/con-agua-LICENSE), changed.
import ConLecheX86.M4b.Shim
import ConLecheX86.Prove.Store.Views
import ConLecheX86.Prove.F11.WalkArena
open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.Prove.F11.G0.StripModel

/-! ## The pure value -/

/-- The binder of tag `tg` (6 = `lam`, 7 = `forallE`): its domain and body; `none` for any other node. -/
def bindT (tg : Nat) : NodeE → Option (Handle × Handle)
  | .lam t b => if tg = 6 then some (t, b) else none
  | .forallE t b => if tg = 7 then some (t, b) else none
  | _ => none

/-- **The strip of `n` binders of tag `tg`** from `h` in the store `st`: the domains (outermost first) and the
body; `none` when a node before the `n`-th binder is no binder of tag `tg`. -/
def stripP (st : Store) (tg : Nat) : Nat → Handle → Option (List Handle × Handle)
  | 0, h => some ([], h)
  | k + 1, h => match (st.viewE? h).bind (bindT tg) with
    | some (t, b) => (stripP st tg k b).map (fun p => (t :: p.1, p.2))
    | none => none

theorem stripP_zero (st : Store) (tg : Nat) (h : Handle) : stripP st tg 0 h = some ([], h) := rfl

theorem stripP_ne {st : Store} {tg : Nat} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    (hb : bindT tg v = none) (k : Nat) : stripP st tg (k + 1) h = none := by
  simp only [stripP, hv, Option.bind_some, hb]

theorem stripP_bind {st : Store} {tg : Nat} {h t b : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    (hb : bindT tg v = some (t, b)) (k : Nat) :
    stripP st tg (k + 1) h = (stripP st tg k b).map (fun p => (t :: p.1, p.2)) := by
  simp only [stripP, hv, Option.bind_some, hb]

/-- The body of a strip (`.2`) and its being some are those of the strip after one more binder. -/
theorem body_bind {st : Store} {tg : Nat} {h t b : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    (hb : bindT tg v = some (t, b)) (k : Nat) :
    (stripP st tg (k + 1) h).map (·.2) = (stripP st tg k b).map (·.2) := by
  rw [stripP_bind hv hb, Option.map_map]
  rfl

/-- The binder test is the tag test (`Store.tagOf`, the header's tag byte), for the two tags of the text. -/
theorem bindT_tag {tg : Nat} (htg : tg = 6 ∨ tg = 7) (v : NodeE) :
    (bindT tg v).isSome = true ↔ ConLecheX86.Prove.Store.tagOf (.e v) = tg := by
  rcases htg with rfl | rfl <;> cases v <;> simp [bindT, ConLecheX86.Prove.Store.tagOf]

/-- A binder of tag `tg` is a `lam` or a `forallE` node: its two fields are word 1's halves. -/
theorem bindT_some {tg : Nat} {v : NodeE} {t b : Handle} (h : bindT tg v = some (t, b)) :
    v = .lam t b ∨ v = .forallE t b := by
  cases v <;> simp only [bindT] at h <;> (try split at h) <;> simp_all

theorem bindT_none {tg : Nat} (htg : tg = 6 ∨ tg = 7) {v : NodeE}
    (h : ConLecheX86.Prove.Store.tagOf (.e v) ≠ tg) : bindT tg v = none := by
  cases hb : bindT tg v with
  | none => rfl
  | some p => exact absurd ((bindT_tag htg v).1 (by rw [hb]; rfl)) h

theorem bindT_of_tag {tg : Nat} (htg : tg = 6 ∨ tg = 7) {v : NodeE}
    (h : ConLecheX86.Prove.Store.tagOf (.e v) = tg) : ∃ t b, bindT tg v = some (t, b) := by
  have := (bindT_tag htg v).2 h
  obtain ⟨⟨t, b⟩, hp⟩ := Option.isSome_iff_exists.mp this
  exact ⟨t, b, hp⟩

/-- The body of a strip is a node of the store (or the start itself, `n = 0`): it is an expression node when the
start is. -/
theorem stripP_body_view {st : Store} (hwf : st.WF) {tg : Nat} :
    ∀ (k : Nat) {h : Handle}, (st.viewE? h).isSome = true → ∀ {p : List Handle × Handle},
      stripP st tg k h = some p → (st.viewE? p.2).isSome = true
  | 0, h, hh, p, hp => by
    simp only [stripP, Option.some.injEq] at hp
    subst hp; exact hh
  | k + 1, h, hh, p, hp => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hh
    cases hb : bindT tg v with
    | none => rw [stripP_ne hv hb] at hp; cases hp
    | some tb =>
      obtain ⟨t, b⟩ := tb
      rw [stripP_bind hv hb] at hp
      have hkb : (st.viewE? b).isSome = true := by
        rcases bindT_some hb with rfl | rfl
        · exact (ConLecheX86.Prove.F11.echild2 hwf hv (Or.inr (Or.inl rfl))).2.1
        · exact (ConLecheX86.Prove.F11.echild2 hwf hv (Or.inr (Or.inr rfl))).2.1
      cases hq : stripP st tg k b with
      | none => rw [hq] at hp; cases hp
      | some q =>
        rw [hq] at hp
        simp only [Option.map_some, Option.some.injEq] at hp
        subst hp
        exact stripP_body_view hwf k (p := q) hkb hq

/-! ## The model's runs -/

section Run

variable {σ : Type} [IndCtx σ]

/-- The kind of an expression node as the model's `tagOf` answers it. -/
def etag : NodeE → ETag
  | .bvar _ => .bvar | .fvar _ _ => .fvar | .sort _ => .sort | .const _ _ => .const | .app _ _ => .app
  | .lam _ _ => .lam | .forallE _ _ => .forallE | .letE _ _ _ => .letE | .natLit _ => .lit | .strLit _ => .lit
  | .proj _ _ _ => .proj

theorem tagOf_run {s : σ} {h : Handle} {v : NodeE} (hv : (IndCtx.store s).viewE? h = some v) :
    (tagOf h : AM σ ETag) s = .ok (etag v, s) := by
  have e : (tagOf h : AM σ ETag) s = (match (IndCtx.store s).viewE? h with
    | some (.bvar _) => pure .bvar
    | some (.fvar _ _) => pure .fvar
    | some (.sort _) => pure .sort
    | some (.const _ _) => pure .const
    | some (.app _ _) => pure .app
    | some (.lam _ _) => pure .lam
    | some (.forallE _ _) => pure .forallE
    | some (.letE _ _ _) => pure .letE
    | some (.natLit _) | some (.strLit _) => pure .lit
    | some (.proj _ _ _) => pure .proj
    | none => failDanglingE : AM σ ETag) s := rfl
  rw [e, hv]
  cases v <;> rfl

/-- The binder projection of a node (the model's `viewBind`). -/
def bindV : NodeE → Option (Handle × Handle)
  | .lam t b | .forallE t b => some (t, b)
  | _ => none

theorem viewBind_run {s : σ} {h : Handle} {v : NodeE} (hv : (IndCtx.store s).viewE? h = some v) :
    (viewBind h : AM σ (Option (Handle × Handle))) s = .ok (bindV v, s) := by
  have e : (viewBind h : AM σ (Option (Handle × Handle))) s = (match (IndCtx.store s).viewE? h with
    | some (.lam t b) | some (.forallE t b) => pure (some (t, b))
    | _ => pure none : AM σ (Option (Handle × Handle))) s := rfl
  rw [e, hv]
  cases v <;> rfl

omit [IndCtx σ] in
theorem bind_run {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s' : σ} {a : α}
    (hx : x s = .ok (a, s')) : (x >>= f) s = f a s' := by
  show (do let (a, s) ← x s; f a s : Except Exit (β × σ)) = _
  rw [hx]; rfl

/-- The body of the model's two strips, for the kind `et` (`lam` or `forallE`), with the recursion `rec`. -/
def stripStep (et : ETag) (rec : Handle → AM σ (Option (List Handle × Handle))) (h : Handle) :
    AM σ (Option (List Handle × Handle)) := do
  if (← tagOf h) == et then
    match ← viewBind h with
    | none => failDanglingE
    | some (ty, b) => do
      match ← rec b with
      | some p => pure (some (ty :: p.1, p.2))
      | none => pure none
  else pure none

theorem stripPis_succ (k : Nat) (h : Handle) :
    (stripPis (k + 1) h : AM σ _) = stripStep .forallE (stripPis k) h := rfl

theorem stripLams_succ (k : Nat) (h : Handle) :
    (stripLams (k + 1) h : AM σ _) = stripStep .lam (stripLams k) h := rfl

/-- The tag number of a binder kind. -/
def etNum : ETag → Nat
  | .lam => 6
  | .forallE => 7
  | _ => 0

/-- One step of a strip on a node `v` at `h`, from the strip of its body. -/
theorem stripStep_run {et : ETag} (het : et = .lam ∨ et = .forallE)
    {rec : Handle → AM σ (Option (List Handle × Handle))} {s : σ} {h : Handle} {v : NodeE}
    (hwf : (IndCtx.store s).WF) (hv : (IndCtx.store s).viewE? h = some v) (k : Nat)
    (hrec : ∀ b, ((IndCtx.store s).viewE? b).isSome = true →
      rec b s = .ok (stripP (IndCtx.store s) (etNum et) k b, s)) :
    stripStep et rec h s = .ok (stripP (IndCtx.store s) (etNum et) (k + 1) h, s) := by
  unfold stripStep
  rw [bind_run (tagOf_run hv)]
  by_cases hk : etag v = et
  ·
    have hlb : ∃ t b, v = .lam t b ∧ et = .lam ∨ v = .forallE t b ∧ et = .forallE := by
      rcases het with rfl | rfl <;> cases v <;> simp_all [etag]
    obtain ⟨t, b, hlb⟩ := hlb
    have hbt : bindT (etNum et) v = some (t, b) := by
      rcases hlb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    have hkb : ((IndCtx.store s).viewE? b).isSome = true := by
      rcases hlb with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact (ConLecheX86.Prove.F11.echild2 hwf hv (Or.inr (Or.inl rfl))).2.1
      · exact (ConLecheX86.Prove.F11.echild2 hwf hv (Or.inr (Or.inr rfl))).2.1
    rw [hk, beq_self_eq_true, if_pos rfl, bind_run (viewBind_run hv)]
    have hvb : bindV v = some (t, b) := by
      rcases hlb with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
    rw [hvb]
    show (rec b >>= fun o => match o with
      | some p => pure (some (t :: p.1, p.2))
      | none => pure none) s = _
    rw [bind_run (hrec b hkb), stripP_bind hv hbt]
    cases stripP (IndCtx.store s) (etNum et) k b <;> rfl
  ·
    have hne : (etag v == et) = false := by simpa using hk
    rw [hne]
    have hbt : bindT (etNum et) v = none := by
      rcases het with rfl | rfl <;> cases v <;> simp_all [etag, bindT, etNum]
    rw [stripP_ne hv hbt]
    rfl

/-- **`stripPis` answers `stripP st 7`** on a well-formed store, from an expression node, the state unchanged. -/
theorem stripPis_ok {s : σ} (hwf : (IndCtx.store s).WF) :
    ∀ (k : Nat) (h : Handle), ((IndCtx.store s).viewE? h).isSome = true →
      (stripPis k h : AM σ _) s = .ok (stripP (IndCtx.store s) 7 k h, s)
  | 0, _, _ => rfl
  | k + 1, h, hh => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hh
    rw [stripPis_succ]
    exact stripStep_run (et := .forallE) (Or.inr rfl) hwf hv k fun b hb => stripPis_ok hwf k b hb

/-- **`stripLams` answers `stripP st 6`** on a well-formed store, from an expression node, the state unchanged. -/
theorem stripLams_ok {s : σ} (hwf : (IndCtx.store s).WF) :
    ∀ (k : Nat) (h : Handle), ((IndCtx.store s).viewE? h).isSome = true →
      (stripLams k h : AM σ _) s = .ok (stripP (IndCtx.store s) 6 k h, s)
  | 0, _, _ => rfl
  | k + 1, h, hh => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hh
    rw [stripLams_succ]
    exact stripStep_run (et := .lam) (Or.inl rfl) hwf hv k fun b hb => stripLams_ok hwf k b hb

end Run

end ConLecheX86.Prove.F11.G0.StripModel
