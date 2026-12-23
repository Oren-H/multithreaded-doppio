-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.Prove.F11.LeafForm
import ConLecheX86.Prove.F11.WalkArena
import ConLecheX86.M1.LinkHC
import ConLecheX86.M1.LinkInternAux

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Leaf.CtorResid

section Gen

variable {σ : Type} [IndCtx σ]

omit [IndCtx σ] in
theorem bind_ok {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s' : σ}
    {b : β} (h : (x >>= f) s = .ok (b, s')) :
    ∃ a s₁, x s = .ok (a, s₁) ∧ f a s₁ = .ok (b, s') := by
  have e : (x >>= f) s = (x s) >>= (fun p => f p.1 p.2) := rfl
  rw [e] at h
  revert h
  cases hx : x s with
  | error e => intro h; exact nomatch h
  | ok p => obtain ⟨a, s₁⟩ := p; intro h; exact ⟨a, s₁, rfl, h⟩

omit [IndCtx σ] in
theorem bind_run {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s₁ : σ} {a : α}
    (h : x s = .ok (a, s₁)) : (x >>= f) s = f a s₁ := by
  have e : (x >>= f) s = (x s) >>= (fun p => f p.1 p.2) := rfl
  rw [e, h]; rfl

omit [IndCtx σ] in
theorem pure_ok {α : Type} {a b : α} {s s' : σ}
    (h : (pure a : AM σ α) s = .ok (b, s')) : b = a ∧ s' = s := by
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

omit [IndCtx σ] in
theorem fail_ok {α : Type} {e : CheckError} {s s' : σ} {a : α}
    (h : (fail e : AM σ α) s = .ok (a, s')) : False := nomatch h

/-- The tag a node view gives (`tagOf`'s answer). -/
def tagV : NodeE → ETag
  | .bvar _ => .bvar | .fvar _ _ => .fvar | .sort _ => .sort | .const _ _ => .const | .app _ _ => .app
  | .lam _ _ => .lam | .forallE _ _ => .forallE | .letE _ _ _ => .letE | .natLit _ => .lit | .strLit _ => .lit
  | .proj _ _ _ => .proj

theorem tagOf_run {h : Handle} {s : σ} {v : NodeE} (hv : (IndCtx.store s).viewE? h = some v) :
    (tagOf h : AM σ ETag) s = .ok (tagV v, s) := by
  show (do match (← getStore).viewE? h with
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
    | none => failDanglingE : AM σ ETag) s = _
  show (match (IndCtx.store s).viewE? h with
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
    | none => failDanglingE : AM σ ETag) s = _
  rw [hv]
  cases v <;> rfl

theorem viewApp_run (h : Handle) (s : σ) :
    (viewApp h : AM σ (Option (Handle × Handle))) s =
      .ok (match (IndCtx.store s).viewE? h with | some (.app f a) => some (f, a) | _ => none, s) := by
  show (match (IndCtx.store s).viewE? h with | some (.app f a) => pure (some (f, a)) | _ => pure none : AM σ _) s = _
  generalize (IndCtx.store s).viewE? h = o
  rcases o with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ <;> rfl

theorem getAppFn_back : ∀ (fuel : Nat) {sa sb sb' : σ} {h r : Handle}, (IndCtx.store sa).WF →
    ((IndCtx.store sa).viewE? h).isSome → (IndCtx.store sa).Ext (IndCtx.store sb) →
    (getAppFn fuel h : AM σ Handle) sb = .ok (r, sb') →
    sb' = sb ∧ (getAppFn fuel h : AM σ Handle) sa = .ok (r, sa)
  | 0, _, _, _, _, _, _, _, _, hr => absurd hr (fun hc => fail_ok hc)
  | fuel + 1, sa, sb, sb', h, r, hwf, hl, hx, hr => by
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hl
    have hwb := hx.viewE? hw
    simp only [getAppFn] at hr ⊢
    rw [bind_run (tagOf_run hwb)] at hr
    rw [bind_run (tagOf_run hw)]
    by_cases ht : ∃ f a, w = .app f a
    · obtain ⟨f, a, rfl⟩ := ht
      simp only [tagV, beq_self_eq_true, ite_true] at hr ⊢
      rw [bind_run (viewApp_run h sb), hwb] at hr
      rw [bind_run (viewApp_run h sa), hw]
      have hf := (echild2 hwf hw (Or.inl rfl)).1
      exact getAppFn_back fuel hwf hf hx hr
    · have hne : (tagV w == ETag.app) = false := by
        cases w <;> simp_all [tagV]
      rw [hne] at hr ⊢
      simp only [Bool.false_eq_true, ite_false] at hr ⊢
      obtain ⟨rfl, rfl⟩ := pure_ok hr
      exact ⟨rfl, rfl⟩

/-- **`getAppArgs` read back** (as `getAppFn_back`). -/
theorem getAppArgs_back : ∀ (fuel : Nat) {sa sb sb' : σ} {h : Handle} {r : List Handle}, (IndCtx.store sa).WF →
    ((IndCtx.store sa).viewE? h).isSome → (IndCtx.store sa).Ext (IndCtx.store sb) →
    (getAppArgs fuel h : AM σ (List Handle)) sb = .ok (r, sb') →
    sb' = sb ∧ (getAppArgs fuel h : AM σ (List Handle)) sa = .ok (r, sa)
  | 0, _, _, _, _, _, _, _, _, hr => absurd hr (fun hc => fail_ok hc)
  | fuel + 1, sa, sb, sb', h, r, hwf, hl, hx, hr => by
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hl
    have hwb := hx.viewE? hw
    simp only [getAppArgs] at hr ⊢
    rw [bind_run (tagOf_run hwb)] at hr
    rw [bind_run (tagOf_run hw)]
    by_cases ht : ∃ f a, w = .app f a
    · obtain ⟨f, a, rfl⟩ := ht
      simp only [tagV, beq_self_eq_true, ite_true] at hr ⊢
      rw [bind_run (viewApp_run h sb), hwb] at hr
      rw [bind_run (viewApp_run h sa), hw]
      simp only at hr ⊢
      have hf := (echild2 hwf hw (Or.inl rfl)).1
      obtain ⟨as, s1, h1, h2⟩ := bind_ok hr
      obtain ⟨rfl, h1'⟩ := getAppArgs_back fuel hwf hf hx h1
      obtain ⟨rfl, rfl⟩ := pure_ok h2
      exact ⟨rfl, by rw [bind_run h1']; rfl⟩
    · have hne : (tagV w == ETag.app) = false := by
        cases w <;> simp_all [tagV]
      rw [hne] at hr ⊢
      simp only [Bool.false_eq_true, ite_false] at hr ⊢
      obtain ⟨rfl, rfl⟩ := pure_ok hr
      exact ⟨rfl, rfl⟩

theorem take_succ_eq {as : List Handle} {t : Nat} (ht : t < as.length) :
    as.take (t + 1) = as.take t ++ [as[t]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem ht]
  rfl

/-- **A step of the text's argument loop**: at a live `cur` whose spine is the first `t > 0` arguments, `cur` is an
`app f a`, `a` is argument `t - 1` and `f`'s spine is the first `t - 1`. -/
theorem args_step {fuel : Nat} {s : σ} {cur : Handle} {as : List Handle} {t : Nat} (hwf : (IndCtx.store s).WF)
    (hl : ((IndCtx.store s).viewE? cur).isSome)
    (hg : (getAppArgs fuel cur : AM σ (List Handle)) s = .ok (as.take t, s)) (ht : 0 < t) (htk : t ≤ as.length) :
    ∃ f a fuel', fuel = fuel' + 1 ∧ (IndCtx.store s).viewE? cur = some (.app f a) ∧
      as[t - 1]'(by omega) = a ∧ (getAppArgs fuel' f : AM σ (List Handle)) s = .ok (as.take (t - 1), s) := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hl
  cases fuel with
  | zero => exact absurd hg (fun hc => fail_ok hc)
  | succ fuel =>
    simp only [getAppArgs] at hg
    rw [bind_run (tagOf_run hw)] at hg
    by_cases hap : ∃ f a, w = .app f a
    · obtain ⟨f, a, rfl⟩ := hap
      simp only [tagV, beq_self_eq_true, ite_true] at hg
      rw [bind_run (viewApp_run cur s), hw] at hg
      simp only at hg
      have hf := (echild2 hwf hw (Or.inl rfl)).1
      obtain ⟨as', s1, h1, h2⟩ := bind_ok hg
      obtain ⟨rfl, -⟩ := getAppArgs_back fuel hwf hf (Store.Ext.refl _) h1
      obtain ⟨he, -⟩ := pure_ok h2
      obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      rw [take_succ_eq (by omega)] at he
      have hl1 : (as.take t').length = as'.length := by
        have := congrArg List.length he
        simp only [List.length_append, List.length_singleton] at this
        omega
      obtain ⟨e1, e2⟩ := List.append_inj he hl1
      simp only [List.cons.injEq, and_true] at e2
      refine ⟨f, a, fuel, rfl, hw, ?_, ?_⟩
      · simpa using e2
      · rw [show t' + 1 - 1 = t' by omega, e1]; exact h1
    · have hne : (tagV w == ETag.app) = false := by
        cases w <;> simp_all [tagV]
      rw [hne] at hg
      simp only [Bool.false_eq_true, ite_false] at hg
      obtain ⟨he, -⟩ := pure_ok hg
      have := congrArg List.length he
      simp only [List.length_take, List.length_nil] at this
      omega

/-! ## The parameter bvars: the rest of `structPsAt`'s run -/

end Gen

theorem take_eq_iff {st : Store} (hwf : st.WF) {as ps : List Handle} {nP o : Nat} (hlen : ps.length = nP)
    (hk : nP ≤ as.length)
    (hps : ∀ j (hj : j < nP), st.viewE? (ps[j]'(by omega)) = some (.bvar (o + nP - 1 - j))) :
    (as.take ps.length == ps) = true ↔
      ∀ j (hj : j < nP), st.viewE? (as[j]'(by omega)) = some (.bvar (o + nP - 1 - j)) := by
  rw [beq_iff_eq, hlen]
  constructor
  · intro he j hj
    have e : (as.take nP)[j]'(by simp; omega) = ps[j]'(by omega) := by simp only [he]
    rw [List.getElem_take] at e
    rw [e]; exact hps j hj
  · intro hv
    apply List.ext_getElem
    · simp only [List.length_take]; omega
    · intro j h1 h2
      simp only [List.length_take] at h1
      rw [List.getElem_take]
      exact ConLecheX86.Link.viewE_inj hwf (hv j (by omega)) (hps j (by omega))

end ConLecheX86.Prove.F11.Leaf.CtorResid
