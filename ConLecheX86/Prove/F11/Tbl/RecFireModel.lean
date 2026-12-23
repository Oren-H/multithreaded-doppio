-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.Prove.F11.Tbl.Contracts
import ConLecheX86.M1.LinkBase

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

set_option linter.unusedVariables false

namespace ConLecheX86.Prove.F11.Tbl.RecFire

/-! ## The model's views, forward -/

section Views

variable (I : IndCtx RState)

/-- The tag of a node view. -/
def tagV : NodeE → ETag
  | .bvar _ => .bvar | .fvar _ _ => .fvar | .sort _ => .sort | .const _ _ => .const | .app _ _ => .app
  | .lam _ _ => .lam | .forallE _ _ => .forallE | .letE _ _ _ => .letE | .natLit _ => .lit | .strLit _ => .lit
  | .proj _ _ _ => .proj

theorem viewApp_apply (h : Handle) (s : RState) :
    @viewApp RState I h s =
      .ok (match (I.store s).viewE? h with | some (.app f a) => some (f, a) | _ => none, s) := by
  show (match (I.store s).viewE? h with | some (.app f a) => pure (some (f, a)) | _ => pure none :
    AM RState _) s = _
  generalize (I.store s).viewE? h = o
  rcases o with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ <;> rfl

theorem bind_ok' {α β : Type} {x : RM α} {f : α → RM β} {s s' : RState} {b : β}
    (h : (x >>= f) s = .ok (b, s')) : ∃ a s₁, x s = .ok (a, s₁) ∧ f a s₁ = .ok (b, s') := by
  have e : (x >>= f) s = (x s) >>= (fun p => f p.1 p.2) := rfl
  rw [e] at h
  revert h
  cases hx : x s with
  | error e => intro h; exact nomatch h
  | ok p => obtain ⟨a, s₁⟩ := p; intro h; exact ⟨a, s₁, rfl, h⟩

theorem pure_ok' {α : Type} {a b : α} {s s' : RState} (h : (Pure.pure a : RM α) s = .ok (b, s')) :
    b = a ∧ s' = s := by
  simp only [Pure.pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem fail_ok' {α : Type} {e : CheckError} {s s' : RState} {a : α}
    (h : (fail e : AM RState α) s = .ok (a, s')) : False := nomatch h

theorem tagV_app {v : NodeE} (h : tagV v = .app) : ∃ f a, v = .app f a := by
  cases v <;> simp [tagV] at h ⊢

theorem tagOf_ok {σ : RState} {h : Handle} {v : NodeE} (hv : (I.store σ).viewE? h = some v) :
    @Ind.tagOf RState I h σ = .ok (tagV v, σ) := by
  unfold Ind.tagOf
  show (match (I.store σ).viewE? h with
    | some (.bvar _) => Pure.pure .bvar
    | some (.fvar _ _) => Pure.pure .fvar
    | some (.sort _) => Pure.pure .sort
    | some (.const _ _) => Pure.pure .const
    | some (.app _ _) => Pure.pure .app
    | some (.lam _ _) => Pure.pure .lam
    | some (.forallE _ _) => Pure.pure .forallE
    | some (.letE _ _ _) => Pure.pure .letE
    | some (.natLit _) | some (.strLit _) => Pure.pure .lit
    | some (.proj _ _ _) => Pure.pure .proj
    | none => failDanglingE : AM RState ETag) σ = _
  rw [hv]
  cases v <;> rfl

theorem tagOf_inv {σ σ' : RState} {h : Handle} {t : ETag} (hr : @Ind.tagOf RState I h σ = .ok (t, σ')) :
    σ' = σ ∧ ∃ v, (I.store σ).viewE? h = some v ∧ t = tagV v := by
  cases hv : (I.store σ).viewE? h with
  | none =>
    unfold Ind.tagOf at hr
    have : (match (I.store σ).viewE? h with
      | some (.bvar _) => Pure.pure .bvar
      | some (.fvar _ _) => Pure.pure .fvar
      | some (.sort _) => Pure.pure .sort
      | some (.const _ _) => Pure.pure .const
      | some (.app _ _) => Pure.pure .app
      | some (.lam _ _) => Pure.pure .lam
      | some (.forallE _ _) => Pure.pure .forallE
      | some (.letE _ _ _) => Pure.pure .letE
      | some (.natLit _) | some (.strLit _) => Pure.pure .lit
      | some (.proj _ _ _) => Pure.pure .proj
      | none => failDanglingE : AM RState ETag) σ = .ok (t, σ') := hr
    rw [hv] at this
    exact nomatch this
  | some v =>
    rw [tagOf_ok I hv] at hr
    cases hr
    exact ⟨rfl, v, rfl, rfl⟩

theorem viewBind_ok_pi {σ : RState} {h ty b : Handle} (hv : (I.store σ).viewE? h = some (.forallE ty b)) :
    @viewBind RState I h σ = .ok (some (ty, b), σ) := by
  show (match (I.store σ).viewE? h with
    | some (.lam t b) | some (.forallE t b) => pure (some (t, b)) | _ => pure none : AM RState _) σ = _
  rw [hv]; rfl

theorem viewConst_ok {σ : RState} {h n us : Handle} (hv : (I.store σ).viewE? h = some (.const n us)) :
    @viewConst RState I h σ = .ok (some (n, us), σ) := by
  show (match (I.store σ).viewE? h with | some (.const n us) => pure (some (n, us)) | _ => pure none :
    AM RState _) σ = _
  rw [hv]; rfl

theorem viewLs_ok {σ : RState} {h : Handle} {ls : List Handle} (hv : (I.store σ).viewLs? h = some ls) :
    @viewLs RState I h σ = .ok (ls, σ) := by
  show (match (I.store σ).viewLs? h with | some v => pure v | none => failDanglingLs : AM RState _) σ = _
  rw [hv]; rfl

/-- `getAppFn` reads only: the state is unchanged. -/
theorem getAppFn_same : ∀ (fuel : Nat) {s s' : RState} {h r : Handle},
    @getAppFn RState I fuel h s = .ok (r, s') → s' = s
  | 0, s, s', h, r, hr => absurd hr (fun hc => fail_ok' hc)
  | fuel + 1, s, s', h, r, hr => by
    simp only [getAppFn] at hr
    obtain ⟨t, s1, h1, h2⟩ := bind_ok' hr
    obtain ⟨rfl, v, hv, rfl⟩ := tagOf_inv I h1
    by_cases ht : tagV v = .app
    · obtain ⟨f, a, rfl⟩ := tagV_app ht
      rw [ht, ite_eq_left_of_eq_true _ _ (by simp)] at h2
      obtain ⟨o, s2, h3, h4⟩ := bind_ok' h2
      rw [viewApp_apply, hv] at h3
      cases h3
      exact getAppFn_same fuel h4
    · rw [ite_eq_right_of_eq_false _ _ (by simpa using ht)] at h2
      exact (pure_ok' h2).2

/-- `getAppArgs` reads only: the state is unchanged. -/
theorem getAppArgs_same : ∀ (fuel : Nat) {s s' : RState} {h : Handle} {r : List Handle},
    @getAppArgs RState I fuel h s = .ok (r, s') → s' = s
  | 0, s, s', h, r, hr => absurd hr (fun hc => fail_ok' hc)
  | fuel + 1, s, s', h, r, hr => by
    simp only [getAppArgs] at hr
    obtain ⟨t, s1, h1, h2⟩ := bind_ok' hr
    obtain ⟨rfl, v, hv, rfl⟩ := tagOf_inv I h1
    by_cases ht : tagV v = .app
    · obtain ⟨f, a, rfl⟩ := tagV_app ht
      rw [ht, ite_eq_left_of_eq_true _ _ (by simp)] at h2
      obtain ⟨o, s2, h3, h4⟩ := bind_ok' h2
      rw [viewApp_apply, hv] at h3
      cases h3
      obtain ⟨as, s3, h5, h6⟩ := bind_ok' h4
      obtain ⟨-, rfl⟩ := pure_ok' h6
      exact getAppArgs_same fuel h5
    · rw [ite_eq_right_of_eq_false _ _ (by simpa using ht)] at h2
      exact (pure_ok' h2).2

end Views

/-! ## The runs of `recFire`, one per exit of the text -/

section Runs

variable (I : IndCtx RState)

/-! ### The callees' models, taken apart -/

theorem strip_inv {n e : Handle} {v : Option Handle} {σ σ' : RState}
    (h : (do let r ← @stripPis RState I n e; pure (r.map (·.2)) : RM (Option Handle)) σ = .ok (v, σ')) :
    ∃ r, @stripPis RState I n e σ = .ok (r, σ') ∧ v = r.map (·.2) := by
  obtain ⟨r, s1, h1, h2⟩ := bind_ok' h
  obtain ⟨rfl, rfl⟩ := pure_ok' h2
  exact ⟨r, h1, rfl⟩

theorem spine_inv {e : Handle} {v : Nat × Handle} {σ σ' : RState}
    (h : (do let h ← @getAppFn RState I coreWalkFuel e; let as ← @getAppArgs RState I coreWalkFuel e; Pure.pure (as.length, h) : RM (Nat × Handle)) σ = .ok (v, σ')) :
    σ' = σ ∧ ∃ args, @getAppFn RState I coreWalkFuel e σ = .ok (v.2, σ) ∧
      @getAppArgs RState I coreWalkFuel e σ = .ok (args, σ) ∧ v.1 = args.length := by
  obtain ⟨hd, s1, h1, h2⟩ := bind_ok' h
  obtain ⟨as, s2, h3, h4⟩ := bind_ok' h2
  obtain ⟨rfl, rfl⟩ := pure_ok' h4
  obtain rfl := getAppFn_same I _ h1
  obtain rfl := getAppArgs_same I _ h3
  exact ⟨rfl, as, h1, h3, rfl⟩

theorem pure_inv {σ σ' : RState} {u : Unit} (h : (pure () : RM Unit) σ = .ok (u, σ')) : σ' = σ :=
  (pure_ok' h).2

end Runs

/-- **The pins' loop has done `ps`** (the first `ps.length` of `L`), the state now `σj`: every run of the rest of
the `mapM` from `σj` makes the whole run `r` answer `.nested lvls (ps ++ rest)`. -/
def DoneP (r : Except Stop (RecRuleFireH × RState)) (lvls L : List Handle) (f : Handle → RM Handle)
    (ps : List Handle) (σj : RState) : Prop :=
  ∀ rest σ', (L.drop ps.length).mapM f σj = .ok (rest, σ') → r = .ok (.nested lvls (ps ++ rest), σ')

theorem DoneP.start {r : Except Stop (RecRuleFireH × RState)} {lvls L : List Handle} {f : Handle → RM Handle}
    {σ1 : RState} (h : ∀ ps σ', L.mapM f σ1 = .ok (ps, σ') → r = .ok (.nested lvls ps, σ')) :
    DoneP r lvls L f [] σ1 := by
  intro rest σ' hr
  simpa using h rest σ' (by simpa using hr)

theorem DoneP.step {r : Except Stop (RecRuleFireH × RState)} {lvls L : List Handle} {f : Handle → RM Handle}
    {ps : List Handle} {σj σk : RState} {p : Handle} (hd : DoneP r lvls L f ps σj) (hj : ps.length < L.length)
    (hf : f L[ps.length] σj = .ok (p, σk)) : DoneP r lvls L f (ps ++ [p]) σk := by
  intro rest σ' hr
  have e : L.drop ps.length = L[ps.length] :: L.drop (ps.length + 1) := List.drop_eq_getElem_cons hj
  have h2 : (L.drop ps.length).mapM f σj = .ok (p :: rest, σ') := by
    rw [e, List.mapM_cons, RM.bind_ok hf]
    rw [List.length_append, List.length_singleton] at hr
    rw [RM.bind_ok hr]; rfl
  rw [hd _ _ h2, List.append_assoc]; rfl

theorem DoneP.last {r : Except Stop (RecRuleFireH × RState)} {lvls L : List Handle} {f : Handle → RM Handle}
    {ps : List Handle} {σj : RState} (hd : DoneP r lvls L f ps σj) (hl : L.length ≤ ps.length) :
    r = .ok (.nested lvls ps, σj) := by
  have := hd [] σj (by rw [List.drop_eq_nil_of_le hl]; rfl)
  simpa using this

/-! ## The store's views through the arena -/

theorem viewE_of_decodeE' {st : Store} {c : Handle} (hd : (st.decodeE c).isSome) : (st.viewE? c).isSome := by
  rw [Store.decodeE.eq_def] at hd
  cases hc : st.viewE? c with
  | none => rw [hc] at hd; simp at hd
  | some _ => rfl

theorem tag_pi_iff (v : NodeE) : ConLecheX86.Prove.Store.tagOf (.e v) = 7 ↔ ∃ ty b, v = .forallE ty b := by
  cases v <;> simp [ConLecheX86.Prove.Store.tagOf]

theorem tag_const_iff (v : NodeE) : ConLecheX86.Prove.Store.tagOf (.e v) = 4 ↔ ∃ n us, v = .const n us := by
  cases v <;> simp [ConLecheX86.Prove.Store.tagOf]

theorem round8_mul8 (n : Nat) : round8 (8 * n) = 8 * n := by
  unfold round8; omega

end ConLecheX86.Prove.F11.Tbl.RecFire
