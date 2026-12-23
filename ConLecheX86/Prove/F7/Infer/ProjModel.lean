import ConLecheX86.Prove.F7.Infer.Sig

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env

namespace ConLecheX86.Prove.F7.Infer.Body.Proj

open ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer

/-! ## Monad steps -/

theorem readS_ok' {α : Type} {f : Store → Option α} {σ : RState} {a : α} (h : f σ.store = some a) :
    Red.readS f σ = .ok (a, σ) := by
  show (match f σ.store with | some a => (pure a : RM α) | none => throw Stop.exhausted) σ = _
  rw [h]; rfl

theorem viewE_ok' {h : Handle} {σ : RState} {v : NodeE} (hv : σ.store.viewE? h = some v) :
    viewE h σ = .ok (v, σ) := by
  show (match σ.store.viewE? h with | some v => (pure v : RM NodeE) | none => throw Stop.exhausted) σ = _
  rw [hv]; rfl

theorem lsLen_ok' {h : Handle} {σ : RState} {n : Nat} (hv : σ.store.lsLen? h = some n) :
    lsLen h σ = .ok (n, σ) := by
  show (match σ.store.lsLen? h with | some n => (pure n : RM Nat) | none => throw Stop.exhausted) σ = _
  rw [hv]; rfl

theorem findProjC_ok' (fe : EnvV) (T : Handle) (i : Nat) (σ : RState) :
    findProjC fe T i σ = .ok (fe.findProjV σ.store T i, σ) := rfl

/-! ## The guard on the io view -/

/-! ## The clause -/

/-! ## The spine readers -/

theorem numArgsS_ext {st st' : Store} (hx : st.Ext st') :
    ∀ (h n k : Nat), Red.numArgsS st h n = some k → Red.numArgsS st' h n = some k := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
    intro n k hk
    rw [Red.numArgsS.eq_def] at hk ⊢
    cases hv : st.viewE? h with
    | none => rw [hv] at hk; cases hk
    | some v =>
      rw [hv] at hk
      rw [hx.viewE? hv]
      cases v
      case app f a =>
        change (if f < h then Red.numArgsS st f (n + 1) else none) = some k at hk
        change (if f < h then Red.numArgsS st' f (n + 1) else none) = some k
        by_cases hf : f < h
        · simp only [hf, ↓reduceIte] at hk ⊢; exact ih f hf _ _ hk
        · simp only [hf, ↓reduceIte] at hk; cases hk
      all_goals exact hk

theorem appArgsAccS_ext {st st' : Store} (hx : st.Ext st') :
    ∀ (h : Nat) (acc l : List Handle), Red.appArgsAccS st h acc = some l → Red.appArgsAccS st' h acc = some l := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
    intro acc l hk
    rw [Red.appArgsAccS.eq_def] at hk ⊢
    cases hv : st.viewE? h with
    | none => rw [hv] at hk; cases hk
    | some v =>
      rw [hv] at hk
      rw [hx.viewE? hv]
      cases v
      case app f a =>
        change (if f < h then Red.appArgsAccS st f (a :: acc) else none) = some l at hk
        change (if f < h then Red.appArgsAccS st' f (a :: acc) else none) = some l
        by_cases hf : f < h
        · simp only [hf, ↓reduceIte] at hk ⊢; exact ih f hf _ _ hk
        · simp only [hf, ↓reduceIte] at hk; cases hk
      all_goals exact hk

/-- The count of the spine bounds its arguments' list: the list exists and has the count's length. -/
theorem appArgs_of_numArgs {st : Store} :
    ∀ (h n k : Nat) (acc : List Handle), Red.numArgsS st h n = some k →
      ∃ l, Red.appArgsAccS st h acc = some l ∧ l.length + n = k + acc.length := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
    intro n k acc hk
    rw [Red.numArgsS.eq_def] at hk
    rw [Red.appArgsAccS.eq_def]
    cases hv : st.viewE? h with
    | none => rw [hv] at hk; cases hk
    | some v =>
      rw [hv] at hk
      cases v
      case app f a =>
        change (if f < h then Red.numArgsS st f (n + 1) else none) = some k at hk
        change ∃ l, (if f < h then Red.appArgsAccS st f (a :: acc) else none) = some l ∧ _
        by_cases hf : f < h
        · simp only [hf, ↓reduceIte] at hk ⊢
          obtain ⟨l, hl, hlen⟩ := ih f hf _ _ (a :: acc) hk
          exact ⟨l, hl, by simp only [List.length_cons] at hlen; omega⟩
        · simp only [hf, ↓reduceIte] at hk; cases hk
      all_goals
        have hk' : some n = some k := hk
        injection hk' with e
        subst e
        exact ⟨acc, rfl, by omega⟩

/-- The count of a spine is at most the head handle above the start (each step goes to a smaller handle). -/
theorem numArgsS_le {st : Store} : ∀ (h n k : Nat), Red.numArgsS st h n = some k → k ≤ n + h := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
    intro n k hk
    rw [Red.numArgsS.eq_def] at hk
    cases hv : st.viewE? h with
    | none => rw [hv] at hk; cases hk
    | some v =>
      rw [hv] at hk
      cases v
      case app f a =>
        change (if f < h then Red.numArgsS st f (n + 1) else none) = some k at hk
        by_cases hf : f < h
        · simp only [hf, ↓reduceIte] at hk; have := ih f hf _ _ hk; have hf2 : @LE.le Nat _ (f + 1) h := hf; omega
        · simp only [hf, ↓reduceIte] at hk; cases hk
      all_goals
        have hk' : some n = some k := hk
        injection hk' with e
        omega

/-! ## Live nodes from a well-formed store -/

theorem opt2_isSome {α β γ : Type} {f : α → β → γ} {x : Option α} {y : Option β}
    (h : (ConLecheX86.Model.opt2 f x y).isSome) : x.isSome ∧ y.isSome := by
  cases x <;> cases y <;> simp_all [ConLecheX86.Model.opt2]

theorem live_of_isSome {st : Store} {h : Handle} (hd : (st.decodeE h).isSome) : LiveE st h := by
  obtain ⟨v, hv⟩ := live_of_decodeE hd
  show (st.viewE? h).isSome
  unfold Store.viewE?
  rw [hv]; rfl

/-- The arguments of a spine are live (each is the argument of an app node of a well-formed store). -/
theorem appArgs_live {st : Store} (hwf : st.WF) :
    ∀ (h : Nat) (acc l : List Handle), Red.appArgsAccS st h acc = some l → (∀ x ∈ acc, LiveE st x) →
      ∀ x ∈ l, LiveE st x := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
    intro acc l hk hacc
    rw [Red.appArgsAccS.eq_def] at hk
    cases hv : st.viewE? h with
    | none => rw [hv] at hk; cases hk
    | some v =>
      rw [hv] at hk
      cases v
      case app f a =>
        change (if f < h then Red.appArgsAccS st f (a :: acc) else none) = some l at hk
        by_cases hf : f < h
        · simp only [hf, ↓reduceIte] at hk
          refine ih f hf _ _ hk ?_
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
            rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hs
            exact live_of_isSome (opt2_isSome hs).2
          · exact hacc x hx
        · simp only [hf, ↓reduceIte] at hk; cases hk
      all_goals
        have hk' : some acc = some l := hk
        injection hk' with e
        subst e
        exact hacc

end ConLecheX86.Prove.F7.Infer.Body.Proj
