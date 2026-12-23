-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.M4b.ClassRead
import ConLecheX86.M4b.Proof.Rerun
import ConLecheX86.Prove.Env.InstallQuotLem

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind
open ConLecheX86.Link.Rerun

namespace ConLecheX86.Prove.F11.EnvKeepRead

section Gen
variable {σ ε : Type}

/-- `pure` answered: the value and the state are the ones it was given. -/
theorem gen_pure_ok {α : Type} {a b : α} {s s' : σ}
    (h : (pure a : StateT σ (Except ε) α) s = .ok (b, s')) : b = a ∧ s' = s := by
  have he : ((a, s) : α × σ) = (b, s') := Except.ok.inj h
  exact ⟨(congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩

/-- A `do` step answered: both halves answered, through one intermediate state. -/
theorem gen_bind_ok {α β : Type} {x : StateT σ (Except ε) α} {f : α → StateT σ (Except ε) β}
    {s s' : σ} {b : β} (h : (x >>= f) s = .ok (b, s')) :
    ∃ a s₁, x s = .ok (a, s₁) ∧ f a s₁ = .ok (b, s') := by
  have e : (x >>= f) s = (x s) >>= (fun p => f p.1 p.2) := rfl
  rw [e] at h
  revert h
  cases hx : x s with
  | error e => intro h; exact nomatch h
  | ok p =>
    obtain ⟨a, s₁⟩ := p
    intro h
    exact ⟨a, s₁, rfl, h⟩

/-- `throw` never answers. -/
theorem gen_throw_ok {α : Type} {e : ε} {s s' : σ} {a : α}
    (h : (throw e : StateT σ (Except ε) α) s = .ok (a, s')) : False := nomatch h

/-- **An `ok` run relates the state before to the state after by `R`.** -/
def Keeps (R : σ → σ → Prop) {α : Type} (c : StateT σ (Except ε) α) : Prop :=
  ∀ (s s' : σ) (a : α), c s = .ok (a, s') → R s s'

theorem keeps_pure (R : σ → σ → Prop) (hr : ∀ s, R s s) {α : Type} (a : α) :
    Keeps (ε := ε) R (pure a) := by
  intro s s' _ h
  rw [(gen_pure_ok h).2]
  exact hr s

theorem keeps_bind {R : σ → σ → Prop} (ht : ∀ a b c, R a b → R b c → R a c) {α β : Type}
    {c : StateT σ (Except ε) α} {f : α → StateT σ (Except ε) β} (hc : Keeps R c)
    (hf : ∀ a, Keeps R (f a)) : Keeps R (c >>= f) := by
  intro s s' b h
  obtain ⟨a, s₁, h1, h2⟩ := gen_bind_ok h
  exact ht s s₁ s' (hc s s₁ a h1) (hf a s₁ s' b h2)

/-- A weaker relation is kept too. -/
theorem keeps_mono {R R' : σ → σ → Prop} (hm : ∀ s s', R s s' → R' s s') {α : Type}
    {c : StateT σ (Except ε) α} (h : Keeps R c) : Keeps R' c :=
  fun s s' a hr => hm s s' (h s s' a hr)

/-- A run that cannot answer keeps everything, vacuously. -/
theorem keeps_never {R : σ → σ → Prop} {α : Type} {c : StateT σ (Except ε) α}
    (hn : ∀ (s : σ) (a : α) (s' : σ), c s ≠ .ok (a, s')) : Keeps R c :=
  fun s s' a h => absurd h (hn s a s')

theorem keeps_throw {R : σ → σ → Prop} {α : Type} (e : ε) :
    Keeps R (throw e : StateT σ (Except ε) α) := fun _ _ _ h => (gen_throw_ok h).elim

end Gen

variable {σ : Type} [IndCtx σ]

/-- **A run that ends `ok` leaves the state untouched.** -/
def StateSame {α : Type} (c : AM σ α) : Prop :=
  ∀ (s s' : σ) (a : α), c s = .ok (a, s') → s' = s

abbrev DeclFlags (st st' : Store) : Prop :=
  (st'.decl, st'.natRes, st'.strRes) = (st.decl, st.natRes, st.strRes)

theorem DeclFlags.refl' (st : Store) : DeclFlags st st := rfl

theorem DeclFlags.trans' {a b c : Store} (h1 : DeclFlags a b) (h2 : DeclFlags b c) : DeclFlags a c :=
  h2.trans h1

/-- The three equations, for a caller that wants `StoreStep`'s form. -/
theorem DeclFlags.parts {st st' : Store} (h : DeclFlags st st') :
    st'.decl = st.decl ∧ st'.natRes = st.natRes ∧ st'.strRes = st.strRes := by
  simp only [Prod.mk.injEq] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

/-- **A successful intern keeps all three** — `intern_decl`'s own case split gives the flags with it. -/
theorem intern_flags {st st' : Store} {v : Node} {h : Handle} (hi : st.intern v = some (h, st')) :
    DeclFlags st st' := by
  rcases ConLecheX86.Link.intern_cases hi with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · rfl
  · rfl

def DeclKeep {α : Type} (c : AM σ α) : Prop :=
  ∀ (s s' : σ) (a : α), c s = .ok (a, s') → DeclFlags (IndCtx.store s) (IndCtx.store s')

omit [IndCtx σ] in
theorem stateSame_eq {α : Type} (c : AM σ α) : StateSame c ↔ Keeps (fun s s' => s' = s) c := Iff.rfl

theorem declKeep_eq {α : Type} (c : AM σ α) :
    DeclKeep c ↔ Keeps (fun s s' => DeclFlags (IndCtx.store s) (IndCtx.store s')) c := Iff.rfl

theorem declKeep_of_stateSame {α : Type} {c : AM σ α} (h : StateSame c) : DeclKeep c :=
  keeps_mono (fun _ _ he => by rw [he]) h

omit [IndCtx σ] in
theorem stateSame_pure {α : Type} (a : α) : StateSame (pure a : AM σ α) :=
  keeps_pure (fun s s' => s' = s) (fun _ => rfl) a

omit [IndCtx σ] in
theorem stateSame_bind {α β : Type} {c : AM σ α} {f : α → AM σ β} (hc : StateSame c)
    (hf : ∀ a, StateSame (f a)) : StateSame (c >>= f) :=
  keeps_bind (fun _ _ _ h1 h2 => h2.trans h1) hc hf

theorem declKeep_pure {α : Type} (a : α) : DeclKeep (pure a : AM σ α) :=
  keeps_pure (fun s s' => DeclFlags (IndCtx.store s) (IndCtx.store s')) (fun _ => rfl) a

theorem declKeep_bind {α β : Type} {c : AM σ α} {f : α → AM σ β} (hc : DeclKeep c)
    (hf : ∀ a, DeclKeep (f a)) : DeclKeep (c >>= f) :=
  keeps_bind (fun _ _ _ h1 h2 => h2.trans h1) hc hf

/-- A run that cannot end `ok` keeps everything, vacuously. -/
theorem stateSame_fail {α : Type} (e : Ind.CheckError) : StateSame (fail (σ := σ) (α := α) e) :=
  fun _ _ _ h => absurd h (by intro h; exact nomatch fail_ok' h)

theorem declKeep_fail {α : Type} (e : Ind.CheckError) : DeclKeep (fail (σ := σ) (α := α) e) :=
  declKeep_of_stateSame (stateSame_fail e)

/-- The store, read: the state is untouched. -/
theorem stateSame_getStore : StateSame (Ind.getStore (σ := σ)) :=
  fun _ _ _ h => (pure_ok' h).2

/-- What `getStore` answers. -/
theorem getStore_ok {s s' : σ} {st : Store} (h : Ind.getStore s = .ok (st, s')) :
    st = IndCtx.store s ∧ s' = s :=
  ⟨(pure_ok' h).1, (pure_ok' h).2⟩

/-- What `setStore` leaves. -/
theorem setStore_ok {s s' : σ} {st : Store} {u : Unit} (h : Ind.setStore st s = .ok (u, s')) :
    s' = IndCtx.setStore s st := by
  have he : (((), IndCtx.setStore s st) : Unit × σ) = (u, s') := Except.ok.inj h
  exact (congrArg Prod.snd he).symm

/-- **Interning keeps the declaration numbers** — the one primitive of the layer that writes the store.
`StLaws σ` is needed because `IndCtx.setStore` is a field with no law: without `set_get` nothing can be said
about the store after `setStore st'`. -/
theorem declKeep_intern (L : StLaws σ) (v : Node) : DeclKeep (ConLecheX86.Model.Ind.intern (σ := σ) v) := by
  intro s s' a h
  unfold ConLecheX86.Model.Ind.intern at h
  obtain ⟨st, s₁, h1, h2⟩ := bind_ok' h
  obtain ⟨hst, hs1⟩ := getStore_ok h1
  subst hs1
  cases hi : st.intern v with
  | none => simp only [hi] at h2; exact nomatch fail_ok' h2
  | some p =>
    obtain ⟨hh, st'⟩ := p
    simp only [hi] at h2
    obtain ⟨u, s₂, h3, h4⟩ := bind_ok' h2
    rw [(pure_ok' h4).2, setStore_ok h3, L.set_get, ← hst]
    exact intern_flags hi

theorem declKeep_internE (L : StLaws σ) (v : NodeE) : DeclKeep (Ind.internE (σ := σ) v) :=
  declKeep_intern L (Node.e v)

/-- The shape every reader has: `getStore`, then arms that keep the state. A reader is an `@[inline] def`, so
the unification needed to use this on a GOAL does not fire; each reader's lemma below unfolds its own
definition in the HYPOTHESIS and then reads the arm off, which always works. -/
theorem stateSame_getStore_bind {α : Type} {f : Store → AM σ α}
    (hf : ∀ st, StateSame (f st)) : StateSame (Ind.getStore (σ := σ) >>= f) :=
  stateSame_bind stateSame_getStore hf

theorem stateSame_view (h : Handle) : StateSame (Ind.view (σ := σ) h) := by
  intro s s' a hr
  unfold Ind.view at hr
  obtain ⟨st, s₁, h1, h2⟩ := bind_ok' hr
  obtain ⟨hst, hs1⟩ := getStore_ok h1
  subst hs1
  cases hv : st.viewE? h with
  | none => simp only [hv] at h2; exact nomatch fail_ok' h2
  | some v => simp only [hv] at h2; exact (pure_ok' h2).2

theorem stateSame_viewConst (h : Handle) : StateSame (Ind.viewConst (σ := σ) h) := by
  intro s s' a hr
  unfold Ind.viewConst at hr
  obtain ⟨st, s₁, h1, h2⟩ := bind_ok' hr
  obtain ⟨hst, hs1⟩ := getStore_ok h1
  subst hs1
  cases hv : st.viewE? h with
  | none => simp only [hv] at h2; exact (pure_ok' h2).2
  | some v => cases v <;> simp only [hv] at h2 <;> exact (pure_ok' h2).2

theorem stateSame_viewFVarTy (h : Handle) : StateSame (Ind.viewFVarTy (σ := σ) h) := by
  intro s s' a hr
  unfold Ind.viewFVarTy at hr
  obtain ⟨st, s₁, h1, h2⟩ := bind_ok' hr
  obtain ⟨hst, hs1⟩ := getStore_ok h1
  subst hs1
  cases hv : st.viewE? h with
  | none => simp only [hv] at h2; exact (pure_ok' h2).2
  | some v => cases v <;> simp only [hv] at h2 <;> exact (pure_ok' h2).2

theorem stateSame_viewApp (h : Handle) : StateSame (Ind.viewApp (σ := σ) h) := by
  intro s s' a hr
  unfold Ind.viewApp at hr
  obtain ⟨st, s₁, h1, h2⟩ := bind_ok' hr
  obtain ⟨hst, hs1⟩ := getStore_ok h1
  subst hs1
  cases hv : st.viewE? h with
  | none => simp only [hv] at h2; exact (pure_ok' h2).2
  | some v => cases v <;> simp only [hv] at h2 <;> exact (pure_ok' h2).2

theorem stateSame_viewBind (h : Handle) : StateSame (Ind.viewBind (σ := σ) h) := by
  intro s s' a hr
  unfold Ind.viewBind at hr
  obtain ⟨st, s₁, h1, h2⟩ := bind_ok' hr
  obtain ⟨hst, hs1⟩ := getStore_ok h1
  subst hs1
  cases hv : st.viewE? h with
  | none => simp only [hv] at h2; exact (pure_ok' h2).2
  | some v => cases v <;> simp only [hv] at h2 <;> exact (pure_ok' h2).2

theorem stateSame_tagOf (h : Handle) : StateSame (Ind.tagOf (σ := σ) h) := by
  intro s s' a hr
  unfold Ind.tagOf at hr
  obtain ⟨st, s₁, h1, h2⟩ := bind_ok' hr
  obtain ⟨hst, hs1⟩ := getStore_ok h1
  subst hs1
  cases hv : st.viewE? h with
  | none => simp only [hv] at h2; exact nomatch fail_ok' h2
  | some v => cases v <;> simp only [hv] at h2 <;> exact (pure_ok' h2).2

/-! ## The recursive readers -/

theorem stateSame_fvarTypeD (h : Handle) : StateSame (Ind.fvarTypeD (σ := σ) h) := by
  unfold Ind.fvarTypeD
  refine stateSame_bind (stateSame_tagOf h) (fun t => ?_)
  by_cases ht : t == ETag.fvar
  · simp only [ht, ite_true]
    refine stateSame_bind (stateSame_viewFVarTy h) (fun o => ?_)
    cases o with
    | none => exact stateSame_fail _
    | some ty => exact stateSame_pure ty
  · simp only [ht, Bool.false_eq_true, ite_false]
    exact stateSame_pure h

open Lean Elab Tactic Meta in
/-- `fwd [t₁, …]`: for every hypothesis `h` of the goal, add `tᵢ h` for the first `tᵢ` that elaborates. -/
elab "fwd " "[" ts:term,* "]" : tactic => withMainContext do
  let hs ← getLocalHyps
  for h in hs do
    let hstx ← Term.exprToSyntax h
    let mut alts : Array (TSyntax ``Lean.Parser.Tactic.tacticSeq) := #[]
    for t in ts.getElems do
      alts := alts.push (← `(Lean.Parser.Tactic.tacticSeq| have := $t $hstx))
    alts := alts.push (← `(Lean.Parser.Tactic.tacticSeq| skip))
    evalTactic (← `(tactic| first $[| $alts]*))

/-- The closer of a walk case: the forward facts, then the chain of equalities. -/
macro "wclose " hg:ident : tactic => `(tactic| ((try simp only [Option.some.injEq, Prod.mk.injEq,
  reduceCtorEq, WS.record] at $hg:ident) <;> (try obtain ⟨_, _⟩ := $hg:ident) <;> (try subst_vars) <;>
  simp_all))

theorem ws_intern {s : WS} {v : NodeE} {r : Handle} {s' : WS} (h : s.intern v = some (r, s')) :
    DeclFlags s.st s'.st := by
  unfold WS.intern at h
  split at h
  · rename_i h1 st1 hi
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact intern_flags hi
  · cases h

theorem ws_rebuild {s : WS} {h : Handle} {o n : NodeE} {r : Handle} {s' : WS}
    (hr : s.rebuild h o n = some (r, s')) : DeclFlags s.st s'.st := by
  unfold WS.rebuild at hr
  split at hr
  · simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨-, rfl⟩ := hr
    rfl
  · exact ws_intern hr

theorem ws_withMemo {u : MemoPolicy} {h : Handle} {c : Nat} {s : WS} {k : WS → Option (Handle × WS)}
    (hk : ∀ r s', k s = some (r, s') → DeclFlags s.st s'.st) {r : Handle} {s' : WS}
    (hg : withMemo u h c s k = some (r, s')) : DeclFlags s.st s'.st := by
  unfold withMemo at hg
  repeat' split at hg
  all_goals fwd [hk]
  all_goals wclose hg

theorem inst1Go_decl (v : Handle) : ∀ (h d : Nat) (s : WS) (r : Handle) (s' : WS),
    inst1Go v h d s = some (r, s') → DeclFlags s.st s'.st := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
  intro d s r s' hg
  rw [inst1Go] at hg
  repeat' split at hg
  all_goals
    fwd [ih _ (by assumption) _ _ _ _, ws_rebuild, ws_intern]
  all_goals wclose hg

theorem inst1W_decl {st st' : Store} {e v r : Handle} {d : Nat} (hg : inst1W st e v d = some (r, st')) :
    DeclFlags st st' := by
  unfold inst1W at hg
  split at hg
  · rename_i r1 s1 h1
    have := inst1Go_decl v e d { st := st } r1 s1 h1
    simp only [Option.some.injEq, Prod.mk.injEq] at hg
    obtain ⟨-, rfl⟩ := hg
    exact this
  · cases hg

theorem instListEnter_of {u : MemoPolicy} {args : Array Handle} {k c : Nat}
    (hgo : ∀ (d : Nat) (s : WS) (r : Handle) (s' : WS), instListGo u args k c d s = some (r, s') →
      DeclFlags s.st s'.st)
    {d : Nat} {s : WS} {r : Handle} {s' : WS} (he : instListEnter u args k c d s = some (r, s')) :
    DeclFlags s.st s'.st := by
  rw [instListEnter] at he
  split at he
  · wclose he
  · exact hgo _ _ _ _ he

theorem instListGo_decl (u : MemoPolicy) (args : Array Handle) :
    ∀ (k h d : Nat) (s : WS) (r : Handle) (s' : WS),
      instListGo u args k h d s = some (r, s') → DeclFlags s.st s'.st := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihk =>
  intro h
  induction h using Nat.strongRecOn with
  | ind h ihh =>
  intro d s r s' hg
  rw [instListGo] at hg
  simp only [] at hg
  repeat' split at hg
  all_goals
    fwd [ihk _ (by assumption) _ _ _ _ _, ws_intern,
      ws_withMemo (fun _ _ hk => by
        repeat' split at hk
        all_goals fwd [instListEnter_of (ihh _ (by assumption)), ws_intern]
        all_goals wclose hk)]
  all_goals wclose hg

theorem instListW_decl {u : MemoPolicy} {st st' : Store} {e r : Handle} {args : Array Handle}
    {d : Nat} (hg : instListW u st e args d = some (r, st')) : DeclFlags st st' := by
  unfold instListW at hg
  repeat' split at hg
  all_goals fwd [instListGo_decl u args _ _ _ _ _ _]
  all_goals wclose hg

/-- **A store walk run through `runStoreW` keeps `decl` when the walk does.** -/
theorem declKeep_runStoreW (L : StLaws σ) {α : Type} {f : Store → Option (α × Store)}
    (hf : ∀ st a st', f st = some (a, st') → DeclFlags st st') :
    DeclKeep (Ind.runStoreW (σ := σ) f) := by
  intro s s' a h
  unfold Ind.runStoreW at h
  obtain ⟨st, s₁, h1, h2⟩ := bind_ok' h
  obtain ⟨hst, hs1⟩ := getStore_ok h1
  subst hs1
  cases hv : f st with
  | none => simp only [hv] at h2; exact nomatch fail_ok' h2
  | some p =>
    obtain ⟨b, st'⟩ := p
    simp only [hv] at h2
    obtain ⟨u, s₂, h3, h4⟩ := bind_ok' h2
    rw [(pure_ok' h4).2, setStore_ok h3, L.set_get, ← hst]
    exact hf st b st' hv

theorem declKeep_instantiate1Fast (L : StLaws σ) (fuel : Nat) (e v : Handle) (d : Nat) :
    DeclKeep (Ind.instantiate1Fast (σ := σ) fuel e v d) :=
  declKeep_runStoreW L (fun _ _ _ hg => inst1W_decl hg)

theorem declKeep_instantiateListFastSh (L : StLaws σ) (fuel : Nat) (e : Handle) (vs : Array Handle)
    (d : Nat) : DeclKeep (Ind.instantiateListFastSh (σ := σ) fuel e vs d) :=
  declKeep_runStoreW L (fun _ _ _ hg => instListW_decl hg)

/-! ## The readers of `classReadMinor`, by their own recursion -/

theorem stateSame_viewFVarIdx (h : Handle) : StateSame (Ind.viewFVarIdx (σ := σ) h) := by
  intro s s' a hr
  unfold Ind.viewFVarIdx at hr
  obtain ⟨st, s₁, h1, h2⟩ := bind_ok' hr
  obtain ⟨hst, hs1⟩ := getStore_ok h1
  subst hs1
  cases hv : st.viewE? h with
  | none => simp only [hv] at h2; exact (pure_ok' h2).2
  | some v => cases v <;> simp only [hv] at h2 <;> exact (pure_ok' h2).2

theorem stateSame_getAppFn : ∀ (fuel : Nat) (h : Handle), StateSame (Ind.getAppFn (σ := σ) fuel h)
  | 0, _ => by unfold Ind.getAppFn; exact stateSame_fail _
  | fuel + 1, h => by
    unfold Ind.getAppFn
    refine stateSame_bind (stateSame_tagOf h) (fun t => ?_)
    by_cases ht : t == ETag.app
    · simp only [ht, ite_true]
      refine stateSame_bind (stateSame_viewApp h) (fun o => ?_)
      cases o with
      | none => exact stateSame_fail _
      | some p => exact stateSame_getAppFn fuel p.1
    · simp only [ht, Bool.false_eq_true, ite_false]
      exact stateSame_pure h

theorem stateSame_getAppArgs : ∀ (fuel : Nat) (h : Handle), StateSame (Ind.getAppArgs (σ := σ) fuel h)
  | 0, _ => by unfold Ind.getAppArgs; exact stateSame_fail _
  | fuel + 1, h => by
    unfold Ind.getAppArgs
    refine stateSame_bind (stateSame_tagOf h) (fun t => ?_)
    by_cases ht : t == ETag.app
    · simp only [ht, ite_true]
      refine stateSame_bind (stateSame_viewApp h) (fun o => ?_)
      cases o with
      | none => exact stateSame_fail _
      | some p =>
        exact stateSame_bind (stateSame_getAppArgs fuel p.1) (fun as => stateSame_pure _)
    · simp only [ht, Bool.false_eq_true, ite_false]
      exact stateSame_pure _

theorem stateSame_piResult : ∀ (fuel : Nat) (h : Handle), StateSame (Ind.piResult (σ := σ) fuel h)
  | 0, _ => by unfold Ind.piResult; exact stateSame_fail _
  | fuel + 1, h => by
    unfold Ind.piResult
    refine stateSame_bind (stateSame_tagOf h) (fun t => ?_)
    by_cases ht : t == ETag.forallE
    · simp only [ht, ite_true]
      refine stateSame_bind (stateSame_viewBind h) (fun o => ?_)
      cases o with
      | none => exact stateSame_fail _
      | some p => exact stateSame_piResult fuel p.2
    · simp only [ht, Bool.false_eq_true, ite_false]
      exact stateSame_pure h

theorem stateSame_piBinders : ∀ (fuel : Nat) (h : Handle), StateSame (Ind.piBinders (σ := σ) fuel h)
  | 0, _ => by unfold Ind.piBinders; exact stateSame_fail _
  | fuel + 1, h => by
    unfold Ind.piBinders
    refine stateSame_bind (stateSame_tagOf h) (fun t => ?_)
    by_cases ht : t == ETag.forallE
    · simp only [ht, ite_true]
      refine stateSame_bind (stateSame_viewBind h) (fun o => ?_)
      cases o with
      | none => exact stateSame_fail _
      | some p => exact stateSame_bind (stateSame_piBinders fuel p.2) (fun q => stateSame_pure _)
    · simp only [ht, Bool.false_eq_true, ite_false]
      exact stateSame_pure _

theorem stateSame_fvarHead (e : Handle) : StateSame (Ind.fvarHead (σ := σ) e) := by
  unfold Ind.fvarHead
  refine stateSame_bind (stateSame_getAppFn _ e) (fun hd => ?_)
  refine stateSame_bind (stateSame_tagOf hd) (fun t => ?_)
  by_cases ht : t == ETag.fvar
  · simp only [ht, ite_true]
    refine stateSame_bind (stateSame_viewFVarIdx hd) (fun o => ?_)
    cases o with
    | none => exact stateSame_fail _
    | some p => exact stateSame_pure _
  · simp only [ht, Bool.false_eq_true, ite_false]
    exact stateSame_pure _

/-! ## The opener, and `classReadMinor` -/

/-- **The raw opening loop keeps `decl`**: its only store changes are the `fvar` interns and the
instantiation walk. -/
theorem declKeep_openPisRawGoSh (L : StLaws σ) : ∀ (fuel : Nat) (acc : Array Handle) (h i : Nat),
    DeclKeep (Ind.openPisRawGoSh (σ := σ) acc fuel h i)
  | 0, _, _, _ => by unfold Ind.openPisRawGoSh; exact declKeep_pure _
  | fuel + 1, acc, h, i => by
    unfold Ind.openPisRawGoSh
    refine declKeep_bind (declKeep_of_stateSame (stateSame_tagOf h)) (fun t => ?_)
    by_cases ht : t == ETag.forallE
    · simp only [ht, ite_true]
      refine declKeep_bind (declKeep_of_stateSame (stateSame_view h)) (fun w => ?_)
      cases w
      case forallE dom body =>
        refine declKeep_bind (declKeep_instantiateListFastSh L _ dom acc 0) (fun d => ?_)
        refine declKeep_bind (declKeep_internE L _) (fun fv => ?_)
        refine declKeep_bind (declKeep_openPisRawGoSh L fuel (acc.push fv) body (i + 1)) (fun o => ?_)
        cases o <;> exact declKeep_pure _
      all_goals exact declKeep_pure _
    · simp only [ht, Bool.false_eq_true, ite_false]
      exact declKeep_pure _

theorem declKeep_openPisAtFvarsF (L : StLaws σ) (n : Nat) (e : Handle) (i : Nat) :
    DeclKeep (Ind.openPisAtFvarsF (σ := σ) n e i) := by
  unfold Ind.openPisAtFvarsF
  refine declKeep_bind (declKeep_openPisRawGoSh L n #[] e i) (fun o => ?_)
  cases o with
  | none => exact declKeep_pure _
  | some p =>
    exact declKeep_bind (declKeep_instantiateListFastSh L _ _ _ _) (fun _ => declKeep_pure _)

/-- A `filterMapM` whose body keeps `decl` keeps it. -/
theorem declKeep_filterMapM {α β : Type} {f : α → AM σ (Option β)} (hf : ∀ x, DeclKeep (f x)) :
    ∀ l : List α, DeclKeep (l.filterMapM f)
  | [] => by rw [List.filterMapM_nil]; exact declKeep_pure _
  | x :: l => by
    rw [List.filterMapM_cons]
    refine declKeep_bind (hf x) (fun o => ?_)
    cases o with
    | none => exact declKeep_filterMapM hf l
    | some b => exact declKeep_bind (declKeep_filterMapM hf l) (fun _ => declKeep_pure _)

/-- The body of `classReadMinor`'s `filterMapM` (one inductive hypothesis) is all readers. -/
theorem declKeep_ihBody (nP : Nat) (motPos : List Nat) (d : Nat) (x : Handle) :
    DeclKeep (σ := σ) (do
      let ty ← Ind.fvarTypeD x
      let r ← Ind.piResult Ind.coreWalkFuel ty
      match ← Ind.fvarHead r with
      | none => pure none
      | some p2 =>
        match Ind.classOfMotiveVar nP motPos p2 with
        | none => pure none
        | some t => do
          let rargs ← Ind.getAppArgs Ind.coreWalkFuel r
          match rargs.getLast? with
          | none => pure none
          | some a =>
            match ← Ind.fvarHead a with
            | none => pure none
            | some f => pure (if d ≤ f then some (f - d, t) else none)) := by
  refine declKeep_bind (declKeep_of_stateSame (stateSame_fvarTypeD x)) (fun ty => ?_)
  refine declKeep_bind (declKeep_of_stateSame (stateSame_piResult _ ty)) (fun r => ?_)
  refine declKeep_bind (declKeep_of_stateSame (stateSame_fvarHead r)) (fun o3 => ?_)
  split
  · exact declKeep_pure _
  · split
    · exact declKeep_pure _
    · refine declKeep_bind (declKeep_of_stateSame (stateSame_getAppArgs _ r)) (fun rargs => ?_)
      split
      · exact declKeep_pure _
      · refine declKeep_bind (declKeep_of_stateSame (stateSame_fvarHead _)) (fun o4 => ?_)
        split
        · exact declKeep_pure _
        · exact declKeep_pure _

theorem declKeep_classReadMinor (L : StLaws σ) (nP : Nat) (motPos : List Nat) (d : Nat)
    (dom : Handle) : DeclKeep (Ind.classReadMinor (σ := σ) nP motPos d dom) := by
  unfold Ind.classReadMinor
  refine declKeep_bind (declKeep_of_stateSame (stateSame_piBinders _ dom)) (fun bs => ?_)
  refine declKeep_bind (declKeep_openPisAtFvarsF L _ dom d) (fun o => ?_)
  split
  · exact declKeep_pure _
  · refine declKeep_bind (declKeep_of_stateSame (stateSame_fvarHead _)) (fun o2 => ?_)
    split
    · exact declKeep_pure _
    · split
      · exact declKeep_pure _
      · refine declKeep_bind (declKeep_of_stateSame (stateSame_getAppArgs _ _)) (fun args => ?_)
        split
        · exact declKeep_pure _
        · refine declKeep_bind (declKeep_of_stateSame (stateSame_getAppFn _ _)) (fun hd => ?_)
          refine declKeep_bind (declKeep_of_stateSame (stateSame_tagOf hd)) (fun t => ?_)
          split
          · refine declKeep_bind (declKeep_of_stateSame (stateSame_viewConst hd)) (fun oc => ?_)
            split
            · exact declKeep_fail _
            · refine declKeep_bind (declKeep_filterMapM (fun x => declKeep_ihBody nP motPos d x) _)
                (fun ihs => ?_)
              exact declKeep_pure _
          · exact declKeep_pure _

namespace Knot

/-- **A run of a knot slot that answers leaves the declaration numbers as they were.** -/
abbrev KDeclKeep {α : Type} (c : RM α) : Prop :=
  Keeps (fun s s' : RState => DeclFlags s.store s'.store) c

/-- **A run of a knot slot that answers hands the whole state back.** -/
abbrev KStateSame {α : Type} (c : RM α) : Prop := Keeps (fun s s' : RState => s' = s) c

theorem kDeclKeep_of_stateSame {α : Type} {c : RM α} (h : KStateSame c) : KDeclKeep c :=
  keeps_mono (fun _ _ he => by rw [he]) h

theorem kStateSame_pure {α : Type} (a : α) : KStateSame (pure a : RM α) :=
  keeps_pure (fun s s' => s' = s) (fun _ => rfl) a

theorem kStateSame_bind {α β : Type} {c : RM α} {f : α → RM β} (hc : KStateSame c)
    (hf : ∀ a, KStateSame (f a)) : KStateSame (c >>= f) :=
  keeps_bind (fun _ _ _ h1 h2 => h2.trans h1) hc hf

theorem kDeclKeep_pure {α : Type} (a : α) : KDeclKeep (pure a : RM α) :=
  keeps_pure (fun s s' : RState => DeclFlags s.store s'.store) (fun _ => rfl) a

theorem kDeclKeep_bind {α β : Type} {c : RM α} {f : α → RM β} (hc : KDeclKeep c)
    (hf : ∀ a, KDeclKeep (f a)) : KDeclKeep (c >>= f) :=
  keeps_bind (fun _ _ _ h1 h2 => h2.trans h1) hc hf

theorem kStateSame_throw {α : Type} (e : Stop) : KStateSame (throw e : RM α) := keeps_throw e

theorem kDeclKeep_throw {α : Type} (e : Stop) : KDeclKeep (throw e : RM α) := keeps_throw e

/-- Reading the state. -/
theorem kStateSame_get : KStateSame (get : RM RState) := fun _ _ _ h => (gen_pure_ok h).2

/-- What `get` answers. -/
theorem kGet_ok {s s' : RState} {a : RState} (h : (get : RM RState) s = .ok (a, s')) :
    a = s ∧ s' = s := ⟨(gen_pure_ok h).1, (gen_pure_ok h).2⟩

/-- **A cache write**: `modify f` keeps whatever `f` keeps. -/
theorem kDeclKeep_modify {f : RState → RState} (hf : ∀ s, DeclFlags s.store (f s).store) :
    KDeclKeep (modify f : RM Unit) := by
  intro s s' a h
  have he : (((), f s) : Unit × RState) = (a, s') := Except.ok.inj h
  have hs : f s = s' := congrArg Prod.snd he
  rw [← hs]
  exact hf s

/-! ### The state writes of `RState`, field by field -/

theorem store_xPut (s : RState) (k : Handle) (g : XRec → XRec) : (s.xPut k g).store = s.store := by
  unfold RState.xPut
  split
  · rfl
  · split <;> rfl

theorem store_putURaw (s : RState) (e : Bool) (sl : Slot) (k v : Handle) :
    (s.putURaw e sl k v).store = s.store := by
  unfold RState.putURaw
  split <;> first | rfl | exact store_xPut _ _ _

theorem store_putU (s : RState) (fe : EnvV) (e : Bool) (sl : Slot) (k v : Handle) :
    (s.putU fe e sl k v).store = s.store := by
  unfold RState.putU
  split
  · exact store_putURaw _ _ _ _ _
  · split <;> rfl

theorem store_putBRaw (s : RState) (e : Bool) (k : Handle × Handle) (r : Bool) :
    (s.putBRaw e k r).store = s.store := rfl

theorem store_putPRaw (s : RState) (e : Bool) (k : Handle × Handle) (r : Bool) :
    (s.putPRaw e k r).store = s.store := rfl

/-- Both writes of the pair table, the kept entry's and the phase entry's, leave the store. -/
theorem store_putB (s : RState) (fe : EnvV) (e : Bool) (a b : Handle) (r : Bool) :
    (s.putB fe e a b r).store = s.store := by
  unfold RState.putB
  split
  · exact store_putBRaw _ _ _ _
  · split <;> rfl

theorem store_putRule (s : RState) (k : Handle × Handle × Handle) (v : Handle) :
    (s.putRule k v).store = s.store := rfl

theorem store_putEqv (s : RState) (k : Handle × Handle) (b : Bool) :
    (s.putEqv k b).store = s.store := rfl

/-- **The R-bit walk keeps the declaration numbers.** `resMarkH` answers
either the store with a new `res` field and nothing else changed, or the store itself. -/
theorem resMarkH_decl {st : Store} {V : EnvV} {ln : Bool} {ls : Bool × Bool} {k : Handle} {p : Bool × Store}
    (h : resMarkH st V ln ls k = some p) : DeclFlags st p.2 := by
  unfold resMarkH at h
  split at h
  · obtain ⟨q, -, rfl⟩ := Option.map_eq_some_iff.1 h
    rfl
  · obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.1 h
    rfl

/-- **The refresh at a put site keeps them**: the bit already set writes nothing, a boundary view runs the
walk above, an overlay view writes nothing. -/
theorem fresh_decl {fe : EnvV} {s s' : RState} {k : Handle} (h : RState.freshFor fe s k = some s') :
    DeclFlags s.store s'.store := by
  unfold RState.freshFor at h
  split at h
  · obtain rfl := Option.some.inj h
    rfl
  · unfold RState.fresh at h
    split at h
    · obtain ⟨p, hp, hq⟩ := Option.map_eq_some_iff.1 h
      rw [← hq]
      exact resMarkH_decl hp
    · obtain rfl := Option.some.inj h
      rfl

/-! ### The monad's own writes -/

theorem kDeclKeep_freshH (fe : EnvV) (k : Handle) : KDeclKeep (freshH fe k) := by
  intro s s' a h
  unfold freshH at h
  obtain ⟨s₀, s₁, h1, h2⟩ := gen_bind_ok h
  obtain ⟨ha, hs⟩ := kGet_ok h1
  rw [ha, hs] at h2
  cases hf : RState.freshFor fe s k with
  | none => simp only [hf] at h2; exact (gen_throw_ok h2).elim
  | some t =>
    simp only [hf] at h2
    have he : (((), t) : Unit × RState) = (a, s') := Except.ok.inj h2
    have ht : t = s' := congrArg Prod.snd he
    rw [← ht]
    exact fresh_decl hf

theorem kDeclKeep_putUM (fe : EnvV) (e : Bool) (sl : Slot) (k v : Handle) :
    KDeclKeep (putUM fe e sl k v) := by
  unfold putUM
  refine kDeclKeep_bind (kDeclKeep_freshH fe k) (fun _ => ?_)
  exact kDeclKeep_modify (fun s => by rw [store_putU])

theorem kDeclKeep_putConstTy (k v : Handle) : KDeclKeep (putConstTy k v) := by
  unfold putConstTy
  exact kDeclKeep_modify (fun s => by split <;> rfl)

theorem kDeclKeep_putConstVal (k v : Handle) : KDeclKeep (putConstVal k v) := by
  unfold putConstVal
  exact kDeclKeep_modify (fun s => by split <;> rfl)

theorem kDeclKeep_putRuleBody (fe : EnvV) (k : Handle × Handle × Handle) (v : Handle) :
    KDeclKeep (putRuleBody fe k v) := by
  unfold putRuleBody
  exact kDeclKeep_modify (fun s => by split <;> first | exact store_putRule _ _ _ | rfl)

theorem kDeclKeep_putInst (k : Handle × List Handle × Nat) (v : Handle) : KDeclKeep (putInst k v) := by
  unfold putInst
  exact kDeclKeep_modify (fun s => rfl)

/-- **Interning a level node keeps the declaration numbers** — the knot's own store write, by the same
`Store.intern` fact the reader layer uses. -/
theorem kDeclKeep_internLH (v : NodeL) : KDeclKeep (internLH v) := by
  intro s s' a h
  unfold internLH at h
  obtain ⟨s₀, s₁, h1, h2⟩ := gen_bind_ok h
  obtain ⟨ha, hs⟩ := kGet_ok h1
  rw [ha, hs] at h2
  cases hi : s.store.intern (.l v) with
  | none => simp only [hi] at h2; exact (gen_throw_ok h2).elim
  | some p =>
    obtain ⟨hh, st'⟩ := p
    simp only [hi] at h2
    obtain ⟨u, s₂, h3, h4⟩ := gen_bind_ok h2
    have he : (((), { s with store := st' }) : Unit × RState) = (u, s₂) := Except.ok.inj h3
    have h2' : { s with store := st' } = s₂ := congrArg Prod.snd he
    rw [(gen_pure_ok h4).2, ← h2']
    exact intern_flags hi

/-! ### The probes: `get`, then `pure` -/

/-- The shape every probe has. -/
theorem kStateSame_get_pure {α : Type} (g : RState → α) :
    KStateSame (do pure (g (← get)) : RM α) := by
  intro s s' a h
  obtain ⟨s₀, s₁, h1, h2⟩ := gen_bind_ok h
  obtain ⟨-, hs⟩ := kGet_ok h1
  rw [hs] at h2
  exact (gen_pure_ok h2).2

theorem kStateSame_probeU (fe : EnvV) (e : Bool) (sl : Slot) (k : Handle) :
    KStateSame (probeU fe e sl k) := by
  unfold probeU
  intro s s' a h
  obtain ⟨s₀, s₁, h1, h2⟩ := gen_bind_ok h
  obtain ⟨-, hs⟩ := kGet_ok h1
  rw [hs] at h2
  cases hq : ((s₀.memos e).get sl).get? k with
  | some r =>
    simp only [hq] at h2
    exact (gen_pure_ok h2).2
  | none =>
    simp only [hq] at h2
    split at h2 <;> exact (gen_pure_ok h2).2

/-- The pair table's probe reads twice at most (a kept entry, then an entry of the current overlay) and writes nothing. -/
theorem kStateSame_probeB (fe : EnvV) (e : Bool) (a b : Handle) : KStateSame (probeB fe e a b) := by
  unfold probeB
  intro s s' x h
  obtain ⟨s₀, s₁, h1, h2⟩ := gen_bind_ok h
  obtain ⟨-, hs⟩ := kGet_ok h1
  rw [hs] at h2
  cases hq : (s₀.memos e).defeq.get? (a, b) with
  | some r =>
    simp only [hq] at h2
    exact (gen_pure_ok h2).2
  | none =>
    simp only [hq] at h2
    split at h2 <;> exact (gen_pure_ok h2).2

theorem kStateSame_probeConstTy (k : Handle) : KStateSame (probeConstTy k) := by
  unfold probeConstTy; exact kStateSame_get_pure _

theorem kStateSame_probeConstVal (k : Handle) : KStateSame (probeConstVal k) := by
  unfold probeConstVal; exact kStateSame_get_pure _

theorem kStateSame_probeRuleBody (k : Handle × Handle × Handle) : KStateSame (probeRuleBody k) := by
  unfold probeRuleBody; exact kStateSame_get_pure _

theorem kStateSame_probeInst (k : Handle × List Handle × Nat) : KStateSame (probeInst k) := by
  unfold probeInst; exact kStateSame_get_pure _

theorem kStateSame_whnfCoreLookupH (fe : EnvV) (e c : Bool) (h : Handle) :
    KStateSame (whnfCoreLookupH fe e c h) := by
  unfold whnfCoreLookupH
  split
  · exact kStateSame_pure _
  · exact kStateSame_probeU _ _ _ _

theorem kDeclKeep_putBM (fe : EnvV) (e : Bool) (a b : Handle) (r : Bool) :
    KDeclKeep (putBM fe e a b r) := by
  unfold putBM
  refine kDeclKeep_bind (kDeclKeep_freshH fe a) (fun _ => ?_)
  refine kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_get) (fun _ => ?_)
  have hput : KDeclKeep (modify fun s => s.putB fe e a b r) :=
    kDeclKeep_modify (fun s => by rw [store_putB])
  split
  · exact kDeclKeep_bind (kDeclKeep_freshH fe b) (fun _ => hput)
  · exact hput

theorem kDeclKeep_putConstTyF (fe : EnvV) (k v : Handle) : KDeclKeep (putConstTyF fe k v) := by
  unfold putConstTyF
  exact kDeclKeep_bind (kDeclKeep_freshH fe k) (fun _ => kDeclKeep_putConstTy k v)

theorem kDeclKeep_putConstValF (fe : EnvV) (k v : Handle) : KDeclKeep (putConstValF fe k v) := by
  unfold putConstValF
  exact kDeclKeep_bind (kDeclKeep_freshH fe k) (fun _ => kDeclKeep_putConstVal k v)

theorem kDeclKeep_forM {α : Type} {f : α → RM Unit} (hf : ∀ x, KDeclKeep (f x)) :
    ∀ l : List α, KDeclKeep (l.forM f)
  | [] => kDeclKeep_pure _
  | x :: l => kDeclKeep_bind (hf x) (fun _ => kDeclKeep_forM hf l)

theorem kDeclKeep_storeChainFH (fe : EnvV) (e c : Bool) (pend pendC : List Handle) (v : Handle) :
    KDeclKeep (storeChainFH fe e c pend pendC v) := by
  unfold storeChainFH
  split
  · exact kDeclKeep_pure _
  · exact kDeclKeep_forM (fun k => kDeclKeep_putUM fe e .whnfCore k v) pend

theorem kDeclKeep_memoU (fe : EnvV) (e : Bool) (sl : Slot) {body : Nat → Handle → RM Handle}
    (hb : ∀ d i, KDeclKeep (body d i)) (d : Nat) (i : Handle) :
    KDeclKeep (memoU fe e sl body d i) := by
  unfold memoU
  split
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_probeU fe e sl i)) (fun o => ?_)
    split
    · exact kDeclKeep_pure _
    · refine kDeclKeep_bind (hb d i) (fun r => ?_)
      exact kDeclKeep_bind (kDeclKeep_putUM fe e sl i r) (fun _ => kDeclKeep_pure _)
  · exact hb d i

theorem kDeclKeep_memoB (fe : EnvV) (e : Bool) {body : Nat → Handle → Handle → RM Bool}
    (hb : ∀ d a b, KDeclKeep (body d a b)) (d : Nat) (a b : Handle) :
    KDeclKeep (memoB fe e body d a b) := by
  unfold memoB
  split
  · exact kDeclKeep_pure _
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_probeB fe e a b)) (fun o => ?_)
    split
    · exact kDeclKeep_pure _
    · refine kDeclKeep_bind (hb d a b) (fun r => ?_)
      exact kDeclKeep_bind (kDeclKeep_putBM fe e a b r) (fun _ => kDeclKeep_pure _)

theorem kDeclKeep_constTyAtFH (fe : EnvV) {compute : Handle → RM Handle}
    (hc : ∀ k, KDeclKeep (compute k)) (k : Handle) : KDeclKeep (constTyAtFH fe compute k) := by
  unfold constTyAtFH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_probeConstTy k)) (fun o => ?_)
  split
  · exact kDeclKeep_pure _
  · refine kDeclKeep_bind (hc k) (fun i => ?_)
    exact kDeclKeep_bind (kDeclKeep_putConstTyF fe k i) (fun _ => kDeclKeep_pure _)

theorem kDeclKeep_constValAtFH (fe : EnvV) {compute : Handle → RM Handle}
    (hc : ∀ k, KDeclKeep (compute k)) (k : Handle) : KDeclKeep (constValAtFH fe compute k) := by
  unfold constValAtFH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_probeConstVal k)) (fun o => ?_)
  split
  · exact kDeclKeep_pure _
  · refine kDeclKeep_bind (hc k) (fun i => ?_)
    exact kDeclKeep_bind (kDeclKeep_putConstValF fe k i) (fun _ => kDeclKeep_pure _)

theorem kDeclKeep_ruleBodyAtH (fe : EnvV) {compute : Handle × Handle × Handle → RM Handle}
    (hc : ∀ k, KDeclKeep (compute k)) (k : Handle × Handle × Handle) :
    KDeclKeep (ruleBodyAtH fe compute k) := by
  unfold ruleBodyAtH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_probeRuleBody k)) (fun o => ?_)
  split
  · exact kDeclKeep_pure _
  · refine kDeclKeep_bind (hc k) (fun i => ?_)
    exact kDeclKeep_bind (kDeclKeep_putRuleBody fe k i) (fun _ => kDeclKeep_pure _)

/-- **Every slot of a knot record declares nothing.** -/
structure KnotKeeps (K : KnotH) : Prop where
  whnfCore : ∀ c d i, KDeclKeep (K.whnfCore c d i)
  whnf : ∀ d i, KDeclKeep (K.whnf d i)
  infer : ∀ d i, KDeclKeep (K.infer d i)
  inferIO : ∀ d i, KDeclKeep (K.inferIO d i)
  defeq : ∀ d a b, KDeclKeep (K.defeq d a b)
  defeqE : ∀ d a b, KDeclKeep (K.defeqE d a b)

structure BodiesKeep (B : Bodies) : Prop where
  whnfCore : ∀ e K, KnotKeeps K → ∀ c d i, KDeclKeep (B.whnfCore e K c d i)
  whnf : ∀ e K, KnotKeeps K → ∀ d i, KDeclKeep (B.whnf e K d i)
  infer : ∀ e K, KnotKeeps K → ∀ d i, KDeclKeep (B.infer e K d i)
  inferIO : ∀ e K, KnotKeeps K → ∀ d i, KDeclKeep (B.inferIO e K d i)
  defeq : ∀ e K, KnotKeeps K → ∀ d a b, KDeclKeep (B.defeq e K d a b)
  inferW : ∀ e K, KnotKeeps K → ∀ d i p, KDeclKeep (B.inferW e K d i p)

/-- Level `0` stops in every slot. -/
theorem knotKeeps_exhausted : KnotKeeps KnotH.exhausted where
  whnfCore := fun _ _ _ => kDeclKeep_throw _
  whnf := fun _ _ => kDeclKeep_throw _
  infer := fun _ _ => kDeclKeep_throw _
  inferIO := fun _ _ => kDeclKeep_throw _
  defeq := fun _ _ _ => kDeclKeep_throw _
  defeqE := fun _ _ _ => kDeclKeep_throw _

/-- **The knot declares nothing, at every level and in both towers, given its bodies.** -/
theorem knotH_keeps (fe : EnvV) {B : Bodies} (hB : BodiesKeep B) :
    ∀ (f : Nat) (e : Bool), KnotKeeps (knotH fe B f e)
  | 0, _ => knotKeeps_exhausted
  | f + 1, e => by
    refine ⟨fun c d i => hB.whnfCore e _ (knotH_keeps fe hB f e) c d i, fun d i => ?_,
      fun d i => kDeclKeep_memoU fe e .infer
        (fun d i => hB.infer e _ (knotH_keeps fe hB f e) d i) d i,
      fun d i => kDeclKeep_memoU fe e .inferIO
        (fun d i => hB.inferIO e _ (knotH_keeps fe hB f e) d i) d i,
      fun d a b => kDeclKeep_memoB fe e
        (fun d a b => hB.defeq e _ (knotH_keeps fe hB f e) d a b) d a b,
      fun d a b => kDeclKeep_memoB fe true
        (fun d a b => hB.defeq true _ (knotH_keeps fe hB f true) d a b) d a b⟩
    refine kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_get) (fun _ => ?_)
    split
    · exact kDeclKeep_pure _
    · exact kDeclKeep_memoU fe e .whnf (fun d i => hB.whnf e _ (knotH_keeps fe hB f e) d i) d i

end Knot

end ConLecheX86.Prove.F11.EnvKeepRead
