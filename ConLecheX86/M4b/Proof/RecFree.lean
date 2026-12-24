module

public import ConLecheX86.M4a.HeadEnv
public import ConLeche.Kernel.Inductives.BlockInstall

public section

namespace ConLecheX86.Model

open ConLeche

/-- **A constructor that a block is about to store**: its type is as its check left it, no family is stored under its name, and it is no stored constructor's
family. -/
@[expose] def CtorReady (env : Env) (nP : Nat) (T : Name) (c : ConstantVal × Nat) : Prop :=
  CtorTeleAt env c.1 (nP + c.2) T ∧ (∀ cv caps, env.find? c.1.name ≠ some (.indInfo cv caps)) ∧ FamilyFree env c.1.name

/-- A stored family's name is not a ready constructor's. -/
private theorem CtorReady.ne {env : Env} {nP nP' : Nat} {T T' : Name} {c c' : ConstantVal × Nat} (h : CtorReady env nP T c) (h' : CtorReady env nP' T' c') :
    c.1.name ≠ T' := by
  obtain ⟨-, cvT, caps, -, -, -, h1, -⟩ := h'.1
  exact fun he => h.2.1 cvT caps (he ▸ h1)

private theorem CtorReady.keep {env : Env} {nP : Nat} {T T' : Name} {c c' : ConstantVal × Nat} (h : CtorReady env nP T c) (h' : CtorReady env nP T' c') :
    CtorReady ⟨.ctorInfo c'.1 nP c'.2 T' :: env.consts, env.tables⟩ nP T c := by
  refine ⟨h.1.cons (h'.ne h), fun cv caps hf => ?_, h.2.2.cons fun cv nP' nF he => ?_⟩
  · rw [find_cons] at hf
    split at hf
    · exact nomatch hf
    · exact h.2.1 cv caps hf
  · injection he with _ _ _ e
    exact h.ne h' e.symm

private theorem consSumCtors_ready (nP : Nat) (T : Name) : ∀ (cs : List (ConstantVal × Nat)) {env : Env}, PhaseEnv env → (∀ c ∈ cs, CtorReady env nP T c) →
    PhaseEnv (consSumCtors nP T cs env) ∧ ∀ T' c', CtorReady env nP T' c' → CtorReady (consSumCtors nP T cs env) nP T' c'
  | [], _, h, _ => ⟨h, fun _ _ h => h⟩
  | c :: cs, env, h, hc => by
    have h0 := hc c List.mem_cons_self
    obtain ⟨h1, h2⟩ := consSumCtors_ready nP T cs (env := ⟨.ctorInfo c.1 nP c.2 T :: env.consts, env.tables⟩)
      ⟨h.recs.cons (fun _ _ _ _ _ e => nomatch e), h.tele.cons h0.2.2 (fun cv nP' nF T' e => by cases e; exact ⟨h0.ne h0, h0.1⟩)⟩
      (fun x hx => (hc x (List.mem_cons_of_mem _ hx)).keep h0)
    exact ⟨h1, fun T' c' h' => h2 T' c' (h'.keep h0)⟩

/-- **The environment with the block's constructors**: each was ready at the formers'. -/
theorem phaseEnv_consBlockCtors (nP : Nat) : ∀ (gs : List (Name × List (ConstantVal × Nat))) {env : Env}, PhaseEnv env →
    (∀ g ∈ gs, ∀ c ∈ g.2, CtorReady env nP g.1 c) → PhaseEnv (consBlockCtors nP gs env)
  | [], _, h, _ => h
  | (T, cs) :: gs, _, h, hc => by
    obtain ⟨h1, h2⟩ := consSumCtors_ready nP T cs h (hc (T, cs) List.mem_cons_self)
    exact phaseEnv_consBlockCtors nP gs h1 fun g hg c hc' => h2 _ _ (hc g (List.mem_cons_of_mem _ hg) c hc')

/-- **The environment with the block's recursors, without their rules**: no name is reserved, and none is a stored constructor's family. -/
theorem phaseEnv_consBlockRecsBare (p : BlockShape) : ∀ (rs : List (ConstantVal × Nat)) (m : Nat) {env : Env}, PhaseEnv env →
    (∀ t ∈ rs, reservedRecName t.1.name = false) → (∀ t ∈ rs, FamilyFree env t.1.name) → PhaseEnv (consBlockRecsBare p m rs env)
  | [], _, _, h, _, _ => h
  | (cv, _) :: rs, m, _, h, hn, hi =>
    phaseEnv_consBlockRecsBare p rs (m + 1)
      ⟨h.recs.cons (fun _ _ _ _ _ _ => ⟨natOpName_of_reservedRec (hn _ List.mem_cons_self), ne_natSucc_of_reservedRec (hn _ List.mem_cons_self)⟩),
        h.tele.cons (hi _ List.mem_cons_self) (fun _ _ _ _ e => nomatch e)⟩
      (fun t ht => hn t (List.mem_cons_of_mem _ ht)) (fun t ht => (hi t (List.mem_cons_of_mem _ ht)).cons (fun _ _ _ e => nomatch e))

/-- **One more former**: its name is the family of no constructor stored before. -/
theorem PhaseEnv.consInd {env : Env} (h : PhaseEnv env) (cv : ConstantVal) (caps : IndCaps) (ts : List ProjTable) (hn : FamilyFree env cv.name) :
    PhaseEnv ⟨.indInfo cv caps :: env.consts, ts⟩ :=
  ⟨h.recs.cons (fun _ _ _ _ _ e => nomatch e), h.tele.cons hn (fun _ _ _ _ e => nomatch e)⟩

end ConLecheX86.Model
