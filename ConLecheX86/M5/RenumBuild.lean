module

public import ConLecheX86.M5.Renum

@[expose] public section

namespace ConLecheX86.Link.Renum

open ConLeche ConLeche.Frontend ConLecheX86.Model.Renum

/-! ## Two computations with related results -/

/-- Both succeed with related values, or both fail. -/
def Both {ε α β : Type} (R : α → β → Prop) : Except ε α → Except ε β → Prop
  | .ok a, .ok b => R a b
  | .error _, .error _ => True
  | _, _ => False

theorem Both.ok {ε α β : Type} {R : α → β → Prop} {a : α} {b : β} (h : R a b) :
    Both (ε := ε) R (.ok a) (.ok b) := h

theorem Both.error {ε α β : Type} {R : α → β → Prop} {e e' : ε} : Both R (.error e) (.error e') := trivial

theorem Both.bind {ε α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop} {a : Except ε α} {b : Except ε β}
    {f : α → Except ε γ} {g : β → Except ε δ} (h : Both R a b) (k : ∀ x y, R x y → Both S (f x) (g y)) :
    Both S (a >>= f) (b >>= g) := by
  cases a with
  | error e => cases b with
    | error e' => exact Both.error
    | ok y => exact False.elim h
  | ok x => cases b with
    | error e' => exact False.elim h
    | ok y => exact k x y h

theorem Both.of_eq {ε α : Type} {a b : Except ε α} (h : a = b) : Both Eq a b := by
  subst h
  cases a with
  | error e => exact Both.error
  | ok x => exact Both.ok rfl

/-- One test, two pairs of branches. -/
theorem Both.ite {ε α β : Type} {R : α → β → Prop} {c : Prop} [Decidable c] {a a' : Except ε α} {b b' : Except ε β}
    (h : c → Both R a b) (h' : ¬ c → Both R a' b') :
    Both R (if c then a else a') (if c then b else b') := by
  by_cases hc : c
  · rw [ite_eq_left hc, ite_eq_left hc]; exact h hc
  · rw [ite_eq_right hc, ite_eq_right hc]; exact h' hc

/-- A success carries over. -/
theorem Both.ok_left {ε α β : Type} {R : α → β → Prop} {a : Except ε α} {b : Except ε β} {x : α} (h : Both R a b)
    (hx : a = .ok x) : ∃ y, b = .ok y ∧ R x y := by
  subst hx
  cases b with
  | error e => exact False.elim h
  | ok y => exact ⟨y, rfl, h⟩

theorem Both.ok_right {ε α β : Type} {R : α → β → Prop} {a : Except ε α} {b : Except ε β} {y : β} (h : Both R a b)
    (hy : b = .ok y) : ∃ x, a = .ok x ∧ R x y := by
  subst hy
  cases a with
  | error e => exact False.elim h
  | ok x => exact ⟨x, rfl, h⟩

/-- `mapM` over a list and over its image, with equal values. -/
theorem Both.mapM_eq {ε α α' β : Type} {f : α → Except ε β} {g : α' → Except ε β} {F : α → α'} :
    ∀ (xs : List α), (∀ x ∈ xs, Both Eq (f x) (g (F x))) → Both Eq (xs.mapM f) ((xs.map F).mapM g)
  | [], _ => by
    simp only [List.map_nil, List.mapM_nil]
    exact Both.ok rfl
  | x :: xs, h => by
    simp only [List.map_cons, List.mapM_cons]
    exact Both.bind (h x List.mem_cons_self) fun a b hab =>
      Both.bind (Both.mapM_eq xs fun y hy => h y (List.mem_cons_of_mem _ hy)) fun as bs habs =>
        Both.ok (by rw [hab, habs])

/-- Two steps of a loop: both go on, or both stop, with related states. -/
def StepR {σ σ' : Type} (R : σ → σ' → Prop) : ForInStep σ → ForInStep σ' → Prop
  | .yield s, .yield s' => R s s'
  | .done s, .done s' => R s s'
  | _, _ => False

/-- A loop over a list and over its image. -/
theorem Both.forIn_map {ε α α' σ σ' : Type} {R : σ → σ' → Prop} {f : α → σ → Except ε (ForInStep σ)}
    {g : α' → σ' → Except ε (ForInStep σ')} {F : α → α'} :
    ∀ (xs : List α) (s : σ) (s' : σ'), R s s' →
      (∀ x ∈ xs, ∀ s s', R s s' → Both (StepR R) (f x s) (g (F x) s')) →
      Both R (forIn xs s f) (forIn (xs.map F) s' g)
  | [], s, s', h, _ => by
    simp only [List.map_nil, List.forIn_nil]
    exact Both.ok h
  | x :: xs, s, s', h, hf => by
    simp only [List.map_cons, List.forIn_cons]
    refine Both.bind (hf x List.mem_cons_self s s' h) fun a b hab => ?_
    cases a with
    | done t => cases b with
      | done t' => exact Both.ok hab
      | yield t' => exact False.elim hab
    | yield t => cases b with
      | done t' => exact False.elim hab
      | yield t' => exact Both.forIn_map xs t t' hab fun y hy => hf y (List.mem_cons_of_mem _ hy)

/-- A loop over one list with two bodies. -/
theorem Both.forIn_same {ε α σ σ' : Type} {R : σ → σ' → Prop} {f : α → σ → Except ε (ForInStep σ)}
    {g : α → σ' → Except ε (ForInStep σ')} (xs : List α) (s : σ) (s' : σ') (h : R s s')
    (hf : ∀ x ∈ xs, ∀ s s', R s s' → Both (StepR R) (f x s) (g x s')) :
    Both R (forIn xs s f) (forIn xs s' g) := by
  have := Both.forIn_map (F := id) xs s s' h hf
  rwa [List.map_id] at this

/-! ## The builders -/

section
variable {nm nm' : Nat → M Name} {lv lv' : Nat → M Level} {ex ex' : Nat → M Expr} {f g h : Nat → Nat}

theorem nameOfF_same (hn : ∀ i, Both Eq (nm i) (nm' (f i))) (r : NameRec) :
    Both Eq (nameOfF nm lv ex r) (nameOfF nm' lv' ex' (nameIds f r)) := by
  cases r with
  | str p s => exact Both.bind (hn p) fun _ _ e => Both.ok (by rw [e])
  | num p n => exact Both.bind (hn p) fun _ _ e => Both.ok (by rw [e])

theorem levelOfF_same (hn : ∀ i, Both Eq (nm i) (nm' (f i))) (hl : ∀ i, Both Eq (lv i) (lv' (g i))) (r : LevelRec) :
    Both Eq (levelOfF nm lv ex r) (levelOfF nm' lv' ex' (levelIds f g r)) := by
  cases r with
  | succ u => exact Both.bind (hl u) fun _ _ e => Both.ok (by rw [e])
  | max u v => exact Both.bind (hl u) fun _ _ e => Both.bind (hl v) fun _ _ e' => Both.ok (by rw [e, e'])
  | imax u v => exact Both.bind (hl u) fun _ _ e => Both.bind (hl v) fun _ _ e' => Both.ok (by rw [e, e'])
  | param n => exact Both.bind (hn n) fun _ _ e => Both.ok (by rw [e])

theorem exprOfF_same (hn : ∀ i, Both Eq (nm i) (nm' (f i))) (hl : ∀ i, Both Eq (lv i) (lv' (g i)))
    (he : ∀ i, Both Eq (ex i) (ex' (h i))) (r : ExprRec) :
    Both Eq (exprOfF nm lv ex r) (exprOfF nm' lv' ex' (exprIds f g h r)) := by
  cases r with
  | bvar k => exact Both.ok rfl
  | sort u => exact Both.bind (hl u) fun _ _ e => Both.ok (by rw [e])
  | const n us =>
    exact Both.bind (hn n) fun _ _ e => Both.bind (Both.mapM_eq us fun u _ => hl u) fun _ _ e' =>
      Both.ok (by rw [e, e'])
  | app a b => exact Both.bind (he a) fun _ _ e => Both.bind (he b) fun _ _ e' => Both.ok (by rw [e, e'])
  | lam n bi t b => exact Both.bind (he t) fun _ _ e => Both.bind (he b) fun _ _ e' => Both.ok (by rw [e, e'])
  | forallE n bi t b => exact Both.bind (he t) fun _ _ e => Both.bind (he b) fun _ _ e' => Both.ok (by rw [e, e'])
  | letE n t v b nd =>
    exact Both.bind (he t) fun _ _ e => Both.bind (he v) fun _ _ e' => Both.bind (he b) fun _ _ e'' =>
      Both.ok (by rw [e, e', e''])
  | proj n ix s => exact Both.bind (hn n) fun _ _ e => Both.bind (he s) fun _ _ e' => Both.ok (by rw [e, e'])
  | natVal n => exact Both.ok rfl
  | strVal s => exact Both.ok rfl
  | byteArrayVal b => exact Both.ok rfl

theorem cvOfF_same (hn : ∀ i, Both Eq (nm i) (nm' (f i))) (he : ∀ i, Both Eq (ex i) (ex' (h i))) (c : CVRec) :
    Both Eq (cvOfF nm lv ex c) (cvOfF nm' lv' ex' (cvIds f h c)) :=
  Both.bind (hn c.name) fun _ _ e => Both.bind (he c.type) fun _ _ e' =>
    Both.bind (Both.mapM_eq c.levelParams fun u _ => hn u) fun _ _ e'' => Both.ok (by rw [e, e', e''])

theorem ruleOfF_same (hn : ∀ i, Both Eq (nm i) (nm' (f i))) (he : ∀ i, Both Eq (ex i) (ex' (h i))) (r : RuleRec) :
    Both Eq (ruleOfF nm lv ex r) (ruleOfF nm' lv' ex' (ruleIds f h r)) :=
  Both.bind (hn r.ctor) fun _ _ e => Both.bind (he r.rhs) fun _ _ e' => Both.ok (by rw [e, e']; rfl)

/-! ## The inductive block -/

theorem allMismatchF_same (hn : ∀ i, Both Eq (nm i) (nm' (f i))) (tyNames : List Name) (tys : List IndTypeRec)
    (rcs : List IndRecRec) :
    Both Eq (allMismatchF nm tyNames tys rcs)
      (allMismatchF nm' tyNames (tys.map (typeIds f h)) (rcs.map (recIds f h))) := by
  unfold allMismatchF
  refine Both.bind (Both.forIn_map (R := Eq) tys _ _ rfl fun t _ s s' hs => ?_) fun s s' hs => ?_
  · refine Both.bind (Both.mapM_eq t.all fun i _ => hn i) fun an an' e => ?_
    subst e
    split
    · exact Both.ok rfl
    · exact Both.bind (hn _) fun _ _ e => by subst e; exact Both.ok rfl
  · subst hs
    obtain ⟨_ | v, u⟩ := s
    rotate_left
    · exact Both.ok rfl
    · refine Both.bind (Both.forIn_map (R := Eq) rcs _ _ rfl fun t _ s s' hs => ?_) fun s s' hs => ?_
      · refine Both.bind (Both.mapM_eq t.all fun i _ => hn i) fun an an' e => ?_
        subst e
        split
        · exact Both.ok rfl
        · exact Both.bind (hn _) fun _ _ e => by subst e; exact Both.ok rfl
      · subst hs
        obtain ⟨_ | v, u⟩ := s
        · exact Both.ok rfl
        · exact Both.ok rfl

theorem blockFlagsErr_ids (tys : List IndTypeRec) : blockFlagsErr (tys.map (typeIds f h)) = blockFlagsErr tys := by
  unfold blockFlagsErr
  rw [List.any_map, List.all_map, List.all_map]
  rfl

/-- The results of the validation: the same verdict, or the same count and the renumbered constructor records. -/
def ValR (f h : Nat → Nat) : RecordVerdict ⊕ List (IndCtorRec × Name) × Nat →
    RecordVerdict ⊕ List (IndCtorRec × Name) × Nat → Prop
  | .inl v, .inl v' => v = v'
  | .inr (cs, n), .inr (cs', n') => cs' = cs.map (fun c => (ctorIds f h c.1, c.2)) ∧ n = n'
  | _, _ => False

/-- The states of the validation's loops: stopped on both sides with related results, or going on on both sides, with
related data. -/
def LoopR (f h : Nat → Nat) {τ τ' : Type} (A : τ → τ' → Prop) :
    Option (RecordVerdict ⊕ List (IndCtorRec × Name) × Nat) × τ →
      Option (RecordVerdict ⊕ List (IndCtorRec × Name) × Nat) × τ' → Prop
  | (none, t), (none, t') => A t t'
  | (some x, t), (some y, t') => ValR f h x y ∧ A t t'
  | _, _ => False

theorem LoopR.data {τ τ' : Type} {A : τ → τ' → Prop} {a : Option (RecordVerdict ⊕ List (IndCtorRec × Name) × Nat) × τ}
    {b : Option (RecordVerdict ⊕ List (IndCtorRec × Name) × Nat) × τ'} (hab : LoopR f h A a b) : A a.2 b.2 := by
  obtain ⟨_ | x, t⟩ := a <;> obtain ⟨_ | y, t'⟩ := b
  · exact hab
  · exact False.elim hab
  · exact False.elim hab
  · exact hab.2

theorem LoopR.go {τ τ' : Type} {A : τ → τ' → Prop} {t : τ} {t' : τ'} (ht : A t t') :
    LoopR f h A (none, t) (none, t') := ht

/-- One step of both loops that goes on. -/
theorem step_go {τ τ' : Type} {A : τ → τ' → Prop} {t : τ} {t' : τ'} (ht : A t t') :
    Both (ε := String) (StepR (LoopR f h A)) (pure (.yield (none, t))) (pure (.yield (none, t'))) := ht

/-- One step of both loops that stops with the same verdict. -/
theorem step_stop {τ τ' : Type} {A : τ → τ' → Prop} {t : τ} {t' : τ'} (v : RecordVerdict) (ht : A t t') :
    Both (ε := String) (StepR (LoopR f h A)) (pure (.done (some (.inl v), t))) (pure (.done (some (.inl v), t'))) :=
  ⟨rfl, ht⟩

/-- The renumbered constructor records, each with its type's name. -/
def OrdR (f h : Nat → Nat) (a b : Array (IndCtorRec × Name)) : Prop := b = a.map fun c => (ctorIds f h c.1, c.2)

/-- The same with the constructor's position in its type. -/
def CtR (f h : Nat → Nat) (a b : Array (IndCtorRec × Name) × Nat) : Prop := OrdR f h a.1 b.1 ∧ a.2 = b.2

theorem OrdR.push {a b : Array (IndCtorRec × Name)} (hab : OrdR f h a b) (c : IndCtorRec) (T : Name) :
    OrdR f h (a.push (c, T)) (b.push (ctorIds f h c, T)) := by
  unfold OrdR at *
  rw [hab, Array.map_push]

theorem validateIndF_same (hn : ∀ i, Both Eq (nm i) (nm' (f i))) (he : ∀ i, Both Eq (ex i) (ex' (h i)))
    (tys : List IndTypeRec) (cts : List IndCtorRec) (rcs : List IndRecRec) :
    Both (ValR f h) (validateIndF nm lv ex tys cts rcs)
      (validateIndF nm' lv' ex' (tys.map (typeIds f h)) (cts.map (ctorIds f h)) (rcs.map (recIds f h))) := by
  unfold validateIndF
  have e1 : (tys.map (typeIds f h)).any (·.isUnsafe) = tys.any (·.isUnsafe) := by rw [List.any_map]; rfl
  have e2 : (tys.map (typeIds f h)).map (·.numParams) = tys.map (·.numParams) := by rw [List.map_map]; rfl
  have e3 : (tys.map (typeIds f h)).any (fun x => x.numNested != 0) = tys.any (fun x => x.numNested != 0) := by
    rw [List.any_map]; rfl
  rw [e1, e2, e3, blockFlagsErr_ids, List.length_map, List.length_map]
  refine Both.ite (fun _ => Both.ok rfl) fun _ => ?_
  cases blockFlagsErr tys with
  | some msg => exact Both.ok rfl
  | none =>
  refine Both.ite (fun _ => ?_) fun _ => Both.ok rfl
  refine Both.bind (Both.mapM_eq tys fun t _ => hn _) fun tyNames _ e => ?_
  subst e
  refine Both.bind (allMismatchF_same hn tyNames tys rcs) fun bad _ e => ?_
  subst e
  cases bad with
  | some e => exact Both.ok rfl
  | none =>
  refine Both.bind (Both.mapM_eq tys fun t _ => he _) fun tyTypes _ e => ?_
  subst e
  refine Both.bind (Both.mapM_eq tys fun t _ => Both.mapM_eq t.ctors fun i _ => hn i) fun listed _ e => ?_
  subst e
  refine Both.bind (Both.mapM_eq cts fun t _ => hn _) fun ctorNames _ e => ?_
  subst e
  refine Both.ite (fun _ => ?_) fun _ => Both.ok rfl
  refine Both.ite (fun _ => ?_) fun _ => Both.ok rfl
  refine Both.bind (R := LoopR f h (OrdR f h)) (Both.forIn_same (tyNames.zip listed) _ _ (LoopR.go ?_) ?_) ?_
  · exact Array.map_empty.symm
  · rintro ⟨T, ns⟩ - ⟨o, ord⟩ ⟨o', ord'⟩ hs
    refine Both.bind (R := LoopR f h (CtR f h))
      (Both.forIn_same ns _ _ (LoopR.go ⟨hs.data, rfl⟩) ?_) ?_
    · rintro n - ⟨o1, a, j⟩ ⟨o2, a', j'⟩ hs1
      obtain ⟨ha, hj⟩ := hs1.data
      dsimp only at ha hj
      subst hj
      dsimp only
      cases (List.foldl (fun (mi : Std.HashMap Name Nat × Nat) n => (mi.1.insert n mi.2, mi.2 + 1)) (∅, 0)
        ctorNames).1[n]? with
      | none => exact step_stop (A := CtR f h) _ ⟨ha, rfl⟩
      | some k =>
      have hg : (cts.map (ctorIds f h)).toArray[k]? = (cts.toArray[k]?).map (ctorIds f h) := by
        rw [List.getElem?_toArray, List.getElem?_toArray, List.getElem?_map]
      dsimp only
      rw [hg]
      cases cts.toArray[k]? with
      | none => exact step_stop (A := CtR f h) _ ⟨ha, rfl⟩
      | some c =>
      obtain ⟨cv, us, nf, np, ci, iw⟩ := c
      dsimp only [Option.map_some, ctorIds]
      cases ci <;> cases iw
      · dsimp only [Option.map_none]
        refine Both.bind (he _) fun cty _ e => ?_
        subst e
        exact Both.ite (fun _ => step_go (A := CtR f h) (⟨ha.push ⟨cv, us, nf, np, _, _⟩ T, rfl⟩)) fun _ => step_stop (A := CtR f h) _ ⟨ha, rfl⟩
      · dsimp only [Option.map_some]
        refine Both.bind (hn _) fun iwn _ e => ?_
        subst e
        refine Both.ite (fun _ => ?_) fun _ => step_stop (A := CtR f h) _ ⟨ha, rfl⟩
        refine Both.bind (he _) fun cty _ e => ?_
        subst e
        exact Both.ite (fun _ => step_go (A := CtR f h) (⟨ha.push ⟨cv, us, nf, np, _, _⟩ T, rfl⟩)) fun _ => step_stop (A := CtR f h) _ ⟨ha, rfl⟩
      · dsimp only [Option.map_none]
        refine Both.ite (fun _ => ?_) fun _ => step_stop (A := CtR f h) _ ⟨ha, rfl⟩
        refine Both.bind (he _) fun cty _ e => ?_
        subst e
        exact Both.ite (fun _ => step_go (A := CtR f h) (⟨ha.push ⟨cv, us, nf, np, _, _⟩ T, rfl⟩)) fun _ => step_stop (A := CtR f h) _ ⟨ha, rfl⟩
      · dsimp only [Option.map_some]
        refine Both.ite (fun _ => ?_) fun _ => step_stop (A := CtR f h) _ ⟨ha, rfl⟩
        refine Both.bind (hn _) fun iwn _ e => ?_
        subst e
        refine Both.ite (fun _ => ?_) fun _ => step_stop (A := CtR f h) _ ⟨ha, rfl⟩
        refine Both.bind (he _) fun cty _ e => ?_
        subst e
        exact Both.ite (fun _ => step_go (A := CtR f h) (⟨ha.push ⟨cv, us, nf, np, _, _⟩ T, rfl⟩)) fun _ => step_stop (A := CtR f h) _ ⟨ha, rfl⟩
    · rintro ⟨_ | x, a, j⟩ ⟨_ | y, a', j'⟩ hs1
      · exact step_go hs1.data.1
      · exact False.elim hs1
      · exact False.elim hs1
      · exact Both.ok ⟨hs1.1, hs1.2.1⟩
  · rintro ⟨_ | x, ord⟩ ⟨_ | y, ord'⟩ hs
    rotate_left
    · exact False.elim hs
    · exact False.elim hs
    · exact Both.ok hs.1
    have hord : ord' = ord.map fun c => (ctorIds f h c.1, c.2) := hs
    subst hord
    dsimp only
    have hr : (if (tys.any fun x => x.numNested != 0) = true then [] else rcs.map (recIds f h)) =
        (if (tys.any fun x => x.numNested != 0) = true then [] else rcs).map (recIds f h) := by
      split <;> rfl
    rw [hr, Array.toList_map, List.length_map]
    refine Both.bind (R := LoopR f h Eq) (Both.forIn_map _ _ _ (LoopR.go rfl) ?_) ?_
    · rintro r - ⟨o, u⟩ ⟨o', u'⟩ -
      refine Both.bind (hn _) fun rn _ e => ?_
      subst e
      refine Both.ite (fun _ => ?_) fun _ => step_stop _ rfl
      refine Both.ite (fun _ => ?_) fun _ => step_stop _ rfl
      refine Both.ite (fun _ => ?_) fun _ => step_stop _ rfl
      split
      · refine Both.bind (R := LoopR f h Eq) (Both.forIn_same _ _ _ (LoopR.go rfl) ?_) ?_
        · rintro tt - ⟨o, u⟩ ⟨o', u'⟩ -
          refine Both.ite (fun _ => ?_) fun _ => step_go rfl
          cases tt.2.piSortTeleLen? with
          | none => exact step_go rfl
          | some n => exact Both.ite (fun _ => step_go rfl) fun _ => step_stop _ rfl
        · rintro ⟨_ | x, u⟩ ⟨_ | y, u'⟩ hs1
          · exact step_go rfl
          · exact False.elim hs1
          · exact False.elim hs1
          · exact Both.ok ⟨hs1.1, rfl⟩
      · exact step_go rfl
    · rintro ⟨_ | x, u⟩ ⟨_ | y, u'⟩ hs1
      · exact Both.ok ⟨rfl, rfl⟩
      · exact False.elim hs1
      · exact False.elim hs1
      · exact Both.ok hs1.1

theorem indBlockOfF_same (hn : ∀ i, Both Eq (nm i) (nm' (f i))) (he : ∀ i, Both Eq (ex i) (ex' (h i)))
    (tys : List IndTypeRec) (cts : List (IndCtorRec × Name)) (rcs : List IndRecRec) (nPd : Nat) :
    Both Eq (indBlockOfF nm lv ex tys cts rcs nPd)
      (indBlockOfF nm' lv' ex' (tys.map (typeIds f h)) (cts.map fun c => (ctorIds f h c.1, c.2))
        (rcs.map (recIds f h)) nPd) := by
  unfold indBlockOfF
  refine Both.bind (Both.mapM_eq tys fun t _ => ?_) fun types _ e => ?_
  · exact Both.bind (cvOfF_same hn he t.cv) fun _ _ e => Both.ok (by rw [e]; rfl)
  subst e
  refine Both.bind (Both.mapM_eq cts fun c _ => ?_) fun ctors _ e => ?_
  · obtain ⟨c, T⟩ := c
    exact Both.bind (cvOfF_same hn he c.cv) fun _ _ e => Both.ok (by rw [e]; rfl)
  subst e
  refine Both.bind (Both.mapM_eq rcs fun r _ => ?_) fun recs _ e => ?_
  · refine Both.bind (Both.mapM_eq r.rules fun ru _ => ruleOfF_same (lv := lv) (lv' := lv') hn he ru) fun rules _ e => ?_
    subst e
    exact Both.bind (cvOfF_same hn he r.cv) fun _ _ e => Both.ok (by rw [e]; rfl)
  subst e
  exact Both.ok rfl

/-- **A declaration record and its renumbered form build the same record**, or neither builds one. -/
theorem declOfF_same (hn : ∀ i, Both Eq (nm i) (nm' (f i))) (he : ∀ i, Both Eq (ex i) (ex' (h i))) (d : DeclRec) :
    Both Eq (declOfF nm lv ex d) (declOfF nm' lv' ex' (declIds f h d)) := by
  cases d with
  | ax cv u =>
    refine Both.bind (cvOfF_same hn he cv) fun c _ e => ?_
    subst e
    exact Both.ite (fun _ => Both.ok rfl) fun _ => Both.ok rfl
  | defn cv v hi s =>
    refine Both.bind (cvOfF_same hn he cv) fun c _ e => ?_
    subst e
    dsimp only
    split
    · refine Both.bind (he v) fun vl _ e => ?_
      subst e
      exact Both.ok rfl
    · exact Both.ok rfl
  | thm cv v =>
    refine Both.bind (cvOfF_same hn he cv) fun c _ e => ?_
    subst e
    refine Both.bind (he v) fun vl _ e => ?_
    subst e
    exact Both.ok rfl
  | opaq cv v u =>
    refine Both.bind (cvOfF_same hn he cv) fun c _ e => ?_
    subst e
    refine Both.ite (fun _ => Both.ok rfl) fun _ => ?_
    refine Both.bind (he v) fun vl _ e => ?_
    subst e
    exact Both.ok rfl
  | quot cv k =>
    refine Both.bind (cvOfF_same hn he cv) fun c _ e => ?_
    subst e
    exact Both.of_eq rfl
  | ind ts cs rs =>
    refine Both.bind (validateIndF_same hn he ts cs rs) fun v v' hv => ?_
    cases v with
    | inl v => cases v' with
      | inl v' => exact Both.ok (by rw [show v = v' from hv])
      | inr x => exact False.elim hv
    | inr x => cases v' with
      | inl v' => exact False.elim hv
      | inr x' =>
        obtain ⟨cs1, n⟩ := x
        obtain ⟨cs2, n'⟩ := x'
        obtain ⟨e1, e2⟩ : cs2 = cs1.map (fun c => (ctorIds f h c.1, c.2)) ∧ n = n' := hv
        subst e1 e2
        refine Both.bind (indBlockOfF_same hn he ts cs1 rs n) fun b _ e => ?_
        subst e
        exact Both.ok rfl

end

end ConLecheX86.Link.Renum
