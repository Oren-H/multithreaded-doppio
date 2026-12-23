import ConLecheX86.Prove.F10.HoistPureC16

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F10.HoistC16

/-! ## Helpers: one turn of a `while` loop in `Id`, `for` loops as folds -/

/-- One turn of a `while` loop (`Lean.Loop.forIn`) in `Id`. -/
theorem loop_forIn_id {β : Type} (b : β) (f : Unit → β → Id (ForInStep β)) :
    (forIn Lean.Loop.mk b f : Id β) = (match (f () b).run with
      | .done v => pure v
      | .yield v => forIn Lean.Loop.mk v f) := by
  show Lean.Loop.forIn _ _ _ = _
  rw [Lean.Loop.forIn_eq_of_monadTail]
  simp only [bind, Id.run]
  rfl

/-- A `for` loop over a list in `Id` whose body always yields `g`: the fold of `g`. -/
theorem list_forIn_yield {α β : Type} (l : List α) (init : β) (f : α → β → Id (ForInStep β)) (g : β → α → β)
    (h : ∀ a b, f a b = pure (ForInStep.yield (g b a))) : forIn l init f = pure (l.foldl g init) := by
  have : f = fun a b => pure (ForInStep.yield (g b a)) := funext fun a => funext fun b => h a b
  subst this
  rw [List.forIn_pure_yield_eq_foldl]

/-- The model's `for om in edgeF k` loop is `pushAll`. -/
theorem forIn_pushAll (i k : Nat) (s : Array Nat) (es : Array (Option Nat))
    (f : Option Nat → Array Nat → Id (ForInStep (Array Nat)))
    (hf : ∀ om acc, f om acc = pure (ForInStep.yield (match om with
      | some m => if m > i && m != k then acc.push m else acc
      | none => acc))) :
    forIn es s f = pure (pushAll i k s es) := by
  have : f = fun om acc => pure (ForInStep.yield (match om with
      | some m => if m > i && m != k then acc.push m else acc
      | none => acc)) := funext fun om => funext fun acc => hf om acc
  subst this
  rw [Array.forIn_pure_yield_eq_foldl]
  rfl

/-! ## `dfsW`: its turns -/

/-- `dfsW` on the empty stack. -/
theorem dfsW_nil (i : Nat) (edgeF : Nat → Array (Option Nat)) (t : Std.HashMap Nat Nat) :
    dfsW i edgeF t #[] = t := by
  unfold dfsW
  simp only [Id.run]
  rw [loop_forIn_id]
  rfl

/-- `dfsW` on a nonempty stack: one turn. -/
theorem dfsW_pos (i : Nat) (edgeF : Nat → Array (Option Nat)) (t : Std.HashMap Nat Nat) (s : Array Nat)
    (hs : 0 < s.size) :
    dfsW i edgeF t s = match t[s.back!]? with
      | some tk => if tk ≤ i then dfsW i edgeF t s.pop
          else dfsW i edgeF (t.insert s.back! i) (pushAll i s.back! s.pop (edgeF s.back!))
      | none => dfsW i edgeF (t.insert s.back! i) (pushAll i s.back! s.pop (edgeF s.back!)) := by
  conv =>
    lhs
    unfold dfsW
    simp only [Id.run]
    rw [loop_forIn_id]
  simp only [hs, dite_true]
  have hb : s.back! = s[s.size - 1] := getElem!_pos s (s.size - 1) (by omega)
  rw [hb, forIn_pushAll i (s[s.size - 1])]
  · cases ht : t[s[s.size - 1]]? with
    | none => rfl
    | some tk =>
      by_cases hk : tk ≤ i
      · simp only [hk, ite_true]; rfl
      · simp only [hk, ite_false]; rfl
  · intro om acc
    cases om with
    | none => rfl
    | some m =>
      dsimp only
      split <;> rfl

theorem dfsR_dfsW {i : Nat} {edgeF : Nat → Array (Option Nat)} {t : Std.HashMap Nat Nat} {s : Array Nat}
    {r : Std.HashMap Nat Nat} (h : DfsR i edgeF t s r) : dfsW i edgeF t s = r := by
  induction h with
  | nil t => exact dfsW_nil i edgeF t
  | skip t s r tk hs ht hti _ ih =>
    rw [dfsW_pos i edgeF t s hs, ht]
    simp only [hti, ite_true]
    exact ih
  | step t s r hs ht _ ih =>
    rw [dfsW_pos i edgeF t s hs]
    cases htk : t[s.back!]? with
    | none => exact ih
    | some tk =>
      have : ¬ tk ≤ i := by have := ht tk htk; omega
      simp only [this, ite_false]
      exact ih

/-! ## `targetLoop` as folds -/

/-- con-leche's second loop of `hoistTargets` is the fold of `opStep` over `[0, N)`; its `while` loop is
`dfsW` (definitionally). -/
theorem targetLoop_eq (N : Nat) (opF : Nat → Option Name) (gndF : Name → Option Nat)
    (edgeF : Nat → Array (Option Nat)) :
    targetLoop N opF gndF edgeF = (List.range N).foldl (opStep opF gndF edgeF) ∅ := by
  unfold targetLoop
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  rw [list_forIn_yield _ _ _ (opStep opF gndF edgeF)]
  · simp only [Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, ← List.range_eq_range']
    rfl
  · intro a b
    unfold opStep
    cases hc : opF a with
    | none => rfl
    | some c =>
      dsimp only
      rw [list_forIn_yield _ _ _ (depStep a gndF edgeF)]
      · rfl
      · intro g b'
        unfold depStep
        cases hg : gndF g with
        | none => rfl
        | some j =>
          dsimp only
          split <;> rfl

theorem hoistTargetsH_eq (st : Store) (xs : Array DeclH) : hoistTargetsH st xs = restOps st xs 0 ∅ := by
  show targetLoop xs.size (opFH st xs) (gndFH st xs) (edgeFH st xs) = _
  rw [targetLoop_eq]
  unfold restOps opsF
  rw [List.drop_zero, List.foldl_filter]
  congr 1
  funext x y
  cases hy : isNatOpH st xs[y]! with
  | none => simp [opStep, hy]
  | some c => simp

theorem pushAll_eq (i k : Nat) (s : Array Nat) (es : Array (Option Nat)) :
    pushAll i k s es = s ++ (es.toList.filterMap fun om => om.bind fun m =>
      if m > i && m != k then some m else none).toArray := by
  unfold pushAll
  rw [← Array.foldl_toList]
  generalize es.toList = l
  induction l generalizing s with
  | nil => simp
  | cons om l ih =>
    rw [List.foldl_cons, ih]
    cases om with
    | none => simp
    | some m =>
      by_cases hc : (m > i && m != k) = true
      · simp only [hc, ite_true, List.filterMap_cons, Option.bind_some]
        simp
      · simp only [hc, List.filterMap_cons, Option.bind_some]
        simp

theorem restOps_cons (st : Store) (xs : Array DeclH) (o : Nat) (t : Std.HashMap Nat Nat) {i : Nat} {c : Name}
    (ho : (opsF st xs xs.size)[o]? = some i) (hc : isNatOpH st xs[i]! = some c) :
    restOps st xs o t = restOps st xs (o + 1) (restDeps st xs i c 0 t) := by
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.1 ho
  unfold restOps restDeps
  rw [List.drop_eq_getElem_cons hlt, List.foldl_cons, hget, List.drop_zero]
  simp only [opStep, hc]

theorem restOps_end (st : Store) (xs : Array DeclH) (o : Nat) (t : Std.HashMap Nat Nat)
    (ho : (opsF st xs xs.size).length ≤ o) : restOps st xs o t = t := by
  unfold restOps
  rw [List.drop_eq_nil_of_le ho, List.foldl_nil]

theorem restDeps_cons (st : Store) (xs : Array DeclH) (i : Nat) (c : Name) (gi : Nat) (t : Std.HashMap Nat Nat)
    {g : Name} (hg : (natOpDeps c)[gi]? = some g) :
    restDeps st xs i c gi t = restDeps st xs i c (gi + 1) (depStep i (gndFH st xs) (edgeFH st xs) t g) := by
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.1 hg
  unfold restDeps
  rw [List.drop_eq_getElem_cons hlt, List.foldl_cons, hget]

theorem restDeps_end (st : Store) (xs : Array DeclH) (i : Nat) (c : Name) (gi : Nat) (t : Std.HashMap Nat Nat)
    (hg : (natOpDeps c).length ≤ gi) : restDeps st xs i c gi t = t := by
  unfold restDeps
  rw [List.drop_eq_nil_of_le hg, List.foldl_nil]

theorem depStep_skip (i : Nat) (gndF : Name → Option Nat) (edgeF : Nat → Array (Option Nat))
    (t : Std.HashMap Nat Nat) (g : Name) (h : ∀ j, gndF g = some j → j ≤ i) : depStep i gndF edgeF t g = t := by
  unfold depStep
  cases hg : gndF g with
  | none => rfl
  | some j =>
    have := h j hg
    have : ¬ j > i := by omega
    simp only [this, ite_false]

theorem depStep_dfs (i : Nat) (gndF : Name → Option Nat) (edgeF : Nat → Array (Option Nat))
    (t : Std.HashMap Nat Nat) (g : Name) {j : Nat} (h : gndF g = some j) (hj : i < j) :
    depStep i gndF edgeF t g = dfsW i edgeF t #[j] := by
  unfold depStep
  rw [h]
  simp only [hj, ite_true]

end ConLecheX86.Prove.F10.HoistC16
