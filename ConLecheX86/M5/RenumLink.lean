module

public import ConLecheX86.M5.RenumBuild
public import ConLeche.Verify.Frontend.Lines

@[expose] public section

namespace ConLecheX86.Link.Renum

open ConLeche ConLeche.Frontend ConLecheX86.Model.Renum

/-! ## The relation -/

/-- One kind: the table `t` of the stream is the table `t'` of the renumbered stream read through `m`; `t'` holds
exactly the numbers below `m.next`. -/
structure KindRel {α : Type} (m : IdRen) (t t' : IdTable α) : Prop where
  eq : ∀ i, t.get? i = (m.get i).bind t'.get?
  lt : ∀ i k, m.get i = some k → k < m.next
  full : ∀ k, k < m.next → (t'.get? k).isSome = true
  out : ∀ k, m.next ≤ k → t'.get? k = none
  le : m.next ≤ unbound

/-- The two parse states. -/
structure StRel (m : RenMap) (s s' : StateD) : Prop where
  names : KindRel m.names s.names s'.names
  levels : KindRel m.levels s.levels s'.levels
  exprs : KindRel m.exprs s.exprs s'.exprs
  decls : s.decls = s'.decls

/-- The renumbered table answers at the replaced number what the stream's table answers at the number. -/
theorem KindRel.word {α : Type} {m : IdRen} {t t' : IdTable α} (hr : KindRel m t t') (i : Nat) :
    t'.get? (m.word i) = t.get? i := by
  unfold IdRen.word
  rw [hr.eq i]
  cases m.get i with
  | none => exact hr.out unbound hr.le
  | some k => rfl

/-- A stream number is bound exactly when the renumbering has it. -/
theorem KindRel.isSome {α : Type} {m : IdRen} {t t' : IdTable α} (hr : KindRel m t t') (i : Nat) :
    (t.get? i).isSome = (m.get i).isSome := by
  rw [hr.eq i]
  cases hk : m.get i with
  | none => rfl
  | some k => exact hr.full k (hr.lt i k hk)

theorem free_iff {m : IdRen} {i : Nat} : m.free i = true ↔ m.get i = none ∧ m.next ≠ unbound := by
  unfold IdRen.free
  rw [Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_iff]

theorem KindRel.bind {α : Type} {m : IdRen} {t t' : IdTable α} (hr : KindRel m t t') {i : Nat} (hf : m.free i = true)
    (x : α) : KindRel (m.bind i) (t.insert i x) (t'.insert m.next x) := by
  obtain ⟨hn, hu⟩ := free_iff.mp hf
  constructor
  · intro j
    rw [IdTable.get?_insert]
    unfold IdRen.bind
    dsimp only
    by_cases hj : j = i
    · rw [ite_eq_left hj, ite_eq_left hj, Option.bind_some, IdTable.get?_insert, ite_eq_left rfl]
    · rw [ite_eq_right hj, ite_eq_right hj, hr.eq j]
      cases hk : m.get j with
      | none => rfl
      | some k =>
        rw [Option.bind_some, Option.bind_some, IdTable.get?_insert, ite_eq_right (Nat.ne_of_lt (hr.lt j k hk))]
  · intro j k
    unfold IdRen.bind
    dsimp only
    by_cases hj : j = i
    · rw [ite_eq_left hj]; intro h; cases h; exact Nat.lt_succ_self _
    · rw [ite_eq_right hj]; intro h; exact Nat.lt_succ_of_lt (hr.lt j k h)
  · intro k hk
    rw [IdTable.get?_insert]
    by_cases hj : k = m.next
    · rw [ite_eq_left hj]; rfl
    · rw [ite_eq_right hj]; exact hr.full k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hj)
  · intro k hk
    have hk' : m.next < k := hk
    rw [IdTable.get?_insert, ite_eq_right (Nat.ne_of_gt hk')]
    exact hr.out k (Nat.le_of_lt hk')
  · exact Nat.lt_of_le_of_ne hr.le hu

/-- A table with number 0 bound, before anything else. -/
theorem KindRel.singleton {α : Type} (x : α) : KindRel (.dense 1) (IdTable.singleton x) (IdTable.singleton x) := by
  constructor
  · intro i
    unfold IdRen.dense
    dsimp only
    rw [IdTable.get?_singleton]
    by_cases hi : i = 0
    · subst hi; rfl
    · rw [ite_eq_right hi, ite_eq_right (by omega)]; rfl
  · intro i k
    unfold IdRen.dense
    dsimp only
    by_cases hi : i < 1
    · rw [ite_eq_left hi]; intro h; cases h; exact hi
    · rw [ite_eq_right hi]; intro h; cases h
  · intro k hk
    have : k = 0 := Nat.lt_one_iff.mp hk
    rw [IdTable.get?_singleton, ite_eq_left this]; rfl
  · intro k hk
    have : k ≠ 0 := Nat.ne_of_gt hk
    rw [IdTable.get?_singleton, ite_eq_right this]
  · exact of_decide_eq_true rfl

/-- The empty table. -/
theorem KindRel.empty {α : Type} : KindRel (.dense 0) ({} : IdTable α) {} := by
  have h0 : ∀ i, ({} : IdTable α).get? i = none := fun i => by simp [IdTable.get?]
  constructor
  · intro i
    rw [h0]
    unfold IdRen.dense
    dsimp only
    rw [ite_eq_right (Nat.not_lt_zero i)]; rfl
  · intro i k
    unfold IdRen.dense
    dsimp only
    rw [ite_eq_right (Nat.not_lt_zero i)]; intro h; cases h
  · intro k hk; exact absurd hk (Nat.not_lt_zero k)
  · intro k _; exact h0 k
  · exact Nat.zero_le _

/-- **The relation holds at the start of every stream.** -/
theorem StRel.start : StRel .start StateD.init StateD.init :=
  ⟨.singleton _, .singleton _, .empty, rfl⟩

/-! ## The lookups -/

theorem StRel.name {m : RenMap} {s s' : StateD} (hr : StRel m s s') (i : Nat) :
    Both Eq (s.name i) (s'.name (m.names.word i)) := by
  unfold StateD.name
  rw [hr.names.word i]
  cases s.names.get? i with
  | none => exact Both.error
  | some x => exact Both.ok rfl

theorem StRel.level {m : RenMap} {s s' : StateD} (hr : StRel m s s') (i : Nat) :
    Both Eq (s.level i) (s'.level (m.levels.word i)) := by
  unfold StateD.level
  rw [hr.levels.word i]
  cases s.levels.get? i with
  | none => exact Both.error
  | some x => exact Both.ok rfl

theorem StRel.expr {m : RenMap} {s s' : StateD} (hr : StRel m s s') (i : Nat) :
    Both Eq (s.expr i) (s'.expr (m.exprs.word i)) := by
  unfold StateD.expr
  rw [hr.exprs.word i]
  cases s.exprs.get? i with
  | none => exact Both.error
  | some x => exact Both.ok rfl

/-- A free number is bound in neither table. -/
theorem KindRel.fresh {α : Type} {m : IdRen} {t t' : IdTable α} (hr : KindRel m t t') {i : Nat} (hf : m.free i = true) :
    t.bound i = false ∧ t'.bound m.next = false := by
  obtain ⟨hn, -⟩ := free_iff.mp hf
  constructor
  · rw [IdTable.bound_eq, hr.isSome, hn]; rfl
  · rw [IdTable.bound_eq, hr.out _ (Nat.le_refl _)]; rfl

/-! ## One line -/

/-- The results of a line: related states, or the same verdict. -/
def LineR (m : RenMap) : StateD ⊕ RecordVerdict → StateD ⊕ RecordVerdict → Prop
  | .inl s, .inl s' => StRel m s s'
  | .inr v, .inr v' => v = v'
  | _, _ => False

theorem applyRecord_ren {m m' : RenMap} {s s' : StateD} {r r' : LineRec} (hr : StRel m s s')
    (h : renLine m r = some (r', m')) : Both (LineR m') (applyRecord s r) (applyRecord s' r') := by
  cases r with
  | name i x =>
    unfold renLine at h
    dsimp only at h
    by_cases hf : m.names.free i = true
    · rw [ite_eq_left hf] at h
      cases h
      obtain ⟨h1, h2⟩ := hr.names.fresh hf
      refine Both.bind (Both.bind (nameOfF_same (lv := s.level) (lv' := s'.level) (ex := s.expr) (ex' := s'.expr)
        hr.name x) (S := StRel _) fun v _ e => ?_) fun a b hab => Both.ok hab
      subst e
      unfold StateD.freshName
      rw [h1, h2]
      exact Both.ok ⟨hr.names.bind hf v, hr.levels, hr.exprs, hr.decls⟩
    · rw [ite_eq_right hf] at h; cases h
  | level i x =>
    unfold renLine at h
    dsimp only at h
    by_cases hf : m.levels.free i = true
    · rw [ite_eq_left hf] at h
      cases h
      obtain ⟨h1, h2⟩ := hr.levels.fresh hf
      refine Both.bind (S := LineR _) (R := StRel { m with levels := m.levels.bind i }) ?_ fun a b hab => Both.ok hab
      unfold parseLevelEntryD StateD.freshLevel
      rw [h1, h2]
      refine Both.bind (R := Eq) (Both.ok rfl) fun _ _ _ => ?_
      refine Both.bind (levelOfF_same (ex := s.expr) (ex' := s'.expr) hr.name hr.level x) fun v _ e => ?_
      subst e
      exact Both.ok ⟨hr.names, hr.levels.bind hf v, hr.exprs, hr.decls⟩
    · rw [ite_eq_right hf] at h; cases h
  | expr i x =>
    unfold renLine at h
    dsimp only at h
    by_cases hf : m.exprs.free i = true
    · rw [ite_eq_left hf] at h
      cases h
      obtain ⟨h1, h2⟩ := hr.exprs.fresh hf
      refine Both.bind (S := LineR _) (R := StRel { m with exprs := m.exprs.bind i }) ?_ fun a b hab => Both.ok hab
      unfold parseExprEntryD StateD.freshExpr
      rw [h1, h2]
      refine Both.bind (R := Eq) (Both.ok rfl) fun _ _ _ => ?_
      refine Both.bind (exprOfF_same hr.name hr.level hr.expr x) fun v _ e => ?_
      subst e
      exact Both.ok ⟨hr.names, hr.levels, hr.exprs.bind hf v, hr.decls⟩
    · rw [ite_eq_right hf] at h; cases h
  | decl d =>
    cases h
    refine Both.bind (declOfF_same (lv := s.level) (lv' := s'.level) hr.name hr.expr d) fun v _ e => ?_
    subst e
    cases v with
    | inl x => exact Both.ok ⟨hr.names, hr.levels, hr.exprs, by unfold pushDecl; rw [hr.decls]⟩
    | inr v => exact Both.ok rfl
  | header => cases h; exact Both.ok hr

/-- Both without a value, or both with related values. -/
def OptR {α β : Type} (R : α → β → Prop) : Option α → Option β → Prop
  | none, none => True
  | some a, some b => R a b
  | _, _ => False

/-- A renumbered line stands where the line may stand. -/
theorem placed_ren {m m' : RenMap} {r r' : LineRec} (h : renLine m r = some (r', m')) (first : Bool) :
    r'.placed first = r.placed first := by
  cases r with
  | name i x =>
    unfold renLine at h
    dsimp only at h
    by_cases hf : m.names.free i = true
    · rw [ite_eq_left hf] at h; cases h; rfl
    · rw [ite_eq_right hf] at h; cases h
  | level i x =>
    unfold renLine at h
    dsimp only at h
    by_cases hf : m.levels.free i = true
    · rw [ite_eq_left hf] at h; cases h; rfl
    · rw [ite_eq_right hf] at h; cases h
  | expr i x =>
    unfold renLine at h
    dsimp only at h
    by_cases hf : m.exprs.free i = true
    · rw [ite_eq_left hf] at h; cases h; rfl
    · rw [ite_eq_right hf] at h; cases h
  | decl d => cases h; rfl
  | header => cases h; rfl

/-- **One line**: con-leche reads it as it reads the renumbered line. -/
theorem applyOk_ren {m m' : RenMap} {s s' : StateD} {r r' : LineRec} {n : Nat} (hr : StRel m s s')
    (h : renLine m r = some (r', m')) : OptR (StRel m') (applyOk s r n) (applyOk s' r' n) := by
  have hb := applyRecord_ren hr h
  unfold applyOk applyLine
  rw [placed_ren h]
  by_cases hp : r.placed (n == 0) = true
  · rw [ite_eq_left hp, ite_eq_left hp]
    cases h1 : applyRecord s r with
    | error e =>
      rw [h1] at hb
      cases h2 : applyRecord s' r' with
      | error e' => trivial
      | ok y => rw [h2] at hb; exact False.elim hb
    | ok x =>
      rw [h1] at hb
      cases h2 : applyRecord s' r' with
      | error e' => rw [h2] at hb; exact False.elim hb
      | ok y =>
        rw [h2] at hb
        cases x with
        | inl x => cases y with
          | inl y => exact hb
          | inr y => exact False.elim hb
        | inr x => cases y with
          | inl y => exact False.elim hb
          | inr y => trivial
  · rw [ite_eq_right hp, ite_eq_right hp]; trivial

/-! ## A list of lines -/

/-- con-leche's fold over a list of records, the first one after `n` lines. -/
def applyRecs (s : StateD) : List LineRec → Nat → Option StateD
  | [], _ => some s
  | r :: rs, n => (applyOk s r n).bind fun s' => applyRecs s' rs (n + 1)

/-- **A list of records**: con-leche reads it as it reads the renumbered list. -/
theorem applyRecs_ren : ∀ {rs rs' : List LineRec} {m m' : RenMap} {s s' : StateD} {n : Nat}, StRel m s s' →
    renLines m rs = some (rs', m') → OptR (StRel m') (applyRecs s rs n) (applyRecs s' rs' n)
  | [], rs', m, m', s, s', n, hr, h => by
    unfold renLines at h
    cases h
    exact hr
  | r :: rs, rs', m, m', s, s', n, hr, h => by
    unfold renLines at h
    cases h1 : renLine m r with
    | none => rw [h1] at h; cases h
    | some x =>
      obtain ⟨r1, m1⟩ := x
      rw [h1] at h
      dsimp only at h
      cases h2 : renLines m1 rs with
      | none => rw [h2] at h; cases h
      | some y =>
        obtain ⟨rs1, m2⟩ := y
        rw [h2] at h
        cases h
        have h3 := applyOk_ren (n := n) hr h1
        unfold applyRecs
        cases h4 : applyOk s r n with
        | none =>
          rw [h4] at h3
          cases h5 : applyOk s' r1 n with
          | none => trivial
          | some b => rw [h5] at h3; exact False.elim h3
        | some a =>
          rw [h4] at h3
          cases h5 : applyOk s' r1 n with
          | none => rw [h5] at h3; exact False.elim h3
          | some b => rw [h5] at h3; exact applyRecs_ren h3 h2

/-- **An accept of the renumbered list is an accept of the list**, with the same declarations. -/
theorem applyRecs_of_ren {rs rs' : List LineRec} {m m' : RenMap} {s s' t' : StateD} {n : Nat} (hr : StRel m s s')
    (h : renLines m rs = some (rs', m')) (ht : applyRecs s' rs' n = some t') :
    ∃ t, applyRecs s rs n = some t ∧ StRel m' t t' := by
  have h1 := applyRecs_ren (n := n) hr h
  rw [ht] at h1
  cases h2 : applyRecs s rs n with
  | none => rw [h2] at h1; exact False.elim h1
  | some t => rw [h2] at h1; exact ⟨t, rfl, h1⟩

end ConLecheX86.Link.Renum
