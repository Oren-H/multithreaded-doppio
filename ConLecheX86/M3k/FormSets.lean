module

public import ConLecheX86.M1.Store
public import Std.Data.HashMap

@[expose] public section

namespace ConLecheX86.Model.FormSets

structure Four where
  a : Option (Handle × Handle) := none
  b : Option (Handle × Handle) := none
  c : Option (Handle × Handle) := none
  d : Option (Handle × Handle) := none
deriving DecidableEq, Repr, Inhabited

abbrev Sets := Std.HashMap Nat Four

def count : Nat := 4194304

@[irreducible] def setOf (k : Handle) : Nat := (k / 8 + 656) % count

theorem setOf_eq (k : Handle) : setOf k = (k / 8 + 656) % count := by unfold setOf; rfl

def one (o : Option (Handle × Handle)) (k : Handle) : Option Handle := o.bind fun q => if q.1 = k then some q.2 else none

def Four.look (w : Four) (k : Handle) : Option Handle := (one w.a k).or ((one w.b k).or ((one w.c k).or (one w.d k)))

def Four.push (w : Four) (k v : Handle) : Four := ⟨some (k, v), w.a, w.b, w.c⟩

def at' (t : Sets) (q : Nat) : Four := (t[q]?).getD {}

def look (t : Sets) (k : Handle) : Option Handle := (at' t (setOf k)).look k

def put (t : Sets) (k v : Handle) : Sets := t.insert (setOf k) ((at' t (setOf k)).push k v)

theorem setOf_lt (k : Handle) : setOf k < count := by rw [setOf_eq]; exact Nat.mod_lt _ (by decide)

theorem at_put (t : Sets) (k v : Handle) (q : Nat) : at' (put t k v) q = if setOf k = q then (at' t (setOf k)).push k v else at' t q := by
  unfold put
  show ((t.insert (setOf k) _)[q]?).getD {} = _
  rw [Std.HashMap.getElem?_insert]
  by_cases h : setOf k = q
  · rw [ite_eq_left h, ite_eq_left (by simpa using h)]; rfl
  · rw [ite_eq_right h, ite_eq_right (by simpa using h)]; rfl

theorem look_empty (k : Handle) : look {} k = none := by
  unfold look at'
  rw [Std.HashMap.getElem?_empty]; rfl

theorem one_self (k v : Handle) : one (some (k, v)) k = some v := by simp [one]

theorem one_other {k k' v : Handle} (h : k ≠ k') : one (some (k, v)) k' = none := by simp [one, h]

theorem push_look {w : Four} {k v k' v' : Handle} (h : (w.push k v).look k' = some v') : (k = k' ∧ v = v') ∨ w.look k' = some v' := by
  by_cases e : k = k'
  · subst e
    refine .inl ⟨rfl, ?_⟩
    unfold Four.look Four.push at h
    rw [one_self, Option.some_or] at h
    exact Option.some.inj h
  · refine .inr ?_
    unfold Four.look Four.push at h
    unfold Four.look
    dsimp only at h
    rw [one_other e, Option.none_or] at h
    cases ha : one w.a k' with
    | some x => simp only [ha, Option.some_or] at h ⊢; exact h
    | none =>
      simp only [ha, Option.none_or] at h ⊢
      cases hb : one w.b k' with
      | some x => simp only [hb, Option.some_or] at h ⊢; exact h
      | none =>
        simp only [hb, Option.none_or] at h ⊢
        rw [h, Option.some_or]

theorem look_put {t : Sets} {k v k' v' : Handle} (h : look (put t k v) k' = some v') : (k = k' ∧ v = v') ∨ look t k' = some v' := by
  unfold look at h ⊢
  rw [at_put] at h
  split at h
  · rename_i e
    rw [e] at h
    exact push_look h
  · exact .inr h

theorem look_put_self (t : Sets) (k v : Handle) : look (put t k v) k = some v := by
  unfold look
  rw [at_put, ite_eq_left rfl]
  unfold Four.look Four.push
  rw [one_self, Option.some_or]

end ConLecheX86.Model.FormSets
