module

public import ConLecheX86.M3k.Memo
public import ConLecheX86.F2.Model2.Memo2

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model

/-- **A unary write of the second form changes only the four tower tables.** -/
theorem RState.putURaw_eqF2 (L : Lim2) (s : RState) (e : Bool) (sl : Slot) (k v : Handle) :
    s.putURaw2 L e sl k v =
      { s with
        t1 := (s.putURaw2 L e sl k v).t1
        t2 := (s.putURaw2 L e sl k v).t2
        xrec := (s.putURaw2 L e sl k v).xrec
        xrec2 := (s.putURaw2 L e sl k v).xrec2
        pair := (s.putURaw2 L e sl k v).pair } := by
  cases e <;> cases sl <;> first | rfl | (simp only [RState.putURaw2]; exact RState.putURaw_eq s _ _ k v)

theorem RState.store_putURawF2 (L : Lim2) (s : RState) (e : Bool) (sl : Slot) (k v : Handle) :
    (s.putURaw2 L e sl k v).store = s.store := by
  rw [RState.putURaw_eqF2]

/-- **The unary view law of the second form**: a read after a unary write is the written entry (same tower, slot
and key) or an old entry. -/
theorem RState.getU_putURawF2 (L : Lim2) {s : RState} {e e' : Bool} {sl sl' : Slot} {k k' v v' : Handle}
    (h : (s.putURaw2 L e sl k v).getU e' sl' k' = some v') :
    (e = e' ∧ sl = sl' ∧ k = k' ∧ v = v') ∨ s.getU e' sl' k' = some v' := by
  have key : ∀ (st : Store) (lim : Nat) (t : Memo Handle Handle), (t.put2 st lim k v).get? k' = some v' →
      (k = k' ∧ v = v') ∨ t.get? k' = some v' := by
    intro st lim t h
    unfold Memo.put2 at h
    split at h
    · exact Or.inr h
    · exact Memo.get?_put h
  cases e <;> cases sl <;> cases e' <;> cases sl' <;>
    simp only [RState.putURaw2, RState.putURaw, RState.getU, RState.xPut_t1, RState.xPut_t2] at h <;>
    first
    | exact absurd h (by simp)
    | exact (key _ _ _ h).imp (fun ⟨h1, h2⟩ => ⟨rfl, rfl, h1, h2⟩) id
    | exact (Memo.get?_put h).imp (fun ⟨h1, h2⟩ => ⟨rfl, rfl, h1, h2⟩) id
    | exact (RState.xPut_bind_same h (fun _ => rfl)).imp (fun ⟨h1, h2⟩ => ⟨rfl, rfl, h1, h2⟩) id
    | exact Or.inr (RState.xPut_bind_other h (fun _ => rfl) rfl)
    | exact (RState.xGet_same h (fun _ => rfl)).imp (fun ⟨h1, h2⟩ => ⟨rfl, rfl, h1, h2⟩) id
    | exact Or.inr (RState.xGet_other h (fun _ => rfl) rfl)
    | exact Or.inr h

/-- A unary write of the second form leaves the defeq view alone. -/
theorem RState.getB_putURawF2 (L : Lim2) (s : RState) (e : Bool) (sl : Slot) (k v : Handle) (e' : Bool)
    (k' : Handle × Handle) : (s.putURaw2 L e sl k v).getB e' k' = s.getB e' k' := by
  cases e <;> cases sl <;> first | rfl | (simp only [RState.putURaw2]; exact RState.getB_putURaw s _ _ k v e' k')

theorem RState.loc_putURawF2 (L : Lim2) (s : RState) (e : Bool) (sl : Slot) (k v : Handle) :
    (s.putURaw2 L e sl k v).loc = s.loc := by
  rw [RState.putURaw_eqF2]

theorem RState.lgen_putURawF2 (L : Lim2) (s : RState) (e : Bool) (sl : Slot) (k v : Handle) :
    (s.putURaw2 L e sl k v).lgen = s.lgen := by
  rw [RState.putURaw_eqF2]

end ConLecheX86.Link
