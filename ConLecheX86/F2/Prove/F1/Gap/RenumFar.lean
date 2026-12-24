module

public import ConLecheX86.M5.Renum

@[expose] public section

namespace ConLecheX86.Model.Renum

/-- The place of the number `i`. -/
def place (F : Nat) (fs : List Nat) (i : Nat) : Nat := if i < F then i else F + fs.idxOf i

/-- The number has a place of its own. -/
def Seen (F : Nat) (fs : List Nat) (i : Nat) : Prop := i < F ∨ i ∈ fs

variable {F : Nat} {fs : List Nat} {i j : Nat} {r q : IdRen}

theorem place_near (h : i < F) : place F fs i = i := by unfold place; rw [ite_eq_left h]

theorem place_far (h : F ≤ i) : place F fs i = F + fs.idxOf i := by unfold place; rw [ite_eq_right (Nat.not_lt.mpr h)]

/-- A far number that was not seen has the first free place. -/
theorem place_new (h : F ≤ i) (hn : i ∉ fs) : place F fs i = F + fs.length := by rw [place_far h, List.idxOf_eq_length hn]

/-- A later sight does not move a number's place. -/
theorem place_seen (x : Nat) (h : Seen F fs i) : place F (fs ++ [x]) i = place F fs i := by
  unfold place
  split
  · rfl
  · rename_i hF
    rw [List.idxOf_append, ite_eq_left (h.resolve_left hF)]

/-- The number just seen stands at the first place that was free. -/
theorem place_last (h : F ≤ i) (hn : i ∉ fs) : place F (fs ++ [i]) i = F + fs.length := by
  rw [place_far h, List.idxOf_append, ite_eq_right hn, List.idxOf_cons_self, Nat.zero_add]

theorem Seen.last : Seen F (fs ++ [i]) i := .inr (by simp)

/-- The places in use end at `F + fs.length`. -/
theorem place_lt (h : Seen F fs i) : place F fs i < F + fs.length := by
  rcases Nat.lt_or_ge i F with hi | hi
  · rw [place_near hi]; omega
  · rw [place_far hi]; have := List.idxOf_lt_length_of_mem (h.resolve_left (Nat.not_lt.mpr hi)); omega

/-- **SAME PLACE, SAME NUMBER**, for a number that has a place of its own. -/
theorem place_inj (h : Seen F fs i) (he : place F fs j = place F fs i) : j = i := by
  rcases Nat.lt_or_ge i F with hi | hi
  · rw [place_near hi] at he
    rcases Nat.lt_or_ge j F with hj | hj
    · rwa [place_near hj] at he
    · rw [place_far hj] at he; omega
  · have hm := h.resolve_left (Nat.not_lt.mpr hi)
    have hl := List.idxOf_lt_length_of_mem hm
    rw [place_far hi] at he
    rcases Nat.lt_or_ge j F with hj | hj
    · rw [place_near hj] at he; omega
    · rw [place_far hj] at he
      have e : fs.idxOf j = fs.idxOf i := by omega
      have hjl : fs.idxOf j < fs.length := by rw [e]; exact hl
      have h1 := List.getElem_idxOf hjl
      have h2 := List.getElem_idxOf hl
      rw [← h1, ← h2]
      simp only [e]

/-- **`q` is the renumbering `r`, asked by places.** -/
structure Placed (F : Nat) (fs : List Nat) (r q : IdRen) : Prop where
  next : q.next = r.next
  far : ∀ x ∈ fs, F ≤ x
  nodup : fs.Nodup
  /-- One answer for every number. -/
  get : ∀ i, q.get (place F fs i) = r.get i
  /-- Nothing is bound behind the places in use. -/
  free : ∀ p, F + fs.length ≤ p → q.get p = none

/-- The renumbering before any far number: the numbers below `F` alone are bound. -/
theorem Placed.start (h : ∀ i, F ≤ i → r.get i = none) : Placed F [] r r where
  next := rfl
  far := fun _ h => absurd h List.not_mem_nil
  nodup := .nil
  get := fun i => by
    rcases Nat.lt_or_ge i F with hi | hi
    · rw [place_near hi]
    · rw [place_new hi List.not_mem_nil, h i hi]; exact h _ (Nat.le_add_right _ _)
  free := fun p hp => h p hp

/-- A number that was never seen is not bound. -/
theorem Placed.unseen (h : Placed F fs r q) (hF : F ≤ i) (hn : i ∉ fs) : r.get i = none := by
  rw [← h.get i, place_new hF hn]; exact h.free _ (Nat.le_refl _)

/-- **A far number seen for the first time.** -/
theorem Placed.see (h : Placed F fs r q) (hF : F ≤ i) (hn : i ∉ fs) : Placed F (fs ++ [i]) r q where
  next := h.next
  far := fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact h.far x hx
    · rw [List.mem_singleton.mp hx]; exact hF
  nodup := by
    rw [List.nodup_append]
    exact ⟨h.nodup, List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩, fun a ha b hb e => hn (by rw [← List.mem_singleton.mp hb, ← e]; exact ha)⟩
  get := fun j => by
    by_cases hj : Seen F fs j
    · rw [place_seen i hj]; exact h.get j
    · have hjF : F ≤ j := Nat.not_lt.mp fun e => hj (.inl e)
      have hjn : j ∉ fs := fun e => hj (.inr e)
      rw [h.unseen hjF hjn]
      by_cases e : j = i
      · subst e; rw [place_last hF hn]; exact h.free _ (Nat.le_refl _)
      · rw [place_new hjF (by simp [hjn, e])]; exact h.free _ (by rw [List.length_append]; omega)
  free := fun p hp => h.free p (by rw [List.length_append] at hp; omega)

/-- **A number bound**, by its place. -/
theorem Placed.bind (h : Placed F fs r q) (hs : Seen F fs i) : Placed F fs (r.bind i) (q.bind (place F fs i)) where
  next := congrArg (· + 1) h.next
  far := h.far
  nodup := h.nodup
  get := fun j => by
    show (if place F fs j = place F fs i then some q.next else q.get (place F fs j)) = if j = i then some r.next else r.get j
    by_cases e : j = i
    · subst e; rw [ite_eq_left rfl, ite_eq_left rfl, h.next]
    · rw [ite_eq_right e, ite_eq_right fun he => e (place_inj hs he)]; exact h.get j
  free := fun p hp => by
    show (if p = place F fs i then some q.next else q.get p) = none
    rw [ite_eq_right (by have := place_lt hs; omega)]; exact h.free p hp

theorem Placed.free_eq (h : Placed F fs r q) (i : Nat) : q.free (place F fs i) = r.free i := by unfold IdRen.free; rw [h.get, h.next]

/-- **THE FIRST GAP**: nothing is bound from the counter `n` on, so the numbers below `n` are the near ones from here on. The near bound may also go up while no far number was seen. -/
theorem Placed.gap (n : Nat) (h : ∀ i, n ≤ i → r.get i = none) : Placed n [] r r := .start h

/-! ## The three kinds -/

/-- One kind's near bound and its far numbers. -/
structure Far where
  bound : Nat
  seen : List Nat

/-- The three kinds'. -/
structure Fars where
  names : Far
  levels : Far
  exprs : Far

structure PlacedMap (fs : Fars) (m q : RenMap) : Prop where
  names : Placed fs.names.bound fs.names.seen m.names q.names
  levels : Placed fs.levels.bound fs.levels.seen m.levels q.levels
  exprs : Placed fs.exprs.bound fs.exprs.seen m.exprs q.exprs

/-- The number of the line itself, at its place `p`. -/
def Own (f : Far) (i p : Nat) : Prop := Seen f.bound f.seen i ∧ p = place f.bound f.seen i

variable {fs : Fars} {m q q' : RenMap} {p : Nat} {L' : ConLeche.Frontend.LineRec}

/-- **A name's line by places.** -/
theorem renLine_name (h : PlacedMap fs m q) (ho : Own fs.names i p) {a b : ConLeche.Frontend.NameRec} (hr : nameIds q.names.word b = nameIds m.names.word a)
    (hq : renLine q (.name p b) = some (L', q')) : ∃ m', renLine m (.name i a) = some (L', m') ∧ PlacedMap fs m' q' := by
  obtain ⟨hs, rfl⟩ := ho
  simp only [renLine, h.names.free_eq, hr, h.names.next] at hq ⊢
  split at hq
  · rename_i hf; cases hq; rw [ite_eq_left hf]
    exact ⟨_, rfl, h.names.bind hs, h.levels, h.exprs⟩
  · cases hq

/-- **A level's line by places.** -/
theorem renLine_level (h : PlacedMap fs m q) (ho : Own fs.levels i p) {a b : ConLeche.Frontend.LevelRec}
    (hr : levelIds q.names.word q.levels.word b = levelIds m.names.word m.levels.word a)
    (hq : renLine q (.level p b) = some (L', q')) : ∃ m', renLine m (.level i a) = some (L', m') ∧ PlacedMap fs m' q' := by
  obtain ⟨hs, rfl⟩ := ho
  simp only [renLine, h.levels.free_eq, hr, h.levels.next] at hq ⊢
  split at hq
  · rename_i hf; cases hq; rw [ite_eq_left hf]
    exact ⟨_, rfl, h.names, h.levels.bind hs, h.exprs⟩
  · cases hq

/-- An expression's record without its binder name: that number is read and never looked up, so it may stand as a number or as a place. -/
def dropB : ConLeche.Frontend.ExprRec → ConLeche.Frontend.ExprRec
  | .lam _ bi t b => .lam 0 bi t b
  | .forallE _ bi t b => .forallE 0 bi t b
  | .letE _ t v b nd => .letE 0 t v b nd
  | r => r

theorem dropB_ids (f g h : Nat → Nat) (a : ConLeche.Frontend.ExprRec) : dropB (exprIds f g h a) = exprIds f g h (dropB a) := by cases a <;> rfl

/-- **An expression's line by places**: the same record, but for the binder name. -/
theorem renLine_expr (h : PlacedMap fs m q) (ho : Own fs.exprs i p) {a b : ConLeche.Frontend.ExprRec}
    (hr : exprIds q.names.word q.levels.word q.exprs.word (dropB b) = exprIds m.names.word m.levels.word m.exprs.word (dropB a))
    (hq : renLine q (.expr p b) = some (L', q')) :
    ∃ c c' j m', renLine m (.expr i a) = some (.expr j c, m') ∧ L' = .expr j c' ∧ dropB c = dropB c' ∧ PlacedMap fs m' q' := by
  obtain ⟨hs, rfl⟩ := ho
  simp only [renLine, h.exprs.free_eq, h.exprs.next] at hq ⊢
  split at hq
  · rename_i hf; cases hq; rw [ite_eq_left hf]
    exact ⟨_, _, _, _, rfl, rfl, by rw [dropB_ids, dropB_ids, hr], h.names, h.levels, h.exprs.bind hs⟩
  · cases hq

/-- **A declaration's line by places.** -/
theorem renLine_decl (h : PlacedMap fs m q) {a b : ConLeche.Frontend.DeclRec} (hr : declIds q.names.word q.exprs.word b = declIds m.names.word m.exprs.word a)
    (hq : renLine q (.decl b) = some (L', q')) : ∃ m', renLine m (.decl a) = some (L', m') ∧ PlacedMap fs m' q' := by
  simp only [renLine, hr] at hq ⊢
  cases hq
  exact ⟨_, rfl, h⟩

/-! ## What one reading gives, and that the next ones keep it -/

/-- The operand `u` was read as the place `v`. -/
def Stands (r q : IdRen) (u v : Nat) : Prop := q.get v = r.get u

theorem Stands.word {q'' : IdRen} {u v : Nat} (h : Stands r q'' u v) : q''.word v = r.word u := by unfold IdRen.word; rw [h]

/-- A list of operands read as a list of places. -/
def StandsL (r q : IdRen) : List Nat → List Nat → Prop
  | [], [] => True
  | u :: us, v :: vs => Stands r q u v ∧ StandsL r q us vs
  | _, _ => False

theorem StandsL.words {q'' : IdRen} : ∀ {us vs : List Nat}, StandsL r q'' us vs → vs.map q''.word = us.map r.word
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by rw [List.map_cons, List.map_cons, h.1.word, StandsL.words h.2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

end ConLecheX86.Model.Renum
