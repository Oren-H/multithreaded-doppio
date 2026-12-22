module

public import ConLecheX86.M5.RenumReader

@[expose] public section

namespace ConLecheX86.Link.Renum

open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum
open ConLecheX86.Link.Parse ConLecheX86.Link.Parse.Entries

/-! ## The applier on renumbered records -/

/-- One record renumbered and applied. -/
def stepR (app : Applier) (x : PState × RenMap) (r : LineRec) (n : Nat) : Except Exit (PState × RenMap) :=
  match renLine x.2 r with
  | none => .error .exhausted
  | some (r', m') =>
    match app x.1 r' n with
    | .error e => .error e
    | .ok p' => .ok (p', m')

/-- The records in order. -/
def foldR (app : Applier) : PState × RenMap → List LineRec → Nat → Except Exit (PState × RenMap)
  | x, [], _ => .ok x
  | x, r :: rs, n =>
    match stepR app x r n with
    | .error e => .error e
    | .ok x' => foldR app x' rs (n + 1)

/-- A successful fold with the renumbering beside it renumbers the list and folds the applier over the result. -/
theorem foldR_ok {app : Applier} : ∀ {rs : List LineRec} {p p' : PState} {m m' : RenMap} {n : Nat},
    foldR app (p, m) rs n = .ok (p', m') → ∃ rs', renLines m rs = some (rs', m') ∧ foldApp app p rs' n = .ok p'
  | [], p, p', m, m', n, h => by cases h; exact ⟨[], rfl, rfl⟩
  | r :: rs, p, p', m, m', n, h => by
    unfold foldR stepR at h
    dsimp only at h
    cases hm : renLine m r with
    | none => rw [hm] at h; cases h
    | some y =>
      obtain ⟨r1, m1⟩ := y
      rw [hm] at h
      dsimp only at h
      cases ha : app p r1 n with
      | error e => rw [ha] at h; cases h
      | ok p1 =>
        rw [ha] at h
        obtain ⟨rs', h1, h2⟩ := foldR_ok h
        exact ⟨r1 :: rs', by unfold renLines; rw [hm]; dsimp only; rw [h1]; rfl, by unfold foldApp; rw [ha]; exact h2⟩

/-- **The renumbering parse of a stream**: the start state, and a successful fold over the stream's records with the
renumbering beside it, are a parse with the renumbering reader. -/
theorem parseStream_of_foldR {room : Room} {st : Store} {b : ByteArray} {p p' : PState} {m' : RenMap}
    {rs : List LineRec} (hb : b.size < USize.size) (h0 : startM st = .ok p) (hr : Reads rdLine b 0 rs)
    (h : foldR (applyLineM room) (p, .start) rs 0 = .ok (p', m')) :
    parseStream rdRen room st b = .ok (p'.st, p'.decls) := by
  obtain ⟨rs', h1, h2⟩ := foldR_ok h
  have h3 := loopM_of_reads (room := room) (rdRen_reads hr (Reached.start b) h1) (p := p) (n := 0)
  unfold parseStream
  rw [ite_eq_left hb]
  simp only [bind, Except.bind, pure, Except.pure, h0]
  rw [h3, h2]

/-! ## The dense renumbering -/

/-- The renumbering of a parse state whose stream had no gap: every bound number stands for itself. -/
def DenseAt (p : PState) (m : RenMap) : Prop :=
  m = .dense p.names.size p.levels.size p.exprs.size ∧
    p.names.size ≤ 2 ^ 32 ∧ p.levels.size ≤ 2 ^ 32 ∧ p.exprs.size ≤ 2 ^ 32

theorem lk_dense {a : Array Handle} (ha : a.size ≤ 2 ^ 32) (i : Nat) : lk a ((IdRen.dense a.size).word i) = lk a i := by
  unfold IdRen.word IdRen.dense lk
  dsimp only
  by_cases hi : i < a.size
  · rw [ite_eq_left hi]; rfl
  · rw [ite_eq_right hi, Option.getD_none, Array.getElem?_eq_none (Nat.le_of_not_lt hi),
      Array.getElem?_eq_none (Nat.le_trans ha (of_decide_eq_true rfl))]

theorem dense_free {n : Nat} (hn : n < 2 ^ 32) : (IdRen.dense n).free n = true := by
  refine free_iff.mpr ⟨?_, ?_⟩
  · unfold IdRen.dense; dsimp only; rw [ite_eq_right (Nat.lt_irrefl n)]
  · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hn (of_decide_eq_true rfl))

theorem dense_bind (n : Nat) : (IdRen.dense n).bind n = .dense (n + 1) := by
  unfold IdRen.bind IdRen.dense
  congr 1
  funext j
  dsimp only
  by_cases hj : j = n
  · subst hj; rw [ite_eq_left rfl, ite_eq_left (Nat.lt_succ_self _)]
  · by_cases hlt : j < n
    · rw [ite_eq_right hj, ite_eq_left hlt, ite_eq_left (Nat.lt_succ_of_lt hlt)]
    · rw [ite_eq_right hj, ite_eq_right hlt, ite_eq_right (by omega)]

/-! ## The applier on a record whose numbers are looked up alike -/

section
variable {p : PState} {f g h : Nat → Nat}

theorem nameEntry_ids (hn : ∀ i, lk p.names (f i) = lk p.names i) (i : Nat) (r : NameRec) :
    nameEntry p i (nameIds f r) = nameEntry p i r := by
  cases r with
  | str q s => simp only [nameIds, nameEntry, hn]
  | num q k => simp only [nameIds, nameEntry, hn]

theorem levelEntry_ids (hn : ∀ i, lk p.names (f i) = lk p.names i) (hl : ∀ i, lk p.levels (g i) = lk p.levels i)
    (i : Nat) (r : LevelRec) : levelEntry p i (levelIds f g r) = levelEntry p i r := by
  cases r with
  | succ u => simp only [levelIds, levelEntry, hl]
  | max u v => simp only [levelIds, levelEntry, hl]
  | imax u v => simp only [levelIds, levelEntry, hl]
  | param n => simp only [levelIds, levelEntry, hn]

theorem mapM_ids {α : Type} {k : Nat → Except Exit α} (hk : ∀ i, k (f i) = k i) (l : List Nat) :
    (l.map f).mapM k = l.mapM k := by
  rw [List.mapM_map]
  exact congrArg (fun t => l.mapM t) (funext hk)

theorem exprEntry_ids (hn : ∀ i, lk p.names (f i) = lk p.names i) (hl : ∀ i, lk p.levels (g i) = lk p.levels i)
    (he : ∀ i, lk p.exprs (h i) = lk p.exprs i) (i : Nat) (r : ExprRec) :
    exprEntry p i (exprIds f g h r) = exprEntry p i r := by
  have : exprNode p (exprIds f g h r) = exprNode p r := by
    cases r with
    | bvar k => rfl
    | sort u => simp only [exprIds, exprNode, hl]
    | const n us => simp only [exprIds, exprNode, hn, mapM_ids hl]
    | app a b => simp only [exprIds, exprNode, he]
    | lam n bi t b => simp only [exprIds, exprNode, he]
    | forallE n bi t b => simp only [exprIds, exprNode, he]
    | letE n t v b nd => simp only [exprIds, exprNode, he]
    | proj n ix s => simp only [exprIds, exprNode, hn, he]
    | natVal n => rfl
    | strVal s => rfl
    | byteArrayVal b => rfl
  unfold exprEntry
  rw [this]

theorem cvH_ids (hn : ∀ i, lk p.names (f i) = lk p.names i) (he : ∀ i, lk p.exprs (h i) = lk p.exprs i) (c : CVRec) :
    cvH p (cvIds f h c) = cvH p c := by
  simp only [cvH, cvIds, hn, he, mapM_ids hn]

theorem recCheck_ids (hn : ∀ i, lk p.names (f i) = lk p.names i) (nPd nTypes nCtors : Nat)
    (tyNames tyTypes : List Handle) (r : IndRecRec) :
    recCheck p nPd nTypes nCtors tyNames tyTypes (recIds f h r) = recCheck p nPd nTypes nCtors tyNames tyTypes r := by
  cases r
  unfold recCheck
  dsimp only [recIds, cvIds]
  rw [hn]
  rfl

/-- The results of the validation over handles: the same count, the constructor records renumbered. -/
def ValH (f h : Nat → Nat) (a b : List (IndCtorRec × Handle) × Nat) : Prop :=
  b.1 = a.1.map (fun c => (ctorIds f h c.1, c.2)) ∧ a.2 = b.2

def CtH (f h : Nat → Nat) (a b : Array (IndCtorRec × Handle) × Nat) : Prop :=
  b.1 = a.1.map (fun c => (ctorIds f h c.1, c.2)) ∧ a.2 = b.2

theorem flagsBad_ids (tys : List IndTypeRec) : flagsBad (tys.map (typeIds f h)) = flagsBad tys := by
  unfold flagsBad
  rw [blockFlagsErr_ids]

theorem mapM_lk {α α' β : Type} {k : α' → Except Exit β} {k' : α → Except Exit β} {F : α → α'}
    (hk : ∀ a, k (F a) = k' a) (l : List α) : (l.map F).mapM k = l.mapM k' := by
  rw [List.mapM_map]
  exact congrArg (fun t => l.mapM t) (funext hk)

/-- A loop over the image of a list whose body gives the same on the image of an element. -/
theorem forIn_lk {α α' σ : Type} {F : α → α'} {k : α' → σ → Except Exit (ForInStep σ)}
    {k' : α → σ → Except Exit (ForInStep σ)} (hk : ∀ a s, k (F a) s = k' a s) :
    ∀ (l : List α) (s : σ), forIn (l.map F) s k = forIn l s k'
  | [], s => by simp only [List.map_nil, List.forIn_nil]
  | a :: l, s => by
    simp only [List.map_cons, List.forIn_cons, hk]
    refine congrArg (fun t => k' a s >>= t) (funext fun x => ?_)
    cases x with
    | done t => rfl
    | yield t => exact forIn_lk hk l t

theorem validateIndH_ids (hn : ∀ i, lk p.names (f i) = lk p.names i) (he : ∀ i, lk p.exprs (h i) = lk p.exprs i)
    (tys : List IndTypeRec) (cts : List IndCtorRec) (rcs : List IndRecRec) :
    Both (ValH f h) (validateIndH p tys cts rcs)
      (validateIndH p (tys.map (typeIds f h)) (cts.map (ctorIds f h)) (rcs.map (recIds f h))) := by
  unfold validateIndH
  have e1 : (tys.map (typeIds f h)).any (·.isUnsafe) = tys.any (·.isUnsafe) := by rw [List.any_map]; rfl
  have e2 : (tys.map (typeIds f h)).map (·.numParams) = tys.map (·.numParams) := by rw [List.map_map]; rfl
  have e3 : (tys.map (typeIds f h)).any (fun x => x.numNested != 0) = tys.any (fun x => x.numNested != 0) := by
    rw [List.any_map]; rfl
  have e4 : (tys.map (typeIds f h)).mapM (fun t => lk p.names t.cv.name) = tys.mapM fun t => lk p.names t.cv.name :=
    mapM_lk (F := typeIds f h) (k := fun t => lk p.names t.cv.name) (fun t => hn t.cv.name) tys
  have e5 : (tys.map (typeIds f h)).mapM (fun t => lk p.exprs t.cv.type) = tys.mapM fun t => lk p.exprs t.cv.type :=
    mapM_lk (F := typeIds f h) (k := fun t => lk p.exprs t.cv.type) (fun t => he t.cv.type) tys
  have e6 : (tys.map (typeIds f h)).mapM (fun t => t.ctors.mapM (lk p.names)) =
      tys.mapM fun t => t.ctors.mapM (lk p.names) :=
    mapM_lk (F := typeIds f h) (k := fun t => t.ctors.mapM (lk p.names)) (fun t => mapM_ids hn t.ctors) tys
  have e7 : (cts.map (ctorIds f h)).mapM (fun c => lk p.names c.cv.name) = cts.mapM fun c => lk p.names c.cv.name :=
    mapM_lk (F := ctorIds f h) (k := fun c => lk p.names c.cv.name) (fun c => hn c.cv.name) cts
  rw [e1, e2, e3, e4, e5, e6, e7, flagsBad_ids, List.length_map, List.length_map]
  refine Both.ite (fun _ => Both.error) fun _ => ?_
  refine Both.ite (fun _ => Both.error) fun _ => ?_
  refine Both.ite (fun _ => ?_) fun _ => Both.error
  refine Both.bind (Both.of_eq rfl) fun tyNames _ e => ?_
  subst e
  refine Both.bind (R := Eq) (Both.of_eq (forIn_lk (fun t s => ?_) tys _).symm) fun _ _ _ => ?_
  · show (List.map f t.all).mapM (lk p.names) >>= _ = _
    rw [mapM_ids hn]
  refine Both.bind (R := Eq) (Both.of_eq (forIn_lk (fun t s => ?_) rcs _).symm) fun _ _ _ => ?_
  · show (List.map f t.all).mapM (lk p.names) >>= _ = _
    rw [mapM_ids hn]
  refine Both.bind (Both.of_eq rfl) fun tyTypes _ e => ?_
  subst e
  refine Both.bind (Both.of_eq rfl) fun listed _ e => ?_
  subst e
  refine Both.bind (Both.of_eq rfl) fun ctorNames _ e => ?_
  subst e
  refine Both.ite (fun _ => ?_) fun _ => Both.error
  refine Both.ite (fun _ => ?_) fun _ => Both.error
  refine Both.bind (R := fun a b => b = a.map (fun c => (ctorIds f h c.1, c.2)))
    (Both.forIn_same (tyNames.zip listed) _ _ Array.map_empty.symm ?_) ?_
  · rintro ⟨T, ns⟩ - ord ord' hs
    refine Both.bind (R := CtH f h) (Both.forIn_same ns _ _ ⟨hs, rfl⟩ ?_) ?_
    · rintro n - ⟨a, j⟩ ⟨a', j'⟩ hs1
      obtain ⟨ha, hj⟩ := hs1
      dsimp only at ha hj
      subst hj
      dsimp only
      cases lastIdx ctorNames n with
      | none => exact Both.error
      | some k =>
      have hg : (cts.map (ctorIds f h)).toArray[k]? = (cts.toArray[k]?).map (ctorIds f h) := by
        rw [List.getElem?_toArray, List.getElem?_toArray, List.getElem?_map]
      dsimp only
      rw [hg]
      cases cts.toArray[k]? with
      | none => exact Both.error
      | some c =>
      obtain ⟨cv, us, nf, np, ci, iw⟩ := c
      have hpush : CtH f h (a.push (⟨cv, us, nf, np, ci, iw⟩, T), j + 1)
          (a'.push (ctorIds f h ⟨cv, us, nf, np, ci, iw⟩, T), j + 1) :=
        ⟨by dsimp only; rw [ha, Array.map_push], rfl⟩
      dsimp only [Option.map_some, ctorIds, cvIds] at hpush ⊢
      cases ci <;> cases iw
      · dsimp only [Option.map_none]
        rw [he]
        refine Both.bind (Both.of_eq rfl) fun cty _ e => ?_
        subst e
        refine Both.bind (Both.of_eq rfl) fun len _ e => ?_
        subst e
        exact Both.ite (fun _ => Both.ok hpush) fun _ => Both.error
      · dsimp only [Option.map_some]
        rw [hn, he]
        refine Both.bind (Both.of_eq rfl) fun iwn _ e => ?_
        subst e
        refine Both.ite (fun _ => ?_) fun _ => Both.error
        refine Both.bind (Both.of_eq rfl) fun cty _ e => ?_
        subst e
        refine Both.bind (Both.of_eq rfl) fun len _ e => ?_
        subst e
        exact Both.ite (fun _ => Both.ok hpush) fun _ => Both.error
      · dsimp only [Option.map_none]
        rw [he]
        refine Both.ite (fun _ => ?_) fun _ => Both.error
        refine Both.bind (Both.of_eq rfl) fun cty _ e => ?_
        subst e
        refine Both.bind (Both.of_eq rfl) fun len _ e => ?_
        subst e
        exact Both.ite (fun _ => Both.ok hpush) fun _ => Both.error
      · dsimp only [Option.map_some]
        rw [hn, he]
        refine Both.ite (fun _ => ?_) fun _ => Both.error
        refine Both.bind (Both.of_eq rfl) fun iwn _ e => ?_
        subst e
        refine Both.ite (fun _ => ?_) fun _ => Both.error
        refine Both.bind (Both.of_eq rfl) fun cty _ e => ?_
        subst e
        refine Both.bind (Both.of_eq rfl) fun len _ e => ?_
        subst e
        exact Both.ite (fun _ => Both.ok hpush) fun _ => Both.error
    · rintro ⟨a, j⟩ ⟨a', j'⟩ hs1
      exact Both.ok hs1.1
  · rintro ord ord' hs
    subst hs
    dsimp only
    have hr : (if (tys.any fun x => x.numNested != 0) = true then [] else rcs.map (recIds f h)) =
        (if (tys.any fun x => x.numNested != 0) = true then [] else rcs).map (recIds f h) := by
      split <;> rfl
    rw [hr, Array.toList_map, List.length_map]
    refine Both.bind (R := Eq) (Both.of_eq (forIn_lk (fun r s => ?_) _ _).symm) fun _ _ _ => ?_
    · rw [recCheck_ids hn]
    · exact Both.ok ⟨rfl, rfl⟩

theorem indBlockH_ids (hn : ∀ i, lk p.names (f i) = lk p.names i) (he : ∀ i, lk p.exprs (h i) = lk p.exprs i)
    (tys : List IndTypeRec) (cts : List (IndCtorRec × Handle)) (rcs : List IndRecRec) (nPd : Nat) :
    indBlockH p (tys.map (typeIds f h)) (cts.map fun c => (ctorIds f h c.1, c.2)) (rcs.map (recIds f h)) nPd =
      indBlockH p tys cts rcs nPd := by
  unfold indBlockH
  rw [mapM_lk (k' := fun t => do pure (CInfoH.indInfo (← cvH p t.cv) { flags := t.flags }))
      (fun t => by dsimp only [typeIds]; rw [cvH_ids hn he]; rfl) tys,
    mapM_lk (k' := fun (c, T) => do pure (CInfoH.ctorInfo (← cvH p c.cv) c.numParams c.numFields T))
      (fun c => by dsimp only [ctorIds]; rw [cvH_ids hn he]) cts,
    mapM_lk (k' := fun r => do
        let rules ← r.rules.mapM fun ru => do
          pure (RecRuleH.mk (← lk p.names ru.ctor) ru.nfields .plain (← lk p.exprs ru.rhs))
        pure (CInfoH.recInfo (← cvH p r.cv) (r.numParams + r.numMotives + r.numMinors + r.numIndices)
          (r.numParams + r.numMotives + r.numMinors) r.k rules))
      (fun r => by
        dsimp only [recIds]
        rw [cvH_ids hn he, mapM_lk (F := ruleIds f h) (k' := fun ru => do
          pure (RecRuleH.mk (← lk p.names ru.ctor) ru.nfields .plain (← lk p.exprs ru.rhs)))
          (fun ru => by dsimp only [ruleIds]; rw [hn, he])]) rcs]

/-- **A declaration record whose numbers are looked up alike** makes the same declaration over handles. -/
theorem declOfH_ids (hn : ∀ i, lk p.names (f i) = lk p.names i) (he : ∀ i, lk p.exprs (h i) = lk p.exprs i)
    (d : DeclRec) {dh : DeclH} (hd : declOfH p d = .ok dh) : declOfH p (declIds f h d) = .ok dh := by
  cases d with
  | ax cv u => rw [← hd]; simp only [declIds, declOfH, cvH_ids hn he]
  | defn cv v hi s => rw [← hd]; simp only [declIds, declOfH, cvH_ids hn he, he]
  | thm cv v => rw [← hd]; simp only [declIds, declOfH, cvH_ids hn he, he]
  | opaq cv v u => rw [← hd]; simp only [declIds, declOfH, cvH_ids hn he, he]
  | quot cv k => rw [← hd]; simp only [declIds, declOfH, cvH_ids hn he]
  | ind ts cs rs =>
    have hb := validateIndH_ids hn he ts cs rs
    unfold declOfH at hd
    dsimp only at hd
    cases hv : validateIndH p ts cs rs with
    | error e => rw [hv] at hd; cases hd
    | ok x =>
      obtain ⟨cs1, n⟩ := x
      obtain ⟨⟨cs2, n'⟩, h1, h2, h3⟩ := hb.ok_left hv
      dsimp only at h2 h3
      subst h2 h3
      rw [hv] at hd
      unfold declIds declOfH
      dsimp only
      rw [h1]
      exact (indBlockH_ids hn he ts cs1 rs n).trans hd

end

/-! ## One record, and a fold, of a stream without gaps -/

def AppDense (app : Applier) : Prop :=
  ∀ (p p' : PState) (m : RenMap) (r : LineRec) (n : Nat), DenseAt p m → app p r n = .ok p' →
    ∃ m', stepR app (p, m) r n = .ok (p', m') ∧ DenseAt p' m'

/-- A name line that is accepted binds the next name number and changes nothing else in the maps. -/
theorem nameEntry_sizes {p p' : PState} {i : Nat} {r : NameRec} (ha : nameEntry p i r = .ok p') :
    i = p.names.size ∧ i < 2 ^ 32 ∧ p'.names.size = p.names.size + 1 ∧ p'.levels = p.levels ∧ p'.exprs = p.exprs := by
  cases r with
  | str q s =>
    simp only [nameEntry, ebind_eq_ok, epure_eq_ok, liftO_eq_ok, lk_eq_ok, nextId_eq_ok] at ha
    obtain ⟨_, ⟨h1, h2⟩, _, -, _, -, _, -, rfl⟩ := ha
    exact ⟨h1, h2, Array.size_push _, rfl, rfl⟩
  | num q k =>
    simp only [nameEntry, ebind_eq_ok, epure_eq_ok, liftO_eq_ok, lk_eq_ok, nextId_eq_ok] at ha
    obtain ⟨_, ⟨h1, h2⟩, _, -, _, -, rfl⟩ := ha
    exact ⟨h1, h2, Array.size_push _, rfl, rfl⟩

/-- A level line. -/
theorem levelEntry_sizes {p p' : PState} {i : Nat} {r : LevelRec} (ha : levelEntry p i r = .ok p') :
    i = p.levels.size ∧ i < 2 ^ 32 ∧ p'.levels.size = p.levels.size + 1 ∧ p'.names = p.names ∧ p'.exprs = p.exprs := by
  cases r with
  | succ u =>
    simp only [levelEntry, ebind_eq_ok, epure_eq_ok, nextId_eq_ok, liftO_eq_ok, lk_eq_ok] at ha
    obtain ⟨_, ⟨h1, h2⟩, _, -, _, -, rfl⟩ := ha
    exact ⟨h1, h2, Array.size_push _, rfl, rfl⟩
  | max u v =>
    simp only [levelEntry, ebind_eq_ok, epure_eq_ok, nextId_eq_ok, liftO_eq_ok, lk_eq_ok] at ha
    obtain ⟨_, ⟨h1, h2⟩, _, -, _, -, _, -, rfl⟩ := ha
    exact ⟨h1, h2, Array.size_push _, rfl, rfl⟩
  | imax u v =>
    simp only [levelEntry, ebind_eq_ok, epure_eq_ok, nextId_eq_ok, liftO_eq_ok, lk_eq_ok] at ha
    obtain ⟨_, ⟨h1, h2⟩, _, -, _, -, _, -, rfl⟩ := ha
    exact ⟨h1, h2, Array.size_push _, rfl, rfl⟩
  | param n =>
    simp only [levelEntry, ebind_eq_ok, epure_eq_ok, nextId_eq_ok, liftO_eq_ok, lk_eq_ok] at ha
    obtain ⟨_, ⟨h1, h2⟩, _, -, _, -, rfl⟩ := ha
    exact ⟨h1, h2, Array.size_push _, rfl, rfl⟩

/-- An expression line. -/
theorem exprEntry_sizes {p p' : PState} {i : Nat} {r : ExprRec} (ha : exprEntry p i r = .ok p') :
    i = p.exprs.size ∧ i < 2 ^ 32 ∧ p'.exprs.size = p.exprs.size + 1 ∧ p'.names = p.names ∧ p'.levels = p.levels := by
  unfold exprEntry at ha
  obtain ⟨_, h1, ha⟩ := ebind_eq_ok.mp ha
  obtain ⟨h1, h2⟩ := nextId_eq_ok.mp h1
  obtain ⟨x, -, ha⟩ := ebind_eq_ok.mp ha
  cases epure_eq_ok.mp ha
  exact ⟨h1, h2, Array.size_push _, rfl, rfl⟩

/-- A record applied where it may stand. -/
theorem applyLineM_placed {room : Room} {p p' : PState} {r : LineRec} {n : Nat} (ha : applyLineM room p r n = .ok p') :
    r.placed (n == 0) = true := by
  unfold applyLineM at ha
  by_cases hp : r.placed (n == 0) = true
  · exact hp
  · rw [ite_eq_right hp] at ha; cases ha

/-- **The working model's applier on a dense state.** -/
theorem applyLineM_dense (room : Room) : AppDense (applyLineM room) := by
  intro p p' m r n hm ha
  obtain ⟨rfl, h1, h2, h3⟩ := hm
  have hn := fun i => lk_dense h1 i
  have hl := fun i => lk_dense h2 i
  have he := fun i => lk_dense h3 i
  have hp := applyLineM_placed ha
  unfold applyLineM at ha
  rw [ite_eq_left hp] at ha
  cases r with
  | header =>
    cases ha
    refine ⟨_, ?_, rfl, h1, h2, h3⟩
    unfold stepR applyLineM
    dsimp only [renLine]
    rw [ite_eq_left hp]
  | name i x =>
    dsimp only at ha
    obtain ⟨e1, e2, e3, e4, e5⟩ := nameEntry_sizes ha
    subst e1
    refine ⟨.dense p'.names.size p'.levels.size p'.exprs.size, ?_, rfl, by omega, by rw [e4]; exact h2,
      by rw [e5]; exact h3⟩
    have hr : renLine (.dense p.names.size p.levels.size p.exprs.size) (.name p.names.size x) =
        some (.name p.names.size (nameIds (IdRen.dense p.names.size).word x),
          .dense p'.names.size p'.levels.size p'.exprs.size) := by
      unfold renLine RenMap.dense
      dsimp only
      rw [ite_eq_left (dense_free e2), dense_bind, e3, e4, e5]
      rfl
    unfold stepR applyLineM
    dsimp only
    rw [hr]
    dsimp only
    rw [ite_eq_left (show LineRec.placed (n == 0) (.name p.names.size (nameIds _ x)) = true from hp), nameEntry_ids hn, ha]
  | level i x =>
    dsimp only at ha
    obtain ⟨e1, e2, e3, e4, e5⟩ := levelEntry_sizes ha
    subst e1
    refine ⟨.dense p'.names.size p'.levels.size p'.exprs.size, ?_, rfl, by rw [e4]; exact h1, by omega,
      by rw [e5]; exact h3⟩
    have hr : renLine (.dense p.names.size p.levels.size p.exprs.size) (.level p.levels.size x) =
        some (.level p.levels.size (levelIds (IdRen.dense p.names.size).word (IdRen.dense p.levels.size).word x),
          .dense p'.names.size p'.levels.size p'.exprs.size) := by
      unfold renLine RenMap.dense
      dsimp only
      rw [ite_eq_left (dense_free e2), dense_bind, e3, e4, e5]
      rfl
    unfold stepR applyLineM
    dsimp only
    rw [hr]
    dsimp only
    rw [ite_eq_left (show LineRec.placed (n == 0) (.level p.levels.size (levelIds _ _ x)) = true from hp), levelEntry_ids hn hl, ha]
  | expr i x =>
    dsimp only at ha
    obtain ⟨e1, e2, e3, e4, e5⟩ := exprEntry_sizes ha
    subst e1
    refine ⟨.dense p'.names.size p'.levels.size p'.exprs.size, ?_, rfl, by rw [e4]; exact h1, by rw [e5]; exact h2,
      by omega⟩
    have hr : renLine (.dense p.names.size p.levels.size p.exprs.size) (.expr p.exprs.size x) =
        some (.expr p.exprs.size (exprIds (IdRen.dense p.names.size).word (IdRen.dense p.levels.size).word
            (IdRen.dense p.exprs.size).word x),
          .dense p'.names.size p'.levels.size p'.exprs.size) := by
      unfold renLine RenMap.dense
      dsimp only
      rw [ite_eq_left (dense_free e2), dense_bind, e3, e4, e5]
      rfl
    unfold stepR applyLineM
    dsimp only
    rw [hr]
    dsimp only
    rw [ite_eq_left (show LineRec.placed (n == 0) (.expr p.exprs.size (exprIds _ _ _ x)) = true from hp), exprEntry_ids hn hl he, ha]
  | decl d =>
    dsimp only at ha
    obtain ⟨dh, hd, ha⟩ := ebind_eq_ok.mp ha
    have hp' : p'.names = p.names ∧ p'.levels = p.levels ∧ p'.exprs = p.exprs := by
      by_cases hr : room p.decls dh = true
      · rw [ite_eq_left hr] at ha; cases epure_eq_ok.mp ha; exact ⟨rfl, rfl, rfl⟩
      · rw [ite_eq_right hr] at ha; cases ha
    refine ⟨.dense p.names.size p.levels.size p.exprs.size, ?_, by rw [hp'.1, hp'.2.1, hp'.2.2],
      by rw [hp'.1]; exact h1, by rw [hp'.2.1]; exact h2, by rw [hp'.2.2]; exact h3⟩
    unfold stepR applyLineM
    dsimp only [renLine]
    rw [ite_eq_left (show LineRec.placed (n == 0) (.decl (declIds _ _ d)) = true from hp)]
    have hd' : declOfH p (declIds (RenMap.dense p.names.size p.levels.size p.exprs.size).names.word
        (RenMap.dense p.names.size p.levels.size p.exprs.size).exprs.word d) = .ok dh := declOfH_ids hn he d hd
    rw [hd', eok_bind, ha]

theorem foldR_of_foldApp {app : Applier} (hA : AppDense app) : ∀ {rs : List LineRec} {p p' : PState} {m : RenMap}
    {n : Nat}, DenseAt p m → foldApp app p rs n = .ok p' →
      ∃ m', foldR app (p, m) rs n = .ok (p', m') ∧ DenseAt p' m'
  | [], p, p', m, n, hm, h => by cases h; exact ⟨m, rfl, hm⟩
  | r :: rs, p, p', m, n, hm, h => by
    unfold foldApp at h
    cases ha : app p r n with
    | error e => rw [ha] at h; cases h
    | ok p1 =>
      rw [ha] at h
      obtain ⟨m1, h1, hm1⟩ := hA p p1 m r n hm ha
      obtain ⟨m2, h2, hm2⟩ := foldR_of_foldApp hA hm1 h
      exact ⟨m2, by unfold foldR; rw [h1]; exact h2, hm2⟩

end ConLecheX86.Link.Renum
