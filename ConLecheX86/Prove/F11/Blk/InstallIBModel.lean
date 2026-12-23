-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.Prove.F11.Blk.InstallIBCuts

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F11.Blk.IIns

/-! ## Two list helpers -/

/-- `getD` inside the list is `getElem` (Lean v4.36 has no `List.getD_eq_getElem`; this is
`List.getD_eq_getElem?_getD` followed by `List.getElem?_eq_getElem`). -/
theorem getD_eq {α : Type _} (l : List α) (i : Nat) (h : i < l.length) (d : α) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

/-! ## The monad: the three run lemmas and one `mapM` step -/

section Monad

variable {σ : Type}

/-- The `AM` bind, applied (`Link.Ind.AM.bind_apply` without the tier's law). -/
theorem amBind_apply {α β : Type} (x : AM σ α) (f : α → AM σ β) (s : σ) :
    (x >>= f) s = (x s) >>= (fun p => f p.1 p.2) := rfl

/-- The `AM` bind's inversion: an accepting composite is two accepting halves. -/
theorem amBind_ok {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s' : σ} {b : β}
    (h : (x >>= f) s = .ok (b, s')) :
    ∃ a s₁, x s = .ok (a, s₁) ∧ f a s₁ = .ok (b, s') := by
  rw [amBind_apply] at h
  revert h
  cases hx : x s with
  | error e => intro h; exact nomatch h
  | ok q =>
    obtain ⟨a, s₁⟩ := q
    intro h
    exact ⟨a, s₁, rfl, h⟩

/-- The `AM` bind, composed: two accepting halves make an accepting composite. -/
theorem amBind_mk {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s1 s' : σ} {a : α} {b : β}
    (h1 : x s = .ok (a, s1)) (h2 : f a s1 = .ok (b, s')) : (x >>= f) s = .ok (b, s') := by
  rw [amBind_apply, h1]; exact h2

/-- `pure` in `AM`, inverted. -/
theorem amPure_ok {α : Type} {a b : α} {s s' : σ} (h : (pure a : AM σ α) s = .ok (b, s')) :
    b = a ∧ s' = s := by
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- **One more element at the END of a `mapM`**: the machine's order. -/
theorem mapM_snoc_ok {α β : Type} {g : α → AM σ β} {l : List α} {x : α}
    {s s1 s2 : σ} {bs : List β} {b : β}
    (h : l.mapM g s = .ok (bs, s1)) (hx : g x s1 = .ok (b, s2)) :
    (l ++ [x]).mapM g s = .ok (bs ++ [b], s2) := by
  have h1 : ([x].mapM g) s1 = .ok ([b], s2) := by
    rw [List.mapM_cons]
    refine amBind_mk hx ?_
    rw [List.mapM_nil]
    rfl
  rw [List.mapM_append]
  refine amBind_mk h ?_
  refine amBind_mk h1 ?_
  rfl

end Monad

/-! ## The view -/

/-- **One more push**: `pushAll` is a left fold, so a constant appended to the list is pushed last. -/
theorem pushAll_snoc : ∀ (cs : List CInfoH) (c : CInfoH) (fe : EnvV),
    EnvV.pushAll (cs ++ [c]) fe = (EnvV.pushAll cs fe).push c
  | [], c, fe => rfl
  | d :: cs, c, fe => by
    show EnvV.pushAll (cs ++ [c]) (fe.push d) = _
    rw [pushAll_snoc cs c (fe.push d)]
    rfl

/-! ## The formers -/

section Formers

variable {σ : Type} [IndCtx σ]

/-- The list `blockFormers` maps over: the members' declared formers with their index. -/
abbrev fmList (p : BlockShape) : List (CValH × Nat) := (p.members.map (·.declared)).zipIdx

/-- Its length is the member count. -/
theorem fmList_length (p : BlockShape) : (fmList p).length = p.k := by
  simp [fmList, BlockShape.k]

/-- **One `blockCapsAt` step of the formers' prefix** (the machine makes former `i` and appends it). -/
theorem formersTake_succ {p : BlockShape} {isRec : Bool} {i : Nat} (hi : i < p.k)
    {s s1 s2 : σ} {cs : List CInfoH} {caps : IndCapsH}
    (h : @formersTake σ _ p isRec i s = .ok (cs, s1))
    (hc : @blockCapsAt σ _ p i isRec s1 = .ok (caps, s2)) :
    @formersTake σ _ p isRec (i + 1) s =
      .ok (cs ++ [.indInfo ((fmList p).getD i default).1 caps], s2) := by
  have hlen : i < (fmList p).length := by rw [fmList_length]; exact hi
  have hsplit : (fmList p).take (i + 1) = (fmList p).take i ++ [(fmList p)[i]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hlen]; rfl
  have hidx : ((fmList p)[i]).2 = i := by
    simp only [fmList, List.getElem_zipIdx, Nat.zero_add]
  have hval : ((fmList p)[i]).1 = ((fmList p).getD i default).1 := by
    rw [getD_eq _ _ hlen]
  unfold formersTake at h ⊢
  rw [hsplit]
  rw [← hval]
  refine mapM_snoc_ok h ?_
  show (blockCapsAt p ((fmList p)[i]).2 isRec >>=
    fun c => pure (CInfoH.indInfo ((fmList p)[i]).1 c) : AM σ CInfoH) s1 = _
  rw [hidx, amBind_apply, hc]
  rfl

/-- **The full prefix IS `blockFormers`.** -/
theorem formersTake_full (p : BlockShape) (isRec : Bool) :
    @formersTake σ _ p isRec p.k = @blockFormers σ _ p isRec := by
  unfold formersTake blockFormers
  rw [show (fmList p).take p.k = fmList p by rw [← fmList_length p, List.take_length]]

end Formers

/-! ## The constructors (pure) -/

/-- The group of member `mi`, as `blockCtors` reads it. -/
theorem ctorGroups_getD (p : BlockShape) {mi : Nat} (hmi : mi < p.k) :
    p.ctorGroups.getD mi default =
      ((p.members.getD mi default).cvT.name, (p.members.getD mi default).ctors) := by
  have hlen : mi < p.members.length := hmi
  unfold BlockShape.ctorGroups
  rw [getD_eq _ _ (by simpa using hlen), List.getElem_map, getD_eq _ _ hlen]

/-- The length of the group list. -/
theorem ctorGroups_length (p : BlockShape) : p.ctorGroups.length = p.k := by
  simp [BlockShape.ctorGroups, BlockShape.k]

/-- **One constructor more of the current group.** -/
theorem groupTake_succ (p : BlockShape) {mi ci : Nat} (hci : ci < ctorsOf p mi) :
    groupTake p mi (ci + 1) = groupTake p mi ci ++
      [.ctorInfo ((p.members.getD mi default).ctors.getD ci default).1 p.nP
        ((p.members.getD mi default).ctors.getD ci default).2 (p.members.getD mi default).cvT.name] := by
  have hci' : ci < (p.members.getD mi default).ctors.length := hci
  unfold groupTake
  rw [List.take_add_one, List.getElem?_eq_getElem hci', List.map_append, getD_eq _ _ hci']
  rfl

/-- **One member group more**: the group of `mi` is exactly `groupTake p mi (ctorsOf p mi)`. -/
theorem ctorsTake_succ (p : BlockShape) {mi : Nat} (hmi : mi < p.k) :
    ctorsTake p (mi + 1) = ctorsTake p mi ++ groupTake p mi (ctorsOf p mi) := by
  have hlen : mi < p.ctorGroups.length := by rw [ctorGroups_length]; exact hmi
  unfold ctorsTake
  rw [List.take_add_one, List.getElem?_eq_getElem hlen, List.flatMap_append]
  congr 1
  have hg : p.ctorGroups[mi] = p.ctorGroups.getD mi default := (getD_eq _ _ hlen default).symm
  rw [hg, ctorGroups_getD p hmi]
  show (((p.members.getD mi default).ctors).map _) ++ [] = groupTake p mi (ctorsOf p mi)
  unfold groupTake ctorsOf
  rw [List.take_length, List.append_nil]

/-- **The full prefix IS `blockCtors`.** -/
theorem ctorsTake_full (p : BlockShape) : ctorsTake p p.k = blockCtors p := by
  unfold ctorsTake blockCtors
  rw [show p.ctorGroups.take p.k = p.ctorGroups by rw [← ctorGroups_length p, List.take_length]]

/-! ## The recursors -/

section Recs

variable {σ : Type} [IndCtx σ]

/-- **One `recFire` step at the END of the list.** `blockRecs` recurses head first and conses its record in
front, while the machine appends one record per iteration: this is the lemma that bridges the two. -/
theorem blockRecs_snoc {p : BlockShape} : ∀ (l : List RecShape) (rc : RecShape)
    {s s1 s2 : σ} {rs : List CInfoH} {f : RecRuleFireH},
    @blockRecs σ _ p l s = .ok (rs, s1) → @recFire σ _ p rc s1 = .ok (f, s2) →
    @blockRecs σ _ p (l ++ [rc]) s =
      .ok (rs ++ [.recInfo rc.cvR rc.mI rc.rP rc.isK (rc.rules.map ({ · with fire := f }))], s2)
  | [], rc, s, s1, s2, rs, f, h, hf => by
    obtain ⟨hrs, hs⟩ := amPure_ok h
    subst hrs
    rw [hs] at hf
    show @blockRecs σ _ p [rc] s = _
    unfold blockRecs
    refine amBind_mk hf ?_
    rfl
  | r :: l, rc, s, s1, s2, rs, f, h, hf => by
    unfold blockRecs at h
    obtain ⟨f0, t0, hf0, h2⟩ := amBind_ok h
    obtain ⟨rs', t1, hrs', h3⟩ := amBind_ok h2
    obtain ⟨hr1, hr2⟩ := amPure_ok h3
    subst hr1
    rw [hr2] at hf
    show @blockRecs σ _ p (r :: (l ++ [rc])) s = _
    unfold blockRecs
    refine amBind_mk hf0 ?_
    refine amBind_mk (blockRecs_snoc l rc hrs' hf) ?_
    rfl

/-- **The full prefix IS `blockRecs p p.recs`.** -/
theorem recsTake_full (p : BlockShape) : p.recs.take p.recs.length = p.recs := List.take_length

end Recs

end ConLecheX86.Prove.F11.Blk.IIns
