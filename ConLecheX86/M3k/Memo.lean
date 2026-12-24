module

public import ConLecheX86.M3k.Spec
public import ConLeche.Verify.Deep
public import ConLeche.Verify.InferLeaves
public import ConLeche.Verify.Cached.KnotC

public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model Std.WP
open scoped Lean.Order

variable {P env : Env} {fe : EnvV}

/-! ## The pure side: depth invariance and scope of each slot -/

theorem Slot.depth_inv (henv : EnvWF env) (sl : Slot) {eager : Bool} {d₁ d₂ : Nat}
    {e : Expr} (h₁ : Expr.wscopedB d₁ e = true) (h₂ : Expr.wscopedB d₂ e = true) :
    sl.op eager env d₁ e = sl.op eager env d₂ e := by
  cases sl
  · exact whnfCore_depth_inv henv h₁ h₂
  · exact whnfCore_depth_inv henv h₁ h₂
  · exact whnf_depth_inv henv h₁ h₂
  · exact inferTypeCore_depth_inv henv h₁ h₂
  · exact inferTypeIO_depth_inv henv h₁ h₂

theorem Slot.ws (henv : EnvWF env) (sl : Slot) {eager : Bool} {d : Nat} {e v : Expr}
    (h : sl.op eager env d e = .ok v) (hw : Expr.WScoped d e) : Expr.WScoped d v := by
  cases sl
  · exact whnfCore_WScoped henv h hw
  · exact whnfCore_WScoped henv h hw
  · exact whnf_WScoped henv h hw
  · exact inferTypeCore_WScoped henv h hw
  · exact inferTypeIO_WScoped henv h hw

/-! ## The views of the memo sets -/

/-- A slot's view of a tower's memo set is the unary probe. -/
theorem RState.memos_get (s : RState) (eager : Bool) (sl : Slot) :
    (s.memos eager).get sl = ⟨s.getU eager sl⟩ := by
  cases sl <;> rfl

theorem RState.memos_get? (s : RState) (eager : Bool) (sl : Slot) (k : Handle) :
    ((s.memos eager).get sl).get? k = s.getU eager sl k := by
  rw [RState.memos_get]

/-- The defeq view of a tower's memo set is the defeq probe. -/
theorem RState.memos_defeq (s : RState) (eager : Bool) :
    (s.memos eager).defeq = ⟨s.getB eager⟩ := rfl

/-! ## The shapes of the writes -/

/-- **Where the second home's map is empty, it is empty at every number**: at the entry and behind a flush. -/
theorem RState.second_of_empty {s : RState} (h : s.pair2 = ∅) : s.second = ∅ := by
  unfold RState.second; rw [h]; exact ite_self _

theorem RState.xPut_eqW (s : RState) (k : Handle) (f : XRec → XRec) : s.xPut k f = s.xPutW false k f := rfl

theorem RState.xPutW_eq (s : RState) (q : Bool) (k : Handle) (f : XRec → XRec) :
    s.xPutW q k f = { s with xrec := (s.xPutW q k f).xrec, xrec2 := (s.xPutW q k f).xrec2 } := by
  unfold RState.xPutW RState.xPut2
  split
  · rfl
  · split
    · rfl
    · split
      · split
        · split <;> rfl
        · rfl
      · rfl

theorem RState.xPutW_store (s : RState) (q : Bool) (k : Handle) (f : XRec → XRec) :
    (s.xPutW q k f).store = s.store := by
  rw [RState.xPutW_eq]

theorem RState.xPutW_t1 (s : RState) (q : Bool) (k : Handle) (f : XRec → XRec) : (s.xPutW q k f).t1 = s.t1 := by
  rw [RState.xPutW_eq]

theorem RState.xPutW_t2 (s : RState) (q : Bool) (k : Handle) (f : XRec → XRec) : (s.xPutW q k f).t2 = s.t2 := by
  rw [RState.xPutW_eq]

theorem RState.xPutW_pair (s : RState) (q : Bool) (k : Handle) (f : XRec → XRec) :
    (s.xPutW q k f).pair = s.pair := by
  rw [RState.xPutW_eq]

theorem RState.xPutW_pairTab (s : RState) (q : Bool) (k : Handle) (f : XRec → XRec) : (s.xPutW q k f).pairTab = s.pairTab := by
  rw [RState.xPutW_eq]; rfl

/-- **The X-record put changes only `xrec`.** -/
theorem RState.xPut_eq (s : RState) (k : Handle) (f : XRec → XRec) :
    s.xPut k f = { s with xrec := (s.xPut k f).xrec } := by
  unfold RState.xPut
  split
  · rfl
  · split <;> rfl

theorem RState.xPut_store (s : RState) (k : Handle) (f : XRec → XRec) :
    (s.xPut k f).store = s.store := by
  rw [RState.xPut_eq]

theorem RState.xPut_t1 (s : RState) (k : Handle) (f : XRec → XRec) : (s.xPut k f).t1 = s.t1 := by
  rw [RState.xPut_eq]

theorem RState.xPut_t2 (s : RState) (k : Handle) (f : XRec → XRec) : (s.xPut k f).t2 = s.t2 := by
  rw [RState.xPut_eq]

theorem RState.xPut_pair (s : RState) (k : Handle) (f : XRec → XRec) :
    (s.xPut k f).pair = s.pair := by
  rw [RState.xPut_eq]

theorem RState.xPut_pairTab (s : RState) (k : Handle) (f : XRec → XRec) : (s.xPut k f).pairTab = s.pairTab := by
  rw [RState.xPut_eq]; rfl

theorem RState.pair_putURaw (s : RState) (e : Bool) (sl : Slot) (k v : Handle) :
    (s.putURaw e sl k v).pair = s.pair := by
  cases e <;> cases sl <;> first | rfl | exact RState.xPut_pair ..

/-- A unary write leaves the pairs' table alone. -/
theorem RState.pairTab_putURaw (s : RState) (e : Bool) (sl : Slot) (k v : Handle) : (s.putURaw e sl k v).pairTab = s.pairTab := by
  cases e <;> cases sl <;> first | rfl | exact RState.xPut_pairTab ..

theorem RState.pair2_putURaw (s : RState) (e : Bool) (sl : Slot) (k v : Handle) : (s.putURaw e sl k v).pair2 = s.pair2 :=
  congrArg (fun p => p.2.2.1) (RState.pairTab_putURaw s e sl k v)

/-- **A unary write changes only the four tower tables.** -/
theorem RState.putURaw_eq (s : RState) (e : Bool) (sl : Slot) (k v : Handle) :
    s.putURaw e sl k v =
      { s with
        t1 := (s.putURaw e sl k v).t1
        t2 := (s.putURaw e sl k v).t2
        xrec := (s.putURaw e sl k v).xrec
        xrec2 := (s.putURaw e sl k v).xrec2
        pair := (s.putURaw e sl k v).pair } := by
  cases e <;> cases sl <;> simp only [RState.putURaw] <;> (try rw [RState.xPut_eq]) <;> rfl

/-- **A state that differs only in the pairs' table**: its sets, its second home and its number. -/
def PairOnly (s s' : RState) : Prop := s' = { s with pair := s'.pair, pup := s'.pup, pair2 := s'.pair2, pair2At := s'.pair2At }

theorem PairOnly.trans {s s' s'' : RState} (h : PairOnly s s') (h' : PairOnly s' s'') : PairOnly s s'' := by
  unfold PairOnly at *
  rw [h', h]

theorem RState.put2_only (s : RState) (k : PairKey) (r : Bool) : PairOnly s (s.put2 k r) := by
  unfold RState.put2 PairOnly
  rfl

theorem RState.aside_only (s : RState) (w : Way) : PairOnly s (s.aside w) := by
  unfold RState.aside
  split
  · rfl
  · exact RState.put2_only _ _ _

/-- **A pair write changes only the pairs' table.** -/
theorem RState.putWay_only (s : RState) (e ph : Bool) (k : Handle × Handle) (r : Bool) : PairOnly s (s.putWay e ph k r) := by
  unfold RState.putWay
  dsimp only
  split
  · split
    · split
      · rfl
      · exact ((RState.aside_only _ _).trans (RState.put2_only _ _ _)).trans rfl
    · rfl
  · rfl
  · rfl

theorem PairOnly.store {s s' : RState} (h : PairOnly s s') : s'.store = s.store := by rw [h]
theorem PairOnly.getU {s s' : RState} (h : PairOnly s s') : s'.getU = s.getU := by rw [h]; funext e sl k; cases e <;> cases sl <;> rfl
theorem PairOnly.getW {s s' : RState} (h : PairOnly s s') : s'.getW = s.getW := by rw [h]; rfl

theorem RState.store_putURaw (s : RState) (e : Bool) (sl : Slot) (k v : Handle) :
    (s.putURaw e sl k v).store = s.store := by
  rw [RState.putURaw_eq]

theorem RState.store_putBRaw (s : RState) (e : Bool) (k : Handle × Handle) (r : Bool) :
    (s.putBRaw e k r).store = s.store := (RState.putWay_only s e false k r).store

/-! ## The view laws -/

theorem RState.xPutW_rec {s : RState} {q : Bool} {k k' : Handle} {f : XRec → XRec} :
    ((s.xPutW q k f).xrec[k']? = s.xrec[k']? ∨ k = k' ∧ (s.xPutW q k f).xrec[k']? = some (f ((s.xrec[k']?).getD {}))) ∧
      ∀ v', FormSets.look (s.xPutW q k f).xrec2 k' = some v' → FormSets.look s.xrec2 k' = some v' ∨ k = k' ∧ (f {}).whnfP = some v' := by
  unfold RState.xPutW
  split
  · rename_i x hx
    refine ⟨?_, fun _ h => .inl h⟩
    show (s.xrec.insert k (f x))[k']? = _ ∨ _ ∧ (s.xrec.insert k (f x))[k']? = _
    rw [Std.HashMap.getElem?_insert]
    split
    · rename_i hk
      have hk' : k = k' := eq_of_beq hk
      subst hk'
      exact .inr ⟨rfl, by rw [hx]; rfl⟩
    · exact .inl rfl
  · rename_i hx
    split
    · refine ⟨?_, fun _ h => .inl h⟩
      show (s.xrec.insert k (f {}))[k']? = _ ∨ _ ∧ (s.xrec.insert k (f {}))[k']? = _
      rw [Std.HashMap.getElem?_insert]
      split
      · rename_i hk
        have hk' : k = k' := eq_of_beq hk
        subst hk'
        exact .inr ⟨rfl, by rw [hx]; rfl⟩
      · exact .inl rfl
    · split
      · unfold RState.xPut2
        split
        · rename_i v hv
          split
          · exact ⟨.inl rfl, fun _ h => .inl h⟩
          · refine ⟨.inl rfl, fun v' h => ?_⟩
            rcases FormSets.look_put (show FormSets.look (FormSets.put s.xrec2 k v) k' = some v' from h) with ⟨rfl, rfl⟩ | h
            · exact .inr ⟨rfl, hv⟩
            · exact .inl h
        · exact ⟨.inl rfl, fun _ h => .inl h⟩
      · exact ⟨.inl rfl, fun _ h => .inl h⟩

theorem RState.xPutW_bind_same {s : RState} {q : Bool} {k k' : Handle} {f : XRec → XRec}
    {p : XRec → Option Handle} {v v' : Handle} (h : ((s.xPutW q k f).xrec[k']?).bind p = some v')
    (hf : ∀ x, p (f x) = some v) :
    (k = k' ∧ v = v') ∨ (s.xrec[k']?).bind p = some v' := by
  rcases (RState.xPutW_rec (s := s) (q := q) (k := k) (k' := k') (f := f)).1 with h1 | ⟨hk, h1⟩
  · rw [h1] at h; exact .inr h
  · rw [h1] at h
    exact .inl ⟨hk, Option.some.inj ((hf _).symm.trans h)⟩

/-- A slot an X-record put does not write: an old entry. -/
theorem RState.xPutW_bind_other {s : RState} {q : Bool} {k k' : Handle} {f : XRec → XRec}
    {p : XRec → Option Handle} {v' : Handle} (h : ((s.xPutW q k f).xrec[k']?).bind p = some v')
    (hf : ∀ x, p (f x) = p x) (h0 : p {} = none) : (s.xrec[k']?).bind p = some v' := by
  rcases (RState.xPutW_rec (s := s) (q := q) (k := k) (k' := k') (f := f)).1 with h1 | ⟨-, h1⟩
  · rw [h1] at h; exact h
  · rw [h1] at h
    have h2 : p ((s.xrec[k']?).getD {}) = some v' := (hf _).symm.trans h
    cases hx : s.xrec[k']? with
    | some x => rw [hx] at h2; exact h2
    | none => rw [hx] at h2; exact absurd (h0.symm.trans h2) (by simp)

theorem RState.xGet_second {s : RState} {q : Bool} {k k' : Handle} {f : XRec → XRec} {p : XRec → Option Handle} {v' : Handle}
    (h : ((FormSets.look (s.xPutW q k f).xrec2 k').bind fun v => p { whnfP := some v }) = some v') :
    ((FormSets.look s.xrec2 k').bind fun v => p { whnfP := some v }) = some v' ∨ ∃ w, k = k' ∧ (f {}).whnfP = some w ∧ p { whnfP := some w } = some v' := by
  cases hl : FormSets.look (s.xPutW q k f).xrec2 k' with
  | none => rw [hl] at h; exact nomatch h
  | some w =>
    rw [hl] at h
    rcases (RState.xPutW_rec (s := s) (q := q) (k := k) (k' := k') (f := f)).2 w hl with h2 | ⟨hk, h2⟩
    · rw [h2]; exact .inl h
    · exact .inr ⟨w, hk, h2, h⟩

theorem RState.xGet_sameW {s : RState} {q : Bool} {k k' : Handle} {f : XRec → XRec}
    {p : XRec → Option Handle} {v v' : Handle} (h : (s.xPutW q k f).xGet k' p = some v')
    (hf : ∀ x, p (f x) = some v) (hs : ∀ w v', (f {}).whnfP = some w → p { whnfP := some w } = some v' → v = v' := by intro _ _ h1 h2; first | exact Option.some.inj (h1.trans h2) | exact nomatch h2) :
    (k = k' ∧ v = v') ∨ s.xGet k' p = some v' := by
  unfold RState.xGet at h ⊢
  rcases (RState.xPutW_rec (s := s) (q := q) (k := k) (k' := k') (f := f)).1 with h1 | ⟨hk, h1⟩
  · rw [h1] at h
    cases hx : (s.xrec[k']?).bind p with
    | some w => rw [hx, Option.some_or] at h; exact .inr (by rw [Option.some_or]; exact h)
    | none =>
      rw [hx, Option.none_or] at h
      rw [Option.none_or]
      rcases RState.xGet_second h with h2 | ⟨w, hk, h2, h3⟩
      · exact .inr h2
      · exact .inl ⟨hk, hs w v' h2 h3⟩
  · rw [h1, show (some (f ((s.xrec[k']?).getD {}))).bind p = some v from hf _, Option.some_or] at h
    exact .inl ⟨hk, Option.some.inj h⟩

theorem RState.xGet_otherW {s : RState} {q : Bool} {k k' : Handle} {f : XRec → XRec}
    {p : XRec → Option Handle} {v' : Handle} (h : (s.xPutW q k f).xGet k' p = some v')
    (hf : ∀ x, p (f x) = p x) (h0 : p {} = none) (hs : ∀ w, (f {}).whnfP = some w → p { whnfP := some w } = none := by intro _ h1; first | rfl | exact nomatch h1) :
    s.xGet k' p = some v' := by
  unfold RState.xGet at h ⊢
  have hold : ∀ o : Option XRec, (some (f (o.getD {}))).bind p = o.bind p := fun o => by
    cases o with
    | none => exact (hf _).trans h0
    | some x => exact hf x
  have e1 : ((s.xPutW q k f).xrec[k']?).bind p = (s.xrec[k']?).bind p := by
    rcases (RState.xPutW_rec (s := s) (q := q) (k := k) (k' := k') (f := f)).1 with h1 | ⟨-, h1⟩
    · rw [h1]
    · rw [h1]; exact hold _
  rw [e1] at h
  cases hx : (s.xrec[k']?).bind p with
  | some w => rw [hx, Option.some_or] at h; rw [Option.some_or]; exact h
  | none =>
    rw [hx, Option.none_or] at h
    rw [Option.none_or]
    rcases RState.xGet_second h with h2 | ⟨w, -, h2, h3⟩
    · exact h2
    · rw [hs w h2] at h3; exact nomatch h3

theorem RState.getW_xPutW {s : RState} {q : Bool} {k k' W : Handle} {f : XRec → XRec} (hf : ∀ x, (f x).want = x.want) (h : (s.xPutW q k f).getW k' = some W) :
    s.getW k' = some W := RState.xGet_otherW h hf rfl

theorem RState.xPut_bind_same {s : RState} {k k' : Handle} {f : XRec → XRec} {p : XRec → Option Handle} {v v' : Handle} (h : ((s.xPut k f).xrec[k']?).bind p = some v')
    (hf : ∀ x, p (f x) = some v) : (k = k' ∧ v = v') ∨ (s.xrec[k']?).bind p = some v' := RState.xPutW_bind_same (q := false) h hf

/-- A slot an X-record put does not write: an old entry. -/
theorem RState.xPut_bind_other {s : RState} {k k' : Handle} {f : XRec → XRec} {p : XRec → Option Handle} {v' : Handle} (h : ((s.xPut k f).xrec[k']?).bind p = some v')
    (hf : ∀ x, p (f x) = p x) (h0 : p {} = none) : (s.xrec[k']?).bind p = some v' := RState.xPutW_bind_other (q := false) h hf h0

theorem RState.xPut_xrec2 (s : RState) (k : Handle) (f : XRec → XRec) : (s.xPut k f).xrec2 = s.xrec2 := by
  unfold RState.xPut
  split
  · rfl
  · split <;> rfl

theorem RState.xGet_same {s : RState} {k k' : Handle} {f : XRec → XRec} {p : XRec → Option Handle} {v v' : Handle} (h : (s.xPut k f).xGet k' p = some v')
    (hf : ∀ x, p (f x) = some v) : (k = k' ∧ v = v') ∨ s.xGet k' p = some v' := by
  unfold RState.xGet at h ⊢
  rw [RState.xPut_xrec2] at h
  cases h1 : ((s.xPut k f).xrec[k']?).bind p with
  | some w =>
    rw [h1, Option.some_or] at h
    cases h
    exact (RState.xPut_bind_same h1 hf).imp id fun h2 => by rw [h2, Option.some_or]
  | none =>
    rw [h1, Option.none_or] at h
    rcases (RState.xPutW_rec (s := s) (q := false) (k := k) (k' := k') (f := f)).1 with h2 | ⟨-, h2⟩
    · refine .inr ?_
      have h3 : (s.xrec[k']?).bind p = none := by rw [← h1]; exact congrArg (Option.bind · p) h2.symm
      rw [h3, Option.none_or]; exact h
    · have h3 : ((s.xPut k f).xrec[k']?).bind p = some v := (congrArg (Option.bind · p) h2).trans (hf _)
      rw [h1] at h3; exact nomatch h3

theorem RState.xGet_other {s : RState} {k k' : Handle} {f : XRec → XRec} {p : XRec → Option Handle} {v' : Handle} (h : (s.xPut k f).xGet k' p = some v')
    (hf : ∀ x, p (f x) = p x) (h0 : p {} = none) : s.xGet k' p = some v' := by
  unfold RState.xGet at h ⊢
  rw [RState.xPut_xrec2] at h
  have hold : ∀ o : Option XRec, (some (f (o.getD {}))).bind p = o.bind p := fun o => by
    cases o with
    | none => exact (hf _).trans h0
    | some x => exact hf x
  have e1 : ((s.xPut k f).xrec[k']?).bind p = (s.xrec[k']?).bind p := by
    rcases (RState.xPutW_rec (s := s) (q := false) (k := k) (k' := k') (f := f)).1 with h1 | ⟨-, h1⟩
    · exact congrArg (Option.bind · p) h1
    · exact (congrArg (Option.bind · p) h1).trans (hold _)
  rw [e1] at h; exact h

theorem RState.xPut_tables (s : RState) (k : Handle) (f : XRec → XRec) :
    s.xPut k f = { s with t1 := (s.xPut k f).t1, t2 := (s.xPut k f).t2, xrec := (s.xPut k f).xrec, xrec2 := (s.xPut k f).xrec2, pair := (s.xPut k f).pair } := by
  rw [RState.xPut_t1, RState.xPut_t2, RState.xPut_pair, RState.xPut_xrec2]; exact RState.xPut_eq ..

theorem RState.xPut_bind_eq (s : RState) (k k' : Handle) {f : XRec → XRec} {p : XRec → Option Handle} (hf : ∀ x, p (f x) = p x) (h0 : p {} = none) :
    ((s.xPut k f).xrec[k']?).bind p = (s.xrec[k']?).bind p := by
  unfold RState.xPut
  split
  · rename_i x hx
    simp only [Std.HashMap.getElem?_insert]
    split
    · rename_i hk
      rw [← eq_of_beq hk, hx]
      exact hf x
    · rfl
  · rename_i hx
    split
    · simp only [Std.HashMap.getElem?_insert]
      split
      · rename_i hk
        rw [← eq_of_beq hk, hx]
        exact (hf {}).trans h0
      · rfl
    · rfl

theorem RState.xGet_eq (s : RState) (k k' : Handle) {f : XRec → XRec} {p : XRec → Option Handle} (hf : ∀ x, p (f x) = p x) (h0 : p {} = none) :
    (s.xPut k f).xGet k' p = s.xGet k' p := by
  unfold RState.xGet; rw [RState.xPut_bind_eq s k k' hf h0, RState.xPut_xrec2]

theorem RState.getW_xPut (s : RState) (k : Handle) {f : XRec → XRec} (hf : ∀ x, (f x).want = x.want) : (s.xPut k f).getW = s.getW :=
  funext fun k' => RState.xGet_eq s k k' hf rfl

theorem RState.getU_mark {s : RState} {m : Nat} {pe k v : Handle} {e' : Bool} {sl : Slot} (h : (s.xPut pe fun x => { x with seen := m }).getU e' sl k = some v) :
    s.getU e' sl k = some v := by
  cases e' <;> cases sl <;> simp only [RState.getU, RState.xPut_t1, RState.xPut_t2] at h ⊢ <;>
    first
    | exact h
    | exact RState.xPut_bind_other h (fun _ => rfl) rfl
    | exact RState.xGet_other h (fun _ => rfl) rfl

theorem RState.getU_xPutW {s : RState} {q : Bool} {k v : Handle} {e' : Bool} {sl' : Slot} {k' v' : Handle} (h : (s.xPutW q k fun x => { x with whnfP := some v }).getU e' sl' k' = some v') :
    (false = e' ∧ Slot.whnf = sl' ∧ k = k' ∧ v = v') ∨ s.getU e' sl' k' = some v' := by
  cases e' <;> cases sl' <;> simp only [RState.getU, RState.xPutW_t1, RState.xPutW_t2] at h <;>
    first
    | exact absurd h (by simp)
    | exact (RState.xGet_sameW h (fun _ => rfl)).imp (fun ⟨h1, h2⟩ => ⟨rfl, rfl, h1, h2⟩) id
    | exact Or.inr (RState.xGet_otherW h (fun _ => rfl) rfl)
    | exact Or.inr (RState.xPutW_bind_other h (fun _ => rfl) rfl)
    | exact Or.inr h

/-- **The unary view law**: a read after a unary write is the written entry (same tower, slot and
key) or an old entry. -/
theorem RState.getU_putURaw {s : RState} {e e' : Bool} {sl sl' : Slot} {k k' v v' : Handle}
    (h : (s.putURaw e sl k v).getU e' sl' k' = some v') :
    (e = e' ∧ sl = sl' ∧ k = k' ∧ v = v') ∨ s.getU e' sl' k' = some v' := by
  cases e <;> cases sl <;> cases e' <;> cases sl' <;>
    simp only [RState.putURaw, RState.getU, RState.xPut_t1, RState.xPut_t2] at h <;>
    first
    | exact absurd h (by simp)
    | exact (Memo.get?_put h).imp (fun ⟨h1, h2⟩ => ⟨rfl, rfl, h1, h2⟩) id
    | exact (RState.xPut_bind_same h (fun _ => rfl)).imp (fun ⟨h1, h2⟩ => ⟨rfl, rfl, h1, h2⟩) id
    | exact Or.inr (RState.xPut_bind_other h (fun _ => rfl) rfl)
    | exact (RState.xGet_same h (fun _ => rfl)).imp (fun ⟨h1, h2⟩ => ⟨rfl, rfl, h1, h2⟩) id
    | exact Or.inr (RState.xGet_other h (fun _ => rfl) rfl)
    | exact Or.inr h

/-- A unary write leaves the accepted types alone. -/
theorem RState.getW_putURaw {s : RState} {e : Bool} {sl : Slot} {k k' v W : Handle} (h : (s.putURaw e sl k v).getW k' = some W) : s.getW k' = some W := by
  cases e <;> cases sl <;> simp only [RState.putURaw, RState.getW] at h ⊢ <;>
    first
    | exact h
    | exact RState.xPut_bind_other h (fun _ => rfl) rfl
    | exact RState.xGet_other h (fun _ => rfl) rfl

/-- A unary write leaves the defeq view alone. -/
theorem RState.getB_putURaw (s : RState) (e : Bool) (sl : Slot) (k v : Handle) (e' : Bool)
    (k' : Handle × Handle) : (s.putURaw e sl k v).getB e' k' = s.getB e' k' := by
  cases e <;> cases sl <;> simp only [RState.putURaw, RState.getB, RState.xPut_pair] <;>
    (try rw [RState.xPut_eq]) <;> rfl

/-- A defeq write leaves the unary views alone. -/
theorem RState.getU_putWay (s : RState) (e ph : Bool) (k : Handle × Handle) (r : Bool) (e' : Bool)
    (sl' : Slot) (k' : Handle) : (s.putWay e ph k r).getU e' sl' k' = s.getU e' sl' k' := by
  rw [(RState.putWay_only s e ph k r).getU]

theorem RState.getU_putBRaw (s : RState) (e : Bool) (k : Handle × Handle) (r : Bool) (e' : Bool)
    (sl' : Slot) (k' : Handle) : (s.putBRaw e k r).getU e' sl' k' = s.getU e' sl' k' := RState.getU_putWay ..

theorem Way.atG?_some {o : Option Way} {e : Bool} {g : Nat} {k : Handle × Handle} {r : Bool}
    (h : Way.atG? o e g k = some r) :
    ∃ l, o = some l ∧ l.key = k ∧ l.eager = e ∧ l.gen = g ∧ l.r = r := by
  cases o with
  | none => cases h
  | some l =>
    change (if (l.key == k && l.eager == e && l.gen == g) = true then some l.r else none) = some r at h
    by_cases hc : (l.key == k && l.eager == e && l.gen == g) = true
    · rw [if_pos hc] at h
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨h1, h2⟩, h3⟩ := hc
      exact ⟨l, rfl, h1, h2, h3, rfl⟩
    · rw [if_neg hc] at h
      cases h

/-- A lasting answer of one way. -/
theorem Way.at?_some {o : Option Way} {e : Bool} {k : Handle × Handle} {r : Bool} (h : Way.at? o e k = some r) :
    k ≠ markKey ∧ ∃ l, o = some l ∧ l.key = k ∧ l.eager = e ∧ l.gen = 0 ∧ l.r = r := by
  unfold Way.at? at h
  split at h
  · cases h
  · rename_i hk; exact ⟨hk, Way.atG?_some h⟩

/-- A mark answers nothing. -/
theorem Way.at?_mark (n : Nat) (e : Bool) (k : Handle × Handle) : Way.at? (some (Way.mark n)) e k = none := by
  cases h : Way.at? (some (Way.mark n)) e k with
  | none => rfl
  | some r => obtain ⟨h1, l, h2, h3, -⟩ := Way.at?_some h; cases h2; exact absurd h3.symm h1

/-- **What stands lasting in the pairs' table**: in a way of a set, or in the second home. -/
def _root_.ConLecheX86.Model.RState.Lasting (s : RState) (e : Bool) (k : Handle × Handle) (r : Bool) : Prop :=
  (∃ i old, s.wayAt e i old k = some r) ∨ s.pair2[((k, pairTag e false) : PairKey)]? = some r

theorem pairTag_inj {e e' p p' : Bool} (h : pairTag e p = pairTag e' p') : e = e' ∧ p = p' := by
  cases e <;> cases e' <;> cases p <;> cases p' <;> first | exact ⟨rfl, rfl⟩ | exact absurd h (by decide)

/-- The second home after a put holds the new pair and old ones. -/
theorem RState.get_put2 {s : RState} {k k' : PairKey} {r r' : Bool} (h : (s.put2 k r).pair2[k']? = some r') : (k = k' ∧ r = r') ∨ s.pair2[k']? = some r' := by
  have hs : ∀ {x : Bool}, s.second[k']? = some x → s.pair2[k']? = some x := by
    intro x hx
    unfold RState.second at hx
    split at hx
    · exact hx
    · rw [Std.HashMap.getElem?_empty] at hx; cases hx
  unfold RState.put2 at h
  dsimp only at h
  rw [Std.HashMap.getElem?_insert] at h
  split at h
  · rename_i hk; cases h; exact .inl ⟨eq_of_beq hk, rfl⟩
  · exact .inr (hs h)

theorem RState.pair_put2 (s : RState) (k : PairKey) (r : Bool) : (s.put2 k r).pair = s.pair := rfl
theorem RState.wayAt_put2 (s : RState) (k : PairKey) (r : Bool) : (s.put2 k r).wayAt = s.wayAt := by
  funext e i old k'; unfold RState.wayAt; rw [RState.pair_put2]

/-- A put into the second home. -/
theorem RState.lasting_put2 {s : RState} {k : PairKey} {r : Bool} {e' : Bool} {k' : Handle × Handle} {r' : Bool} (h : (s.put2 k r).Lasting e' k' r') :
    (k = (k', pairTag e' false) ∧ r = r') ∨ s.Lasting e' k' r' := by
  unfold RState.Lasting at h ⊢
  rw [RState.wayAt_put2] at h
  rcases h with h | h
  · exact .inr (.inl h)
  · exact (RState.get_put2 h).imp_right .inr

/-- A set written: its two ways, or what stood before. -/
theorem RState.lasting_set {s : RState} {i : Nat} {w₀ w₁ : Option Way} {e' : Bool} {k' : Handle × Handle} {r' : Bool}
    (h : ({ s with pair := s.pair.insert i (w₀, w₁) } : RState).Lasting e' k' r') : Way.at? w₀ e' k' = some r' ∨ Way.at? w₁ e' k' = some r' ∨ s.Lasting e' k' r' := by
  rcases h with ⟨j, old, h⟩ | h
  · unfold RState.wayAt at h
    dsimp only at h
    rw [Std.HashMap.getElem?_insert] at h
    by_cases hi : (i == j) = true
    · rw [if_pos hi] at h
      cases old
      · exact .inl h
      · exact .inr (.inl h)
    · rw [if_neg hi] at h
      exact .inr (.inr (.inl ⟨j, old, h⟩))
  · exact .inr (.inr (.inr h))

/-- A way of a set stands. -/
theorem RState.lasting_way {s : RState} {i : Nat} {w₀ w₁ : Option Way} (hs : s.pair[i]? = some (w₀, w₁)) (old : Bool) {e : Bool} {k : Handle × Handle} {r : Bool}
    (h : Way.at? (if old then w₁ else w₀) e k = some r) : s.Lasting e k r := .inl ⟨i, old, by unfold RState.wayAt; rw [hs]; exact h⟩

/-- The older way put aside: what stands lasting then stood before. -/
theorem RState.lasting_aside {s : RState} {i : Nat} {w₀ : Option Way} {w : Way} (hw : s.pair[i]? = some (w₀, some w))
    {e' : Bool} {k' : Handle × Handle} {r' : Bool} (h : (s.aside w).Lasting e' k' r') : s.Lasting e' k' r' := by
  unfold RState.aside at h
  split at h
  · exact h
  rename_i hm
  have hmk : w.key ≠ markKey := by simpa using hm
  rcases RState.lasting_put2 h with ⟨hk, rfl⟩ | h
  · have h1 : w.key = k' := congrArg Prod.fst hk
    obtain ⟨h2, h3⟩ := pairTag_inj (congrArg Prod.snd hk)
    have hg : w.gen = 0 := by simpa using h3
    refine RState.lasting_way hw true ?_
    show Way.at? (some w) e' k' = some w.r
    unfold Way.at? Way.atG?
    rw [if_neg (by rw [← h1]; exact hmk)]
    simp [h1, h2, hg]
  · exact h

/-- **What stands lasting after a write**: the written pair (if it is a lasting one), or what stood before. -/
theorem RState.lasting_putWay {s : RState} {e e' ph : Bool} {k k' : Handle × Handle} {r r' : Bool} (h : (s.putWay e ph k r).Lasting e' k' r') :
    (ph = false ∧ e = e' ∧ k = k' ∧ r = r') ∨ s.Lasting e' k' r' := by
  have hnew : ∀ {n : Nat}, Way.at? (some ⟨k, e, r, if ph then s.pnum + 1 else 0, n⟩) e' k' = some r' → ph = false ∧ e = e' ∧ k = k' ∧ r = r' := by
    intro n hn
    obtain ⟨-, l, hl, h1, h2, h3, h4⟩ := Way.at?_some hn
    cases hl
    refine ⟨?_, h2, h1, h4⟩
    cases ph
    · rfl
    · exact absurd h3 (Nat.succ_ne_zero _)
  unfold RState.putWay at h
  dsimp only at h
  split at h
  · rename_i w₀ w₁ hw
    split at h
    · split at h
      · unfold RState.putTight at h
        rcases RState.lasting_set h with h | h | h
        · exact .inl (hnew h)
        · split at h
          · rw [Way.at?_mark] at h; cases h
          · exact .inr (RState.lasting_way hw false h)
        · exact .inr h
      · unfold RState.putOver at h
        dsimp only at h
        rcases RState.lasting_set h with h | h | h
        · exact .inr (RState.lasting_way hw false h)
        · rw [Way.at?_mark] at h; cases h
        · rcases RState.lasting_put2 h with ⟨hk, rfl⟩ | h
          · obtain ⟨h2, h3⟩ := pairTag_inj (congrArg Prod.snd hk)
            exact .inl ⟨h3, h2, congrArg Prod.fst hk, rfl⟩
          · exact .inr (RState.lasting_aside hw h)
    · rcases RState.lasting_set h with h | h | h
      · exact .inl (hnew h)
      · exact .inr (RState.lasting_way hw false h)
      · exact .inr h
  · rename_i w₀ hw
    rcases RState.lasting_set h with h | h | h
    · exact .inl (hnew h)
    · exact .inr (RState.lasting_way hw false h)
    · exact .inr h
  · rcases RState.lasting_set h with h | h | h
    · exact .inl (hnew h)
    · cases (Way.at?_some h).2.choose_spec.1
    · exact .inr h

/-- What the probe of a key's set finds stands there. -/
theorem RState.lasting_getB {s : RState} {e : Bool} {k : Handle × Handle} {r : Bool} (h : s.getB e k = some r) : s.Lasting e k r := by
  unfold RState.getB at h
  split at h
  · rename_i w₀ w₁ hw
    cases h0 : Way.at? w₀ e k with
    | some x => rw [h0] at h; cases h; exact RState.lasting_way hw false h0
    | none => rw [h0, Option.none_or] at h; exact RState.lasting_way hw true h
  · cases h

/-- A lasting pair of the second home stands. -/
theorem RState.lasting_two {s : RState} {e : Bool} {k : Handle × Handle} {r : Bool} (h : s.pair2[((k, pairTag e false) : PairKey)]? = some r) : s.Lasting e k r := Or.inr h

/-- What the look into the second home finds stands there. -/
theorem RState.getF_some {s : RState} {e ph : Bool} {k : Handle × Handle} {r : Bool} (h : s.getF e ph k = some r) :
    s.pair2At = s.pnum ∧ s.pair2[((k, pairTag e ph) : PairKey)]? = some r := by
  unfold RState.getF at h
  split at h
  · unfold RState.second at h
    split at h
    · rename_i he; exact ⟨he, h⟩
    · rw [Std.HashMap.getElem?_empty] at h; cases h
  · cases h

/-- What the wrapper's two looks find stands there. -/
theorem RState.lasting_look {s : RState} {e : Bool} {k : Handle × Handle} {r : Bool} (h : (((s.memos e).defeq).get? k).or (s.getF e false k) = some r) : s.Lasting e k r := by
  change (s.getB e k).or (s.getF e false k) = some r at h
  cases h0 : s.getB e k with
  | some x => rw [h0, Option.some_or] at h; cases h; exact RState.lasting_getB h0
  | none => rw [h0, Option.none_or] at h; exact RState.lasting_two (RState.getF_some h).2

/-! ## The invariant at a tower write -/

/-- **`KOK` at a state that differs only in the four tower tables**: the other fields are unchanged,
so only the two memo sets need backing. -/
theorem KOK.tables {s s' : RState} (h : KOK P env fe s)
    (hs : s' = { s with t1 := s'.t1, t2 := s'.t2, xrec := s'.xrec, xrec2 := s'.xrec2, pair := s'.pair })
    (hp : MemoSetOK P false env s.store s'.plain) (he : MemoSetOK P true env s.store s'.eagerM) :
    KOK P env fe s' := by
  rw [hs] at hp he ⊢
  exact { h with plain := hp, eagerM := he }

/-- `KOK` at a state that differs only in the pairs' table. -/
theorem KOK.pairTables {s s' : RState} (h : KOK P env fe s) (hs : PairOnly s s')
    (hp : MemoSetOK P false env s.store s'.plain) (he : MemoSetOK P true env s.store s'.eagerM) : KOK P env fe s' := by
  unfold PairOnly at hs
  rw [hs] at hp he ⊢
  exact { h with plain := hp, eagerM := he }

/-- **The pairs' part of a memo set** from what stands lasting in the table. -/
theorem MemoSetOK.lasting {s : RState} {e : Bool} (h : MemoSetOK P e env s.store (s.memos e)) {a b : Handle} {r : Bool} (hl : s.Lasting e (a, b) r) (G : List Handle) :
    BEntryOK P (isDefEqCore .verified e env) (UnitAns (ConLecheX86.Model.ResT P) env e s.store) (s.store.withCtx G) a b r := by
  rcases hl with ⟨i, old, hw⟩ | h2
  · exact h.ways (i, old) a b r hw G
  · exact h.defeq2 a b r h2 G

/-! ### An answer found with some variables open is right whatever is open (`keptU`, `keptB`) -/

theorem uEntry_every {st : Store} (hwf : st.WF) (henv : EnvWF env) {sl : Slot} {eager : Bool} {k v : Handle} {a b : Expr}
    (hk : st.decodeE k = some a) (hv : st.decodeE v = some b) (hr : ConLecheX86.Model.ResT P a) {d : Nat} (hw : Expr.WScoped d a)
    (hop : ∀ d, Expr.wscopedB d a = true → sl.op eager env d a = .ok b) (G : List Handle) : UEntryOK P (sl.op eager env) (st.withCtx G) k v := by
  obtain ⟨a', b', h1, h2, h3, h4⟩ := keptU (G := st.ctx) hwf henv sl hk hv hw (hop d hw.to_wscopedB) G
  exact ⟨a', b', h1, h2, h3 P hr, h4⟩

theorem uEntryV_every {st : Store} (hwf : st.WF) (henv : EnvWF env) {sl : Slot} {eager : Bool} {k v : Handle} {a b : Expr}
    (hk : st.decodeE k = some a) (hv : st.decodeE v = some b) {d : Nat} (hw : Expr.WScoped d a)
    (hop : ∀ d, Expr.wscopedB d a = true → sl.op eager env d a = .ok b) (G : List Handle) : UEntryOKV env (sl.op eager env) (st.withCtx G) k v := by
  obtain ⟨a', b', h1, h2, -, h4⟩ := keptU (G := st.ctx) hwf henv sl hk hv hw (hop d hw.to_wscopedB) G
  exact ⟨a', b', h1, h2, h4⟩

/-- **What a put under the pair `(i, j)` brings**: the comparison's answer, or for one node twice the unit-like test's, whose witnesses resolve if the type does. -/
@[expose] def PairPut (P env : Env) (eager : Bool) (st : Store) (i j : Handle) (a b : Expr) (r : Bool) : Prop :=
  PairSays (isDefEqCore .verified eager env) (UnitAns (fun E => ConLecheX86.Model.ResT P a → ConLecheX86.Model.ResT P E) env eager st) i j a b r

/-- What a put brings with the variables that are open now holds whatever variables are open. -/
theorem PairPut.every {st : Store} (hwf : st.WF) (henv : EnvWF env) {eager : Bool} {i j : Handle} {a b : Expr} {r : Bool}
    (hi : st.decodeE i = some a) (hj : st.decodeE j = some b) {d : Nat} (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b)
    (hop : PairPut P env eager st i j a b r) (G : List Handle) :
    ∃ a' b', (st.withCtx G).decodeE i = some a' ∧ (st.withCtx G).decodeE j = some b' ∧
      (ConLecheX86.Model.ResT P a → ConLecheX86.Model.ResT P a') ∧ (ConLecheX86.Model.ResT P b → ConLecheX86.Model.ResT P b') ∧
      PairSays (isDefEqCore .verified eager env) (UnitAns (fun E => ConLecheX86.Model.ResT P a → ConLecheX86.Model.ResT P E) env eager st) i j a' b' r := by
  by_cases hij : i = j
  · subst hij
    obtain rfl := Option.some.inj (hi.symm.trans hj)
    obtain ⟨a', ha'⟩ := decodeE_some (G := st.ctx) hwf hi G
    exact ⟨a', a', ha', ha', fun h => resT_ren (G := st.ctx) hwf hi ha' h, fun h => resT_ren (G := st.ctx) hwf hi ha' h,
      fun h => absurd rfl h, fun _ => (hop.2 rfl).names henv hwf (G := st.ctx) hi ha' hwa⟩
  · obtain ⟨a', b', h1, h2, h3, h4, h5⟩ := keptB (G := st.ctx) hwf henv hi hj hwa hwb (hop.1 hij d hwa.to_wscopedB hwb.to_wscopedB) G
    exact ⟨a', b', h1, h2, h3 P, h4 P, fun _ => h5, fun h => absurd h hij⟩

theorem bEntry_every {st : Store} (hwf : st.WF) (henv : EnvWF env) {eager : Bool} {i j : Handle} {a b : Expr} {r : Bool}
    (hi : st.decodeE i = some a) (hj : st.decodeE j = some b) (hra : ConLecheX86.Model.ResT P a) (hrb : ConLecheX86.Model.ResT P b)
    {d : Nat} (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b) (hop : PairPut P env eager st i j a b r) (G : List Handle) :
    BEntryOK P (isDefEqCore .verified eager env) (UnitAns (ConLecheX86.Model.ResT P) env eager st) (st.withCtx G) i j r := by
  obtain ⟨a', b', h1, h2, h3, h4, h5⟩ := hop.every hwf henv hi hj hwa hwb G
  exact ⟨a', b', h1, h2, h3 hra, h4 hrb, h5.1, fun h => (h5.2 h).mono fun _ hE => hE hra⟩

theorem bEntryV_every {st : Store} (hwf : st.WF) (henv : EnvWF env) {eager : Bool} {i j : Handle} {a b : Expr} {r : Bool}
    (hi : st.decodeE i = some a) (hj : st.decodeE j = some b) {d : Nat} (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b)
    (hop : PairPut P env eager st i j a b r) (G : List Handle) :
    BEntryOKV (isDefEqCore .verified eager env) (UnitAns (fun _ => True) env eager st) (st.withCtx G) i j r := by
  obtain ⟨a', b', h1, h2, -, -, h5⟩ := hop.every hwf henv hi hj hwa hwb G
  exact ⟨a', b', h1, h2, h5.1, fun h => (h5.2 h).mono fun _ _ => trivial⟩

/-- **A unary write of a backed entry keeps both memo sets backed.** -/
theorem MemoSetOK.putURaw {s : RState} (hms : ∀ e', MemoSetOK P e' env s.store (s.memos e'))
    {e : Bool} {sl : Slot} {k v : Handle} (hkv : ∀ G, UEntryOK P (sl.op e env) (s.store.withCtx G) k v)
    (hc : sl = .whnf → e = false → ∀ G E, (s.store.withCtx G).decodeE k = some E → Counted (ConLecheX86.Model.ResT P) env false s.store E) (e' : Bool) :
    MemoSetOK P e' env s.store ((s.putURaw e sl k v).memos e') := by
  refine ⟨fun sl' k' v' h' => ?_, fun a b r h' => ?_, fun he k' v' h' => ?_, fun k' W h' => ?_, fun i a b r h' => (hms e').ways i a b r ?_, fun a b r h' => (hms e').defeq2 a b r ?_⟩
  rotate_left 4
  · have h'' : (s.putURaw e sl k v).wayAt e' i.1 i.2 (a, b) = some r := h'
    unfold RState.wayAt at h''
    rw [RState.pair_putURaw] at h''
    exact h''
  · have h'' : (s.putURaw e sl k v).pair2[((((a, b) : Handle × Handle), pairTag e' false) : PairKey)]? = some r := h'
    rw [RState.pair2_putURaw] at h''
    exact h''
  · rw [RState.memos_get?] at h'
    rcases RState.getU_putURaw h' with ⟨rfl, rfl, rfl, rfl⟩ | h'
    · exact hkv
    · exact (hms e').slot sl' k' v' (by rw [RState.memos_get?]; exact h')
  · have h'' : (s.putURaw e sl k v).getB e' (a, b) = some r := h'
    rw [RState.getB_putURaw] at h''
    exact (hms e').defeq a b r h''
  · rw [RState.memos_get?] at h'
    rcases RState.getU_putURaw h' with ⟨rfl, rfl, rfl, rfl⟩ | h'
    · exact hc rfl he
    · exact (hms e').rounds he k' v' (by rw [RState.memos_get?]; exact h')
  · refine (hms e').want k' W ?_
    cases e' with
    | true => exact nomatch (show (none : Option Handle) = some W from h')
    | false => exact RState.getW_putURaw (show (s.putURaw e sl k v).getW k' = some W from h')

theorem MemoSetOK.xPutW {s : RState} (hms : ∀ e', MemoSetOK P e' env s.store (s.memos e')) (q : Bool) {k v : Handle} (hkv : ∀ G, UEntryOK P (Slot.whnf.op false env) (s.store.withCtx G) k v)
    (hc : ∀ G E, (s.store.withCtx G).decodeE k = some E → Counted (ConLecheX86.Model.ResT P) env false s.store E) (e' : Bool) :
    MemoSetOK P e' env s.store ((s.xPutW q k fun x => { x with whnfP := some v }).memos e') := by
  refine ⟨fun sl' k' v' h' => ?_, fun a b r h' => ?_, fun he k' v' h' => ?_, fun k' W h' => ?_, fun i a b r h' => (hms e').ways i a b r ?_, fun a b r h' => (hms e').defeq2 a b r ?_⟩
  rotate_left 4
  · have h'' : (s.xPutW q k fun x => { x with whnfP := some v }).wayAt e' i.1 i.2 (a, b) = some r := h'
    rw [RState.xPutW_eq] at h''
    exact h''
  · have h'' : (s.xPutW q k fun x => { x with whnfP := some v }).pair2[((((a, b) : Handle × Handle), pairTag e' false) : PairKey)]? = some r := h'
    rw [RState.xPutW_eq] at h''
    exact h''
  · rw [RState.memos_get?] at h'
    rcases RState.getU_xPutW h' with ⟨rfl, rfl, rfl, rfl⟩ | h'
    · exact hkv
    · exact (hms e').slot sl' k' v' (by rw [RState.memos_get?]; exact h')
  · refine (hms e').defeq a b r ?_
    have h'' : (s.xPutW q k fun x => { x with whnfP := some v }).getB e' (a, b) = some r := h'
    rw [RState.xPutW_eq] at h''
    exact h''
  · rw [RState.memos_get?] at h'
    rcases RState.getU_xPutW h' with ⟨-, -, rfl, rfl⟩ | h'
    · exact hc
    · exact (hms e').rounds he k' v' (by rw [RState.memos_get?]; exact h')
  · refine (hms e').want k' W ?_
    cases e' with
    | true => exact nomatch (show (none : Option Handle) = some W from h')
    | false => exact RState.getW_xPutW (f := fun x => { x with whnfP := some v }) (fun _ => rfl) (show (s.xPutW q k fun x => { x with whnfP := some v }).getW k' = some W from h')

theorem MemoSetOK.mark {s : RState} (hms : ∀ e', MemoSetOK P e' env s.store (s.memos e')) (m : Nat) (pe : Handle) (e' : Bool) :
    MemoSetOK P e' env s.store ((s.xPut pe fun x => { x with seen := m }).memos e') := by
  refine ⟨fun sl' k' v' h' => ?_, fun a b r h' => ?_, fun he k' v' h' => ?_, fun k' W h' => ?_, fun i a b r h' => (hms e').ways i a b r ?_, fun a b r h' => (hms e').defeq2 a b r ?_⟩
  rotate_left 4
  · have h'' : (s.xPut pe fun x => { x with seen := m }).wayAt e' i.1 i.2 (a, b) = some r := h'
    rw [RState.xPut_eq] at h''
    exact h''
  · have h'' : (s.xPut pe fun x => { x with seen := m }).pair2[((((a, b) : Handle × Handle), pairTag e' false) : PairKey)]? = some r := h'
    rw [RState.xPut_eq] at h''
    exact h''
  · rw [RState.memos_get?] at h'
    exact (hms e').slot sl' k' v' (by rw [RState.memos_get?]; exact RState.getU_mark h')
  · refine (hms e').defeq a b r ?_
    have h'' : (s.xPut pe fun x => { x with seen := m }).getB e' (a, b) = some r := h'
    rw [RState.xPut_eq] at h''
    exact h''
  · rw [RState.memos_get?] at h'
    exact (hms e').rounds he k' v' (by rw [RState.memos_get?]; exact RState.getU_mark h')
  · refine (hms e').want k' W ?_
    cases e' with
    | true => exact nomatch (show (none : Option Handle) = some W from h')
    | false => exact (congrFun (RState.getW_xPut s pe (f := fun x => { x with seen := m }) fun _ => rfl) k').symm.trans (show (s.xPut pe fun x => { x with seen := m }).getW k' = some W from h')

/-- **A write of the pairs' table keeps both memo sets backed**, given that a lasting new pair is backed. -/
theorem MemoSetOK.putWay {s : RState} (hms : ∀ e', MemoSetOK P e' env s.store (s.memos e'))
    {e ph : Bool} {a b : Handle} {r : Bool}
    (hab : ph = false → ∀ G, BEntryOK P (isDefEqCore .verified e env) (UnitAns (ConLecheX86.Model.ResT P) env e s.store) (s.store.withCtx G) a b r) (e' : Bool) :
    MemoSetOK P e' env s.store ((s.putWay e ph (a, b) r).memos e') := by
  have hl : ∀ {a' b' : Handle} {r' : Bool}, (s.putWay e ph (a, b) r).Lasting e' (a', b') r' → ∀ G,
      BEntryOK P (isDefEqCore .verified e' env) (UnitAns (ConLecheX86.Model.ResT P) env e' s.store) (s.store.withCtx G) a' b' r' := by
    intro a' b' r' h G
    rcases RState.lasting_putWay h with ⟨h0, rfl, hk, rfl⟩ | h
    · cases hk; exact hab h0 G
    · exact (hms e').lasting h G
  have ho := RState.putWay_only s e ph (a, b) r
  refine ⟨fun sl' k' v' h' => ?_, fun a' b' r' h' => hl (RState.lasting_getB h'), fun he k' v' h' => ?_, fun k' W h' => (hms e').want k' W ?_,
    fun i a' b' r' h' => hl (.inl ⟨i.1, i.2, h'⟩), fun a' b' r' h' => hl (.inr h')⟩
  · rw [RState.memos_get?, ho.getU] at h'
    exact (hms e').slot sl' k' v' (by rw [RState.memos_get?]; exact h')
  · rw [RState.memos_get?, ho.getU] at h'
    exact (hms e').rounds he k' v' (by rw [RState.memos_get?]; exact h')
  · have h'' : (if e' = true then none else (s.putWay e ph (a, b) r).getW k') = some W := h'
    rw [ho.getW] at h''
    exact h''

/-- **A defeq write of a backed entry keeps both memo sets backed.** -/
theorem MemoSetOK.putBRaw {s : RState} (hms : ∀ e', MemoSetOK P e' env s.store (s.memos e'))
    {e : Bool} {a b : Handle} {r : Bool}
    (hab : ∀ G, BEntryOK P (isDefEqCore .verified e env) (UnitAns (ConLecheX86.Model.ResT P) env e s.store) (s.store.withCtx G) a b r) (e' : Bool) :
    MemoSetOK P e' env s.store ((s.putBRaw e (a, b) r).memos e') := MemoSetOK.putWay hms (fun _ => hab) e'

/-- A phase write keeps both memo sets backed: they read the lasting entries only. -/
theorem MemoSetOK.putPRaw {s : RState} (hms : ∀ e', MemoSetOK P e' env s.store (s.memos e'))
    (e : Bool) (k : Handle × Handle) (r : Bool) (e' : Bool) :
    MemoSetOK P e' env s.store ((s.putPRaw e k r).memos e') := MemoSetOK.putWay (ph := true) hms (fun h => Bool.noConfusion h) e'

/-! ### The accepted types -/

/-- The write of an accepted type leaves the answers of every slot alone. -/
theorem RState.getU_putWRaw {s : RState} {e' : Bool} {sl' : Slot} {k k' W v' : Handle} (h : (s.putWRaw k W).getU e' sl' k' = some v') : s.getU e' sl' k' = some v' := by
  cases e' <;> cases sl' <;> simp only [RState.putWRaw, RState.getU, RState.xPut_t1, RState.xPut_t2] at h ⊢ <;>
    first
    | exact h
    | exact RState.xPut_bind_other h (fun _ => rfl) rfl
    | exact RState.xGet_other h (fun _ => rfl) rfl

/-- **The write of an accepted type or a head form keeps both memo sets backed.** -/
theorem MemoSetOK.putWRaw {s : RState} (hms : ∀ e', MemoSetOK P e' env s.store (s.memos e')) {k W : Handle}
    (hkW : ∀ G, BesideOK P env false (s.store.withCtx G) k W) (e' : Bool) : MemoSetOK P e' env s.store ((s.putWRaw k W).memos e') := by
  refine ⟨fun sl' k' v' h' => ?_, fun a b r h' => ?_, fun he k' v' h' => ?_, fun k' W' h' => ?_, fun i a b r h' => (hms e').ways i a b r ?_, fun a b r h' => (hms e').defeq2 a b r ?_⟩
  rotate_left 4
  · have h'' : (s.putWRaw k W).wayAt e' i.1 i.2 (a, b) = some r := h'
    unfold RState.putWRaw at h''
    rw [RState.xPut_eq] at h''
    exact h''
  · have h'' : (s.putWRaw k W).pair2[((((a, b) : Handle × Handle), pairTag e' false) : PairKey)]? = some r := h'
    unfold RState.putWRaw at h''
    rw [RState.xPut_eq] at h''
    exact h''
  · rw [RState.memos_get?] at h'
    exact (hms e').slot sl' k' v' (by rw [RState.memos_get?]; exact RState.getU_putWRaw h')
  · refine (hms e').defeq a b r ?_
    have h'' : (s.putWRaw k W).getB e' (a, b) = some r := h'
    unfold RState.putWRaw at h''
    rw [RState.xPut_eq] at h''
    exact h''
  · rw [RState.memos_get?] at h'
    exact (hms e').rounds he k' v' (by rw [RState.memos_get?]; exact RState.getU_putWRaw h')
  · cases e' with
    | true => exact nomatch (show (none : Option Handle) = some W' from h')
    | false =>
      rcases RState.xGet_same (p := fun x => x.want) (v := W) (show (s.xPut k fun x => { x with want := some W }).xGet k' (fun x => x.want) = some W' from h')
        (fun _ => rfl) with ⟨rfl, rfl⟩ | h0
      · exact hkW
      · exact (hms false).want k' W' h0

/-- **An accepted type, found with some variables open, is right whatever is open.** -/
theorem wantEntry_every {st : Store} (hwf : st.WF) (henv : EnvWF env) {eager : Bool} {k W : Handle} {a w v : Expr}
    (hk : st.decodeE k = some a) (hW : st.decodeE W = some w) (hra : ConLecheX86.Model.ResT P a) (hrw : ConLecheX86.Model.ResT P w)
    (hrv : ConLecheX86.Model.ResT P v) {d : Nat} (hwa : Expr.WScoped d a) (hww : Expr.WScoped d w)
    (hi : inferTypeCore .verified eager env d a = .ok v) (he : isDefEqCore .verified eager env d v w = .ok true) (G : List Handle) :
    WantEntryOK P env eager (st.withCtx G) k W := by
  have hwv : Expr.WScoped d v := inferTypeCore_WScoped henv hi hwa
  obtain ⟨n, hn, rfl⟩ := decodeE_names hwf (G := st.ctx) hk
  obtain ⟨m, hm, rfl⟩ := decodeE_names hwf (G := st.ctx) hW
  have t0 : ∃ t, v = Names.ren (phi st.ctx) t := by
    obtain ⟨x, -, e1, -⟩ := slot_two_op (eager := eager) henv .infer (fun _ _ => phi_inj st.ctx) (fun _ _ => phi_inj st.ctx) hwa hwa
    rw [show Slot.infer.op eager env d (Names.ren (phi st.ctx) n) = .ok v from hi] at e1
    cases x with
    | error err => exact nomatch e1
    | ok t => exact ⟨t, Except.ok.inj e1⟩
  obtain ⟨t, rfl⟩ := t0
  refine ⟨Names.ren (phi G) n, Names.ren (phi G) m, Names.ren (phi G) t, by rw [decodeE_ren hwf, hn]; rfl, by rw [decodeE_ren hwf, hm]; rfl,
    (resolves_ren n).trans ((resolves_ren n).symm.trans hra), (resolves_ren m).trans ((resolves_ren m).symm.trans hrw),
    (resolves_ren t).trans ((resolves_ren t).symm.trans hrv), fun d' hd => ?_, fun d' h1 h2 => ?_⟩
  · obtain ⟨x, -, e1, e2⟩ := slot_two_op (eager := eager) henv .infer (fun _ _ => phi_inj st.ctx) (fun _ _ => phi_inj G) hwa (Expr.WScoped.of_wscopedB hd)
    rw [show Slot.infer.op eager env d (Names.ren (phi st.ctx) n) = .ok (Names.ren (phi st.ctx) t) from hi] at e1
    cases x with
    | error err => exact nomatch e1
    | ok t' =>
      obtain rfl : t = t' := Names.ren_injective (phi_inj st.ctx) (Except.ok.inj e1)
      exact e2
  · exact (Names.isDefEqCore_two henv (fun _ _ => phi_inj st.ctx) (fun _ _ => phi_inj G) hwv hww (Expr.WScoped.of_wscopedB h1) (Expr.WScoped.of_wscopedB h2)).symm.trans he

/-- A lambda is a lambda whatever is open. -/
theorem decode_lam_every {st : Store} (hwf : st.WF) {k : Handle} {t b : Expr} (hk : st.decodeE k = some (.lam t b)) (G : List Handle) :
    ∃ t' b', (st.withCtx G).decodeE k = some (.lam t' b') := by
  obtain ⟨n, hn, e⟩ := decodeE_names hwf (G := st.ctx) hk
  cases n with
  | lam t0 b0 => exact ⟨_, _, by rw [decodeE_ren hwf, hn]; rfl⟩
  | _ => simp [Names.ren] at e

/-- **A head form, found with some variables open, is right whatever is open.** -/
theorem headEntry_every {st : Store} (hwf : st.WF) {eager : Bool} {k W : Handle} {f x w : Expr} (hk : st.decodeE k = some (.app f x)) (hW : st.decodeE W = some w)
    (hr : ConLecheX86.Model.ResT P (.app f x)) (hc : (Expr.app f x).hasFvar = false) (hb : (Expr.app f x).looseBVarsBounded 0 = true) (hcw : w.hasFvar = false)
    (h0 : st.lbr W = 0) (h : Head.HeadKept P eager (.app f x) w) (G : List Handle) : HeadEntryOK P eager (st.withCtx G) k W :=
  ⟨f, x, w, decode_closed hwf (G := st.ctx) hk hc G, decode_closed hwf (G := st.ctx) hW hcw G, hr, ⟨hc, hb⟩,
    ⟨hcw, Head.closed_noSat hwf hW h0⟩, h⟩

/-- The R bit gives `Res P` of the key's decode. -/
theorem KOK.res_of_bit {s : RState} (h : KOK P env fe s) {k : Handle} {a : Expr}
    (hb : s.store.resBit k = true) (hk : s.store.decodeE k = some a) : ConLecheX86.Model.ResT P a := by
  obtain ⟨e, he, hr⟩ := h.res k hb
  rw [hk] at he; cases he; exact hr

/-- The unary write without its guard keeps the invariant, given `Res P` of the key. -/
theorem KOK.putURaw {s : RState} (h : KOK P env fe s) {eager : Bool} {sl : Slot} {k v : Handle}
    (hkv : ∀ G, UEntryOK P (sl.op eager env) (s.store.withCtx G) k v)
    (hc : sl = .whnf → eager = false → ∀ G E, (s.store.withCtx G).decodeE k = some E → Counted (ConLecheX86.Model.ResT P) env false s.store E) :
    KOK P env fe (s.putURaw eager sl k v) :=
  KOK.tables h (RState.putURaw_eq s eager sl k v)
    (MemoSetOK.putURaw h.memos hkv hc false) (MemoSetOK.putURaw h.memos hkv hc true)

/-- A larger store keeps what a put asks beside the answer. -/
theorem SlotCount.ext {st st' : Store} (hx : Store.Ext st st') {eager : Bool} {sl : Slot} {a : Expr} (hc : SlotCount P env eager st sl a) :
    SlotCount P env eager st' sl a := fun h1 h2 => (hc h1 h2).ext hx

/-- What a put brings of the count with the variables that are open now holds whatever variables are open. -/
theorem SlotCount.every {st : Store} (hwf : st.WF) (henv : EnvWF env) {eager : Bool} {sl : Slot} {k : Handle} {a : Expr} (hk : st.decodeE k = some a)
    (hr : ConLecheX86.Model.ResT P a) {d : Nat} (hw : Expr.WScoped d a) (hc : SlotCount P env eager st sl a) :
    sl = .whnf → eager = false → ∀ G E, (st.withCtx G).decodeE k = some E → Counted (ConLecheX86.Model.ResT P) env false st E := fun h1 h2 _ _ hE =>
  ((hc h1 h2).mono fun _ h => h hr).names henv hwf (G := st.ctx) hk hE hw

/-- **The phase-memo write keeps the invariant**: it changes only `loc`, and no clause of
`KOK` reads `loc` (T15's ways are `LOK`'s, design rev 4 section 3), so every clause is the old one. -/
theorem KOK.putLRaw {s : RState} (h : KOK P env fe s) (sid : Nat) (k v : Handle) :
    KOK P env fe (s.putLRaw sid k v) :=
  { h with }

theorem RState.store_putLRaw (s : RState) (sid : Nat) (k v : Handle) :
    (s.putLRaw sid k v).store = s.store := rfl

/-- **The unary put keeps the invariant**: the caller gives the key's and the value's decodes and
the pure run at every depth the key is scoped at; the R bit (the policy) gives `Res P`. A put the bit
refuses with an overlay in use goes to T15, which `KOK` does not read (`KOK.putLRaw`); the
view `fe'` the put is given is any view. -/
theorem KOK.putU {s : RState} (h : KOK P env fe s) (henv : EnvWF env) {fe' : EnvV} {eager : Bool} {sl : Slot} {k v : Handle}
    {a b : Expr} (hk : s.store.decodeE k = some a) (hv : s.store.decodeE v = some b) {d₀ : Nat} (hw : Expr.WScoped d₀ a)
    (hop : ∀ d, Expr.wscopedB d a = true → sl.op eager env d a = .ok b) (hc : SlotCount P env eager s.store sl a := by exact .of_ne (by decide)) :
    KOK P env fe (s.putU fe' eager sl k v) := by
  unfold RState.putU
  split
  · rename_i hb
    exact h.putURaw (uEntry_every h.wf henv hk hv (h.res_of_bit hb hk) hw hop) (hc.every h.wf henv hk (h.res_of_bit hb hk) hw)
  · split
    · exact h.putLRaw _ _ _
    · exact h

theorem RState.store_putU (s : RState) (fe : EnvV) (eager : Bool) (sl : Slot) (k v : Handle) :
    (s.putU fe eager sl k v).store = s.store := by
  unfold RState.putU; split
  · exact RState.store_putURaw ..
  · split
    · exact RState.store_putLRaw ..
    · rfl

theorem KOK.xPutW {s : RState} (h : KOK P env fe s) (henv : EnvWF env) (q : Bool) {k v : Handle} {a b : Expr} (hb : s.store.resBit k = true) (hk : s.store.decodeE k = some a)
    (hv : s.store.decodeE v = some b) {d₀ : Nat} (hw : Expr.WScoped d₀ a) (hop : ∀ d, Expr.wscopedB d a = true → Slot.whnf.op false env d a = .ok b) (hc : SlotCount P env false s.store .whnf a) :
    KOK P env fe (s.xPutW q k fun x => { x with whnfP := some v }) := by
  have hkv := uEntry_every h.wf henv hk hv (h.res_of_bit hb hk) hw hop
  have hcc := hc.every h.wf henv hk (h.res_of_bit hb hk) hw rfl rfl
  refine KOK.tables h ?_ (MemoSetOK.xPutW h.memos q hkv hcc false) (MemoSetOK.xPutW h.memos q hkv hcc true)
  rw [RState.xPutW_eq]

/-- **The defeq put keeps the invariant** (both signs). -/
theorem KOK.putB {s : RState} (h : KOK P env fe s) (henv : EnvWF env) {fe' : EnvV} {eager : Bool} {i j : Handle} {r : Bool}
    {a b : Expr} (hi : s.store.decodeE i = some a) (hj : s.store.decodeE j = some b) {d₀ : Nat} (hwa : Expr.WScoped d₀ a) (hwb : Expr.WScoped d₀ b)
    (hop : PairPut P env eager s.store i j a b r) :
    KOK P env fe (s.putB fe' eager i j r) := by
  unfold RState.putB
  split
  · rename_i hb
    simp only [Bool.and_eq_true] at hb
    have hab := bEntry_every (P := P) h.wf henv hi hj (h.res_of_bit hb.1 hi) (h.res_of_bit hb.2 hj) hwa hwb hop
    exact KOK.pairTables h (RState.putWay_only s eager false (i, j) r)
      (MemoSetOK.putBRaw h.memos hab false) (MemoSetOK.putBRaw h.memos hab true)
  · split
    · exact KOK.pairTables h (RState.putWay_only s eager true (i, j) r)
        (MemoSetOK.putPRaw h.memos eager (i, j) r false) (MemoSetOK.putPRaw h.memos eager (i, j) r true)
    · exact h

theorem RState.store_putB (s : RState) (fe : EnvV) (eager : Bool) (i j : Handle) (r : Bool) :
    (s.putB fe eager i j r).store = s.store := by
  unfold RState.putB; split
  · exact RState.store_putBRaw ..
  · split
    · exact (RState.putWay_only s eager true (i, j) r).store
    · rfl

theorem UEntryOKV.ext {op : Nat → Expr → CheckM Expr} {st st' : Store} (hx : Store.Ext st st')
    {k v : Handle} (h : UEntryOKV env op st k v) : UEntryOKV env op st' k v := by
  obtain ⟨a, b, ha, hb, hop⟩ := h
  exact ⟨a, b, decodeE_ext hx ha, decodeE_ext hx hb, hop⟩

theorem LWayOK.ext {st st' : Store} (hx : Store.Ext st st') {g : Nat} :
    ∀ {w : Option LWay}, LWayOK env st g w → LWayOK env st' g w
  | none, _ => trivial
  | some _, h => fun hg => by
    obtain ⟨sl, e, hs, hu⟩ := h hg
    exact ⟨sl, e, hs, fun G => (hu G).ext (hx.withCtx G)⟩

theorem BEntryOKV.ext {op : Nat → Expr → Expr → CheckM Bool} {un un' : Expr → Bool → Prop} {st st' : Store} (hx : Store.Ext st st')
    (hu : ∀ e r, un e r → un' e r) {a b : Handle} {r : Bool} (h : BEntryOKV op un st a b r) : BEntryOKV op un' st' a b r := by
  obtain ⟨ea, eb, ha, hb, hop⟩ := h
  exact ⟨ea, eb, decodeE_ext hx ha, decodeE_ext hx hb, hop.1, fun h => hu _ _ (hop.2 h)⟩

theorem PWayOK.ext {st st' : Store} (hx : Store.Ext st st') {g : Nat} {bd : Prop} :
    ∀ {w : Option Way}, PWayOK env st g bd w → PWayOK env st' g bd w
  | none, _ => trivial
  | some _, h => ⟨h.1, h.2.1, h.2.2.1, fun hg G => (h.2.2.2 hg G).ext (hx.withCtx G) fun _ _ => UnitAns.ext hx⟩

/-- `LOK` survives a step that leaves `loc`, `lgen` and the pairs' table alone and only grows the store. -/
theorem LOK.of_ext {s s' : RState} (h : LOK P env fe s) (hv : EnvOKV s'.store fe env)
    (hloc : s'.loc = s.loc) (hg : s'.lgen = s.lgen) (hx : Store.Ext s.store s'.store)
    (hpr : s'.pairTab = s.pairTab := by rfl) : LOK P env fe s' := by
  obtain ⟨p1, p2⟩ := Prod.mk.inj hpr
  obtain ⟨p2, p3⟩ := Prod.mk.inj p2
  obtain ⟨p3, p4⟩ := Prod.mk.inj p3
  have hn : s'.pnum = s.pnum := by unfold RState.pnum; rw [hg, p2]
  exact
  ⟨hv, fun i w hw => by rw [hg]; rw [hloc] at hw; exact (h.way0 i w hw).ext hx,
    fun i w hw => by rw [hg]; rw [hloc] at hw; exact (h.way1 i w hw).ext hx,
    fun i w hw => by rw [hg]; rw [hloc] at hw; exact h.stamps i w hw,
    fun ho i w hw => by rw [hg]; rw [hloc] at hw; exact h.boundary ho i w hw,
    fun i w hw => by
      rw [hn]; rw [p1] at hw
      exact ⟨(h.pairs i w hw).1.ext hx, (h.pairs i w hw).2.ext hx⟩,
    by rw [hn, p4]; exact h.at2,
    fun he a b eager r hr => by
      rw [hn, p4] at he; rw [p3] at hr
      obtain ⟨h1, h2⟩ := h.pairs2 he a b eager r hr
      exact ⟨h1, fun G => (h2 G).ext (hx.withCtx G) fun _ _ => UnitAns.ext hx⟩⟩

theorem KOKL.frame {s s' : RState} (h : KOKL P env fe s) (h' : KOK P env fe s')
    (hloc : s'.loc = s.loc) (hg : s'.lgen = s.lgen) (hx : Store.Ext s.store s'.store)
    (hpr : s'.pairTab = s.pairTab := by rfl) : KOKL P env fe s' :=
  { toKOK := h', lok := h.lok.of_ext h'.view hloc hg hx hpr }

theorem LWay.at?_some {o : Option LWay} {sid gen : Nat} {k r : Handle}
    (h : LWay.at? o sid gen k = some r) :
    ∃ l, o = some l ∧ l.key = k ∧ l.sid = sid ∧ l.gen = gen ∧ l.v = r := by
  cases o with
  | none => cases h
  | some l =>
    change (if (l.key == k && l.sid == sid && l.gen == gen) = true then some l.v else none) = some r at h
    by_cases hc : (l.key == k && l.sid == sid && l.gen == gen) = true
    · rw [if_pos hc] at h
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨h1, h2⟩, h3⟩ := hc
      exact ⟨l, rfl, h1, h2, h3, rfl⟩
    · rw [if_neg hc] at h
      cases h

/-- **A T15 hit is backed**: under `LOK`, the phase memo's answer at a kept slot's id is an entry of that
slot at the current environment. -/
theorem LOK.getL {s : RState} (h : LOK P env fe s) {sl : Slot} {eager : Bool}
    (hk : sl.kept eager = true) {k r : Handle} (hg : s.getL (sl.sid eager) k = some r) :
    UEntryOKV env (sl.op eager env) s.store k r := by
  have back : ∀ {o : Option LWay}, LWayOK env s.store s.lgen o →
      LWay.at? o (sl.sid eager) s.lgen k = some r → UEntryOKV env (sl.op eager env) s.store k r := by
    intro o ho hat
    obtain ⟨l, rfl, hkey, hsid, hgen, hv⟩ := LWay.at?_some hat
    obtain ⟨sl', e', hss, hu⟩ := ho hgen
    rw [hsid, sidSlot_sid hk] at hss
    cases hss
    rw [hkey, hv] at hu
    exact hu s.store.ctx
  unfold RState.getL at hg
  split at hg
  · rename_i w₀ w₁ hw
    have hw' : s.loc.get? (locSet s.localLog k (sl.sid eager) s.lgen) = some (w₀, w₁) := by
      rw [Std.HashMap.get?_eq_getElem?]; exact hw
    cases h0 : LWay.at? w₀ (sl.sid eager) s.lgen k with
    | some x =>
      rw [h0] at hg
      cases hg
      exact back (h.way0 _ _ hw') h0
    | none =>
      rw [h0] at hg
      exact back (h.way1 _ _ hw') hg
  · cases hg

/-- **The phase-memo write keeps `LOK`** at a kept slot, given the entry at the current environment, under
an overlay (`hov`, `putU`'s guard: at a boundary view `boundary` forbids a current way). -/
theorem LOK.putLRaw {s : RState} (h : LOK P env fe s) {sl : Slot} {eager : Bool}
    (hk : sl.kept eager = true) (hov : fe.ovl.isEmpty = false) {k v : Handle}
    (hu : ∀ G, UEntryOKV env (sl.op eager env) (s.store.withCtx G) k v) :
    LOK P env fe (s.putLRaw (sl.sid eager) k v) := by
  have hnew : LWayOK env s.store s.lgen (some ⟨k, sl.sid eager, v, s.lgen⟩) :=
    fun _ => ⟨sl, eager, sidSlot_sid hk, hu⟩
  refine ⟨h.view, fun i w hw => ?_, fun i w hw => ?_, fun i w hw => ?_,
    fun ho => absurd hov (by rw [ho]; decide), h.pairs, h.at2, h.pairs2⟩
  · simp only [RState.putLRaw, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hw
    split at hw
    · cases hw; exact hnew
    · exact h.way0 i w (by rw [Std.HashMap.get?_eq_getElem?]; exact hw)
  · simp only [RState.putLRaw, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hw
    split at hw
    · cases hw
      dsimp only
      split
      · rename_i a b hab
        exact h.way0 _ (a, b) (by rw [Std.HashMap.get?_eq_getElem?]; exact hab)
      · trivial
    · exact h.way1 i w (by rw [Std.HashMap.get?_eq_getElem?]; exact hw)
  · simp only [RState.putLRaw, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hw
    split at hw
    · cases hw
      refine ⟨fun l hl => ?_, fun l hl => ?_⟩
      · cases hl; exact Nat.le_refl _
      · dsimp only at hl
        split at hl
        · rename_i a b hab
          exact (h.stamps _ (a, b) (by rw [Std.HashMap.get?_eq_getElem?]; exact hab)).1 l hl
        · cases hl
    · exact h.stamps i w (by rw [Std.HashMap.get?_eq_getElem?]; exact hw)

theorem RState.loc_putURaw (s : RState) (e : Bool) (sl : Slot) (k v : Handle) :
    (s.putURaw e sl k v).loc = s.loc := by
  rw [RState.putURaw_eq]

theorem RState.lgen_putURaw (s : RState) (e : Bool) (sl : Slot) (k v : Handle) :
    (s.putURaw e sl k v).lgen = s.lgen := by
  rw [RState.putURaw_eq]

/-- **A phase hit of the pair table is backed**: under `LOK`, the answer at the present number is the pure
function's at the current environment, whatever variables are open. -/
theorem LOK.getP_at {s : RState} (h : LOK P env fe s) {eager : Bool} {a b : Handle} {r : Bool}
    (hg : s.getP eager (a, b) = some r) (G : List Handle) :
    BEntryOKV (isDefEqCore .verified eager env) (UnitAns (fun _ => True) env eager s.store) (s.store.withCtx G) a b r := by
  have back : ∀ {o : Option Way}, PWayOK env s.store (s.pnum + 1) (fe.ovl = []) o →
      Way.atG? o eager (s.pnum + 1) (a, b) = some r →
      BEntryOKV (isDefEqCore .verified eager env) (UnitAns (fun _ => True) env eager s.store) (s.store.withCtx G) a b r := by
    intro o ho hat
    obtain ⟨l, rfl, hkey, he, hgen, hr⟩ := Way.atG?_some hat
    have hu := ho.2.2.2 hgen
    rw [hkey, he, hr] at hu
    exact hu G
  unfold RState.getP at hg
  cases hs : s.getPS eager (a, b) with
  | some y =>
    rw [hs, Option.some_or] at hg
    cases hg
    unfold RState.getPS at hs
    split at hs
    · rename_i w₀ w₁ hw
      have hw' : s.pair.get? (pairSet s.pairLog (a, b)) = some (w₀, w₁) := by rw [Std.HashMap.get?_eq_getElem?]; exact hw
      cases h0 : Way.atG? w₀ eager (s.pnum + 1) (a, b) with
      | some x => rw [h0] at hs; cases hs; exact back (h.pairs _ _ hw').1 h0
      | none => rw [h0] at hs; exact back (h.pairs _ _ hw').2 hs
    · cases hs
  | none =>
    rw [hs, Option.none_or] at hg
    obtain ⟨h1, h2⟩ := RState.getF_some hg
    exact (h.pairs2 h1 a b eager r h2).2 G

/-- The same with the variables that are open now. -/
theorem LOK.getP {s : RState} (h : LOK P env fe s) {eager : Bool} {a b : Handle} {r : Bool} (hg : s.getP eager (a, b) = some r) :
    BEntryOKV (isDefEqCore .verified eager env) (UnitAns (fun _ => True) env eager s.store) s.store a b r := h.getP_at hg s.store.ctx

/-- A way stays right when the number rises: what was of the old number is of no present one. -/
theorem PWayOK.mono {st : Store} {g g' : Nat} {bd : Prop} (hg : g ≤ g') : ∀ {w : Option Way}, PWayOK env st g bd w → PWayOK env st g' bd w
  | none, _ => trivial
  | some l, h => by
    rcases Nat.lt_or_eq_of_le hg with hlt | rfl
    · have h1 : l.gen < g' := Nat.lt_of_le_of_lt h.1 hlt
      exact ⟨Nat.le_of_lt h1, h.2.1, fun _ => Nat.ne_of_lt h1, fun he => absurd he (Nat.ne_of_lt h1)⟩
    · exact h

/-- What a phase entry of the pairs' table says at its number. -/
@[expose] def PhaseOK (env : Env) (fe : EnvV) (s : RState) (k : Handle × Handle) (eager r : Bool) : Prop :=
  fe.ovl ≠ [] ∧ ∀ G, BEntryOKV (isDefEqCore .verified eager env) (UnitAns (fun _ => True) env eager s.store) (s.store.withCtx G) k.1 k.2 r

/-- **A put into the second home keeps `LOK`**, given that a phase entry is right for the phase. -/
theorem LOK.put2 {s : RState} (h : LOK P env fe s) {k : PairKey} {r : Bool} (hnew : ∀ eager, k.2 = pairTag eager true → PhaseOK env fe s k.1 eager r) :
    LOK P env fe (s.put2 k r) := by
  have hins : ∀ {m : Std.HashMap PairKey Bool}, (∀ (k' : PairKey) (x : Bool), m[k']? = some x → s.second[k']? = some x) → ∀ (a b : Handle) (eager x : Bool),
      (m.insert k r)[(((a, b), pairTag eager true) : PairKey)]? = some x → PhaseOK env fe s (a, b) eager x := by
    intro m hm a b eager x hx
    rw [Std.HashMap.getElem?_insert] at hx
    split at hx
    · rename_i hk
      cases hx
      have hk := eq_of_beq hk
      have := hnew eager (by rw [hk])
      rwa [hk] at this
    · have h1 := hm _ _ hx
      unfold RState.second at h1
      split at h1
      · rename_i he; exact h.pairs2 he a b eager x h1
      · rw [Std.HashMap.getElem?_empty] at h1; cases h1
  exact ⟨h.view, h.way0, h.way1, h.stamps, h.boundary, h.pairs, Nat.le_refl _, fun _ a b eager x hx => hins (fun _ _ hx => hx) a b eager x hx⟩

/-- A set written with ways that are right keeps `LOK`. -/
theorem LOK.set {s : RState} (h : LOK P env fe s) {i : Nat} {w₀ w₁ : Option Way} (h0 : PWayOK env s.store (s.pnum + 1) (fe.ovl = []) w₀)
    (h1 : PWayOK env s.store (s.pnum + 1) (fe.ovl = []) w₁) : LOK P env fe { s with pair := s.pair.insert i (w₀, w₁) } := by
  refine ⟨h.view, h.way0, h.way1, h.stamps, h.boundary, fun j w hw => ?_, h.at2, h.pairs2⟩
  rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hw
  split at hw
  · cases hw; exact ⟨h0, h1⟩
  · exact h.pairs j w (by rw [Std.HashMap.get?_eq_getElem?]; exact hw)

/-- **A write of the pair table keeps `LOK`**, given that a phase entry is right for the phase. -/
theorem LOK.putWay {s : RState} (h : LOK P env fe s) {eager ph : Bool} {k : Handle × Handle} {r : Bool} (hnew : ph = true → PhaseOK env fe s k eager r) :
    LOK P env fe (s.putWay eager ph k r) := by
  have hway : ∀ {n : Nat}, n = s.pnum → PWayOK env s.store (s.pnum + 1) (fe.ovl = []) (some ⟨k, eager, r, if ph then s.pnum + 1 else 0, n⟩) := by
    rintro n rfl
    cases ph
    · exact ⟨Nat.zero_le _, .inl rfl, fun _ => (Nat.succ_ne_zero _).symm, fun hg => absurd hg (Nat.succ_ne_zero _).symm⟩
    · exact ⟨Nat.le_refl _, .inr rfl, fun ho => absurd ho (hnew rfl).1, fun _ => (hnew rfl).2⟩
  have hold : ∀ {i : Nat} {w₀ w₁ : Option Way}, s.pair[i]? = some (w₀, w₁) → PWayOK env s.store (s.pnum + 1) (fe.ovl = []) w₀ ∧ PWayOK env s.store (s.pnum + 1) (fe.ovl = []) w₁ :=
    fun hs => h.pairs _ (_, _) (by rw [Std.HashMap.get?_eq_getElem?]; exact hs)
  unfold RState.putWay
  dsimp only
  split
  · rename_i w₀ w₁ hw
    have hmark : ∀ {st : Store} {n : Nat}, PWayOK env st (s.pnum + 1) (fe.ovl = []) (some (Way.mark n)) :=
      ⟨Nat.zero_le _, .inl rfl, fun _ => (Nat.succ_ne_zero _).symm, fun hg => absurd hg (Nat.succ_ne_zero _).symm⟩
    split
    · rename_i hnum
      obtain ⟨p0, p1⟩ := hold hw
      split
      ·
        unfold RState.putTight
        refine h.set (hway rfl) ?_
        split
        · exact hmark
        · exact p0
      have ha : LOK P env fe (s.aside w₁) ∧ (s.aside w₁).pnum = s.pnum := by
        unfold RState.aside
        split
        · exact ⟨h, rfl⟩
        · refine ⟨h.put2 fun e he => ?_, rfl⟩
          obtain ⟨h1, h2⟩ := pairTag_inj he
          have hg : w₁.gen = s.pnum + 1 := by
            rcases p1.2.1 with h0 | h0
            · rw [h0] at h2; cases h2
            · rw [h0, hnum]
          subst h1
          exact ⟨fun ho => p1.2.2.1 ho hg, p1.2.2.2 hg⟩
      have hst : (s.aside w₁).store = s.store := (RState.aside_only s w₁).store
      have hb := ha.1.put2 (k := (k, pairTag eager ph)) (r := r) fun e he => by
        obtain ⟨h1, h2⟩ := pairTag_inj he
        subst h1
        unfold PhaseOK
        rw [hst]
        exact hnew h2
      have hst2 : ((s.aside w₁).put2 (k, pairTag eager ph) r).store = s.store := (RState.put2_only _ _ _).store.trans hst
      have hn2 : ((s.aside w₁).put2 (k, pairTag eager ph) r).pnum = s.pnum := ha.2
      unfold RState.putOver
      dsimp only
      refine hb.set ?_ ?_
      · rw [hst2, hn2]; exact p0
      · rw [hst2, hn2]; exact hmark
    · exact h.set (hway rfl) (hold hw).1
  · rename_i w₀ hw
    exact h.set (hway rfl) (hold hw).1
  · exact h.set (hway rfl) trivial

/-- **The unary put keeps `KOKL`** at the invariant's own view `fe` (a T15 put at another view could make a
way current at a boundary view, which `boundary` forbids). -/
theorem KOKL.putU {s : RState} (h : KOKL P env fe s) (henv : EnvWF env) {eager : Bool} {sl : Slot}
    {k v : Handle} {a b : Expr} (hk : s.store.decodeE k = some a) (hv : s.store.decodeE v = some b) {d₀ : Nat} (hw : Expr.WScoped d₀ a)
    (hop : ∀ d, Expr.wscopedB d a = true → sl.op eager env d a = .ok b) (hc : SlotCount P env eager s.store sl a := by exact .of_ne (by decide)) :
    KOKL P env fe (s.putU fe eager sl k v) := by
  unfold RState.putU
  split
  · rename_i hb
    exact h.frame (h.toKOK.putURaw (uEntry_every h.wf henv hk hv (h.toKOK.res_of_bit hb hk) hw hop) (hc.every h.wf henv hk (h.toKOK.res_of_bit hb hk) hw))
      (RState.loc_putURaw ..) (RState.lgen_putURaw ..)
      (by rw [RState.store_putURaw]; exact Store.Ext.refl _) (RState.pairTab_putURaw ..)
  · split
    · rename_i _ hc
      simp only [Bool.and_eq_true] at hc
      have hov : fe.ovl.isEmpty = false := by simpa using hc.1
      exact { toKOK := h.toKOK.putLRaw _ _ _, lok := h.lok.putLRaw hc.2 hov (uEntryV_every h.wf henv hk hv hw hop) }
    · exact h

theorem KOKL.xPutW {s : RState} (h : KOKL P env fe s) (henv : EnvWF env) (q : Bool) {k v : Handle} {a b : Expr} (hb : s.store.resBit k = true) (hk : s.store.decodeE k = some a)
    (hv : s.store.decodeE v = some b) {d₀ : Nat} (hw : Expr.WScoped d₀ a) (hop : ∀ d, Expr.wscopedB d a = true → Slot.whnf.op false env d a = .ok b) (hc : SlotCount P env false s.store .whnf a) :
    KOKL P env fe (s.xPutW q k fun x => { x with whnfP := some v }) :=
  h.frame (h.toKOK.xPutW henv q hb hk hv hw hop hc) (by rw [RState.xPutW_eq]) (by rw [RState.xPutW_eq]) (by rw [RState.xPutW_store]; exact Store.Ext.refl _) (RState.xPutW_pairTab ..)

theorem KOKL.putB {s : RState} (h : KOKL P env fe s) (henv : EnvWF env) {eager : Bool} {i j : Handle} {r : Bool}
    {a b : Expr} (hi : s.store.decodeE i = some a) (hj : s.store.decodeE j = some b) {d₀ : Nat} (hwa : Expr.WScoped d₀ a) (hwb : Expr.WScoped d₀ b)
    (hop : PairPut P env eager s.store i j a b r) :
    KOKL P env fe (s.putB fe eager i j r) := by
  refine { toKOK := h.toKOK.putB henv hi hj hwa hwb hop, lok := ?_ }
  unfold RState.putB
  split
  ·
    exact h.lok.putWay fun h0 => Bool.noConfusion h0
  · split
    · rename_i _ hc
      refine h.lok.putWay fun _ => ⟨fun ho => ?_, bEntryV_every h.wf henv hi hj hwa hwb hop⟩
      rw [ho] at hc
      exact absurd hc (by decide)
    · exact h.lok

/-- **The lasting put behind a body**, where both keys' R bits were set before it: the keys resolve, whatever the bits are now. -/
theorem KOKL.putClear {s : RState} (h : KOKL P env fe s) (henv : EnvWF env) {eager : Bool} {i j : Handle} {r : Bool}
    {a b : Expr} (hi : s.store.decodeE i = some a) (hj : s.store.decodeE j = some b) (hra : ConLecheX86.Model.ResT P a) (hrb : ConLecheX86.Model.ResT P b)
    {d₀ : Nat} (hwa : Expr.WScoped d₀ a) (hwb : Expr.WScoped d₀ b) (hop : PairPut P env eager s.store i j a b r) :
    KOKL P env fe (s.putBRaw eager (i, j) r) := by
  have hab := bEntry_every (P := P) h.wf henv hi hj hra hrb hwa hwb hop
  exact { toKOK := KOK.pairTables h.toKOK (RState.putWay_only s eager false (i, j) r) (MemoSetOK.putBRaw h.toKOK.memos hab false) (MemoSetOK.putBRaw h.toKOK.memos hab true)
          lok := h.lok.putWay fun h0 => Bool.noConfusion h0 }

theorem RState.ruleHas_of_get {s : RState} {k : Handle × Handle × Handle} {v : Handle} (h : s.ruleBody.get? k = some v) : s.RuleHas k v := by
  have sp : s.spareGet k = some v → s.RuleHas k v := fun h => .inr (RuleSpare.find_stands h)
  simp only [RState.ruleBody] at h
  generalize ruleSlot s.sideLog k = i at h
  cases hc : s.ruleC[i]? with
  | none => rw [hc] at h; exact sp h
  | some e =>
    obtain ⟨k', b⟩ := e
    rw [hc] at h
    dsimp only at h
    by_cases hk : (k' == k) = true
    · rw [ite_eq_left hk] at h
      cases h
      exact .inl ⟨i, by rw [hc, eq_of_beq hk]⟩
    · rw [ite_eq_right hk] at h
      exact sp h

theorem RState.dropRule_eq (s : RState) (i : Nat) (k : Handle × Handle × Handle) :
    s.dropRule i k = { s with spareC := (s.dropRule i k).spareC, xrec2 := (s.dropRule i k).xrec2, x2Off := (s.dropRule i k).x2Off } := by
  unfold RState.dropRule RState.sleep
  split
  · split
    · rfl
    · split <;> rfl
  · rfl

theorem RState.putRule_eq (s : RState) (k : Handle × Handle × Handle) (v : Handle) :
    s.putRule k v = { s with ruleC := (s.putRule k v).ruleC, spareC := (s.putRule k v).spareC, xrec2 := (s.putRule k v).xrec2, x2Off := (s.putRule k v).x2Off } := by
  unfold RState.putRule; rw [RState.dropRule_eq]

theorem RState.ruleHas_putRule {s : RState} {k k' : Handle × Handle × Handle} {v v' : Handle} (h : (s.putRule k v).RuleHas k' v') :
    (k = k' ∧ v = v') ∨ s.RuleHas k' v' := by
  unfold RState.putRule at h
  generalize ruleSlot s.sideLog k = i at h
  rcases h with ⟨j, h⟩ | ⟨j, h⟩
  · dsimp only at h
    rw [Std.HashMap.getElem?_insert] at h
    by_cases hc : (i == j) = true
    · rw [ite_eq_left hc] at h
      cases h; exact .inl ⟨rfl, rfl⟩
    · rw [ite_eq_right hc] at h
      exact .inr (.inl ⟨j, h⟩)
  · refine .inr ?_
    dsimp only at h
    unfold RState.dropRule RState.sleep at h
    split at h
    · rename_i k₀ v₀ h0
      split at h
      · exact .inr ⟨j, h⟩
      · split at h
        · rename_i t ht
          rcases RuleSpare.keep_stands ht h with e | e
          · cases e; exact .inl ⟨i, h0⟩
          · exact .inr ⟨j, e⟩
        · exact .inr ⟨j, h⟩
    · exact .inr ⟨j, h⟩

theorem RState.xGet_drop {s s' : RState} (hx : s'.xrec = s.xrec) (h2 : s'.xrec2 = s.xrec2 ∨ s'.xrec2 = {}) {k v : Handle} {p : XRec → Option Handle}
    (h : s'.xGet k p = some v) : s.xGet k p = some v := by
  unfold RState.xGet at h ⊢
  rw [hx] at h
  rcases h2 with h2 | h2
  · rw [h2] at h; exact h
  · rw [h2, FormSets.look_empty, Option.bind_none, Option.or_none] at h
    rw [h, Option.some_or]

theorem RState.putRule_xrec2 (s : RState) (k : Handle × Handle × Handle) (v : Handle) : (s.putRule k v).xrec2 = s.xrec2 ∨ (s.putRule k v).xrec2 = {} := by
  show (s.dropRule _ k).xrec2 = _ ∨ (s.dropRule _ k).xrec2 = _
  unfold RState.dropRule RState.sleep
  split
  · split
    · exact .inl rfl
    · split
      · exact .inl rfl
      · exact .inr rfl
  · exact .inl rfl

theorem MemoSetOK.putRule {s : RState} {e : Bool} (h : MemoSetOK P e env s.store (s.memos e)) (k : Handle × Handle × Handle) (v : Handle) :
    MemoSetOK P e env s.store ((s.putRule k v).memos e) := by
  have hx := RState.putRule_xrec2 s k v
  rw [RState.putRule_eq]
  generalize (s.putRule k v).xrec2 = m2 at hx ⊢
  generalize (s.putRule k v).ruleC = rc
  generalize (s.putRule k v).spareC = sc
  generalize (s.putRule k v).x2Off = o
  have hg : ∀ {k v : Handle} {p : XRec → Option Handle}, ({ s with ruleC := rc, spareC := sc, xrec2 := m2, x2Off := o } : RState).xGet k p = some v → s.xGet k p = some v :=
    fun h => RState.xGet_drop (s := s) (s' := { s with ruleC := rc, spareC := sc, xrec2 := m2, x2Off := o }) rfl hx h
  have hu : ∀ {sl : Slot} {k v : Handle}, ((({ s with ruleC := rc, spareC := sc, xrec2 := m2, x2Off := o } : RState).memos e).get sl).get? k = some v → ((s.memos e).get sl).get? k = some v := by
    intro sl k v h
    rw [RState.memos_get?] at h ⊢
    cases e <;> cases sl <;> first | exact h | exact hg h
  exact { slot := fun sl k v hk => h.slot sl k v (hu hk)
          defeq := h.defeq
          rounds := fun he k v hk => h.rounds he k v (hu hk)
          want := fun k W hk => h.want k W (by cases e with | true => exact hk | false => exact hg hk)
          ways := h.ways
          defeq2 := h.defeq2 }

end ConLecheX86.Link
