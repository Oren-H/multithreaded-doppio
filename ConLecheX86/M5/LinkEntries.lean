-- Follows con-agua (https://github.com/leanprover/con-agua, commit 1dece27ea7fc; Apache License 2.0: LICENSES/con-agua-LICENSE) in part.
module

public import ConLecheX86.M5.LinkSpec

@[expose] public section

namespace ConLecheX86.Link.Parse

open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse

namespace Entries

/-! ## `Except` helpers -/

theorem ebind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem emap_eq_ok {ε α β : Type} {x : Except ε α} {f : α → β} {b : β} :
    (f <$> x) = .ok b ↔ ∃ a, x = .ok a ∧ f a = b := by
  cases x <;> simp [Functor.map, Except.map]

theorem epure_eq_ok {ε α : Type} {a b : α} : (pure a : Except ε α) = .ok b ↔ a = b := by
  simp [pure, Except.pure]

theorem epure {ε α : Type} (a : α) : (pure a : Except ε α) = .ok a := rfl

theorem eok_bind {ε α β : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl

theorem eok_map {ε α β : Type} (a : α) (f : α → β) : (f <$> (Except.ok a : Except ε α)) = .ok (f a) :=
  rfl

theorem liftO_eq_ok {α : Type} {o : Option α} {a : α} : liftO o = .ok a ↔ o = some a := by
  cases o <;> simp [liftO]

theorem lk_eq_ok {a : Array Handle} {i : Nat} {h : Handle} : lk a i = .ok h ↔ a[i]? = some h := by
  unfold lk; split <;> simp_all

theorem nextId_eq_ok {a : Array Handle} {i : Nat} {u : Unit} :
    nextId a i = .ok u ↔ i = a.size ∧ i < 2 ^ 32 := by
  unfold nextId
  split
  · rename_i h; exact ⟨fun _ => h, fun _ => rfl⟩
  · rename_i h; exact ⟨fun e => (nomatch e), fun h' => absurd h' h⟩

theorem StateD.name_eq_ok {s : StateD} {i : Nat} {x : Name} : s.name i = .ok x ↔ s.names.get? i = some x := by
  unfold StateD.name; split <;> simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

theorem StateD.level_eq_ok {s : StateD} {i : Nat} {x : Level} :
    s.level i = .ok x ↔ s.levels.get? i = some x := by
  unfold StateD.level; split <;> simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

theorem StateD.expr_eq_ok {s : StateD} {i : Nat} {x : Expr} : s.expr i = .ok x ↔ s.exprs.get? i = some x := by
  unfold StateD.expr; split <;> simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

/-! ## Generic helpers -/

/-- `mapM` in `Option` is monotone in the function. -/
theorem mapM_some_mono {α β : Type} {f g : α → Option β} (hfg : ∀ a b, f a = some b → g a = some b) :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → l.mapM g = some r
  | [], r, h => by simpa using h
  | a :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h ⊢
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    exact ⟨b, hfg a b hb, bs, mapM_some_mono hfg hbs, rfl⟩

/-- A decode that is kept along a growth of the store, as a function. -/
abbrev Mono {κ α : Type} (d₁ d₂ : κ → Option α) : Prop := ∀ h x, d₁ h = some x → d₂ h = some x

theorem tbl_mono {α : Type} {d₁ d₂ : Handle → Option α} {a : Array Handle} {t : IdTable α}
    (hm : Mono d₁ d₂) (ht : TblRel d₁ a t) (hd : AllDec d₁ a) : TblRel d₂ a t ∧ AllDec d₂ a := by
  refine ⟨fun i => ?_, fun h hh => ?_⟩
  · rw [ht i]
    cases hai : a[i]? with
    | none => rfl
    | some h =>
      have hmem : h ∈ a := Array.mem_of_getElem? hai
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (hd h hmem)
      simp [hx, hm h x hx]
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (hd h hh)
    simp [hm h x hx]

theorem tbl_fresh {α : Type} {d : Handle → Option α} {a : Array Handle} {t : IdTable α}
    (ht : TblRel d a t) : t.bound a.size = false := by
  rw [IdTable.bound_eq, ht]; simp

theorem tbl_lookup {α : Type} {d : Handle → Option α} {a : Array Handle} {t : IdTable α}
    (ht : TblRel d a t) (hd : AllDec d a) {i : Nat} {h : Handle} (hai : a[i]? = some h) :
    ∃ x, t.get? i = some x ∧ d h = some x := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (hd h (Array.mem_of_getElem? hai))
  exact ⟨x, by rw [ht i, hai]; simp [hx], hx⟩

theorem tbl_push {α : Type} {d : Handle → Option α} {a : Array Handle} {t : IdTable α}
    (ht : TblRel d a t) (hd : AllDec d a) {h : Handle} {x : α} (hx : d h = some x) :
    TblRel d (a.push h) (t.insert a.size x) ∧ AllDec d (a.push h) := by
  refine ⟨fun j => ?_, fun g hg => ?_⟩
  · rw [IdTable.get?_insert, Array.getElem?_push]
    by_cases hj : j = a.size
    · simp [hj, hx]
    · simp [hj, ht j]
  · rcases Array.mem_push.1 hg with hg | rfl
    · exact hd g hg
    · simp [hx]

/-! ## Monotonicity of M4a's decodes -/

section
open ConLecheX86.Model.Store

theorem decNs_mono {st st' : Store} (hx : st ≤ st') : Mono st.decNs st'.decNs :=
  fun _ _ h => mapM_some_mono (fun _ _ => decodeN_ext hx) h

theorem decCV_mono {st st' : Store} (hx : st ≤ st') : Mono st.decCV st'.decCV := by
  intro cv x h
  simp only [Store.decCV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h ⊢
  obtain ⟨n, hn, ns, hns, ty, hty, rfl⟩ := h
  exact ⟨n, decodeN_ext hx hn, ns, decNs_mono hx _ _ hns, ty, decodeE_ext hx hty, rfl⟩

theorem decFire_mono {st st' : Store} (hx : st ≤ st') : Mono st.decFire st'.decFire := by
  intro f x h
  cases f with
  | plain => simpa [Store.decFire] using h
  | nested lv ps =>
    simp only [Store.decFire, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h ⊢
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    exact ⟨a, mapM_some_mono (fun _ _ => decodeL_ext hx) ha, b,
      mapM_some_mono (fun _ _ => decodeE_ext hx) hb, rfl⟩
  | levels lv =>
    simp only [Store.decFire, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h ⊢
    obtain ⟨a, ha, rfl⟩ := h
    exact ⟨a, mapM_some_mono (fun _ _ => decodeL_ext hx) ha, rfl⟩

theorem decRule_mono {st st' : Store} (hx : st ≤ st') : Mono st.decRule st'.decRule := by
  intro r x h
  simp only [Store.decRule, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h ⊢
  obtain ⟨n, hn, f, hf, e, he, rfl⟩ := h
  exact ⟨n, decodeN_ext hx hn, f, decFire_mono hx _ _ hf, e, decodeE_ext hx he, rfl⟩

theorem decCaps_mono {st st' : Store} (hx : st ≤ st') : Mono st.decCaps st'.decCaps := by
  intro c x h
  simp only [Store.decCaps, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h ⊢
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  exact ⟨a, decNs_mono hx _ _ ha, b, decNs_mono hx _ _ hb, rfl⟩

theorem decCI_mono {st st' : Store} (hx : st ≤ st') : Mono st.decCI st'.decCI := by
  intro c x h
  cases c <;>
    simp only [Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h ⊢
  · obtain ⟨a, ha, rfl⟩ := h; exact ⟨a, decCV_mono hx _ _ ha, rfl⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := h; exact ⟨a, decCV_mono hx _ _ ha, b, decodeE_ext hx hb, rfl⟩
  · obtain ⟨a, ha, rfl⟩ := h; exact ⟨a, decCV_mono hx _ _ ha, rfl⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := h; exact ⟨a, decCV_mono hx _ _ ha, b, decCaps_mono hx _ _ hb, rfl⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := h; exact ⟨a, decCV_mono hx _ _ ha, b, decodeN_ext hx hb, rfl⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := h
    exact ⟨a, decCV_mono hx _ _ ha, b, mapM_some_mono (decRule_mono hx) hb, rfl⟩

theorem decD_mono {st st' : Store} (hx : st ≤ st') : Mono st.decD st'.decD := by
  intro d x h
  cases d <;>
    simp only [Store.decD, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h ⊢
  · obtain ⟨a, ha, rfl⟩ := h; exact ⟨a, decCV_mono hx _ _ ha, rfl⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := h; exact ⟨a, decCV_mono hx _ _ ha, b, decodeE_ext hx hb, rfl⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := h; exact ⟨a, decCV_mono hx _ _ ha, b, decodeE_ext hx hb, rfl⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := h; exact ⟨a, decCV_mono hx _ _ ha, b, decodeE_ext hx hb, rfl⟩
  · obtain ⟨a, ha, rfl⟩ := h; exact ⟨a, decCV_mono hx _ _ ha, rfl⟩
  · obtain ⟨a, ha, rfl⟩ := h; exact ⟨a, mapM_some_mono (decCI_mono hx) ha, rfl⟩

end

end Entries

open Entries

/-! ## 1. The relation survives a growth of the store -/

theorem relExt : RelExt := by
  intro p s st' hr hwf hx
  obtain ⟨hn, hnd⟩ := tbl_mono (fun _ _ => decodeN_ext hx) hr.names hr.namesDec
  obtain ⟨hl, hld⟩ := tbl_mono (fun _ _ => decodeL_ext hx) hr.levels hr.levelsDec
  obtain ⟨he, hed⟩ := tbl_mono (fun _ _ => decodeE_ext hx) hr.exprs hr.exprsDec
  exact ⟨hwf, hn, hnd, hl, hld, he, hed, mapM_some_mono (decD_mono hx) hr.decls⟩

/-! ## 2. The start state -/

theorem startLink : StartLink := by
  intro st p hwf hs
  simp only [startM, ebind_eq_ok, epure_eq_ok, liftO_eq_ok] at hs
  obtain ⟨⟨ha, st₁⟩, h1, ⟨hz, st₂⟩, h2, rfl⟩ := hs
  obtain ⟨w1, x1, d1⟩ := mkNAnon_spec hwf h1
  obtain ⟨w2, x2, d2⟩ := mkLZero_spec w1 h2
  refine ⟨⟨w2, fun i => ?_, ?_, fun i => ?_, ?_, fun i => ?_, ?_, ?_⟩, x1.trans x2⟩
  · rw [show StateD.init.names = IdTable.singleton .anonymous from rfl, IdTable.get?_singleton]
    by_cases hi : i = 0
    · subst hi; simp [decodeN_ext x2 d1]
    · simp [hi]
  · intro h hh; simp at hh; subst hh; simp [decodeN_ext x2 d1]
  · rw [show StateD.init.levels = IdTable.singleton .zero from rfl, IdTable.get?_singleton]
    by_cases hi : i = 0
    · subst hi; simp [d2]
    · simp [hi]
  · intro h hh; simp at hh; subst hh; simp [d2]
  · simp [StateD.init, IdTable.get?]
  · intro h hh; simp at hh
  · rfl

namespace Entries

theorem StateD.freshName_of {s : StateD} {i : Nat} (h : s.names.bound i = false) :
    s.freshName i = .ok () := by
  simp [StateD.freshName, h, pure, Except.pure]

theorem StateD.freshLevel_of {s : StateD} {i : Nat} (h : s.levels.bound i = false) :
    s.freshLevel i = .ok () := by
  simp [StateD.freshLevel, h, pure, Except.pure]

theorem StateD.freshExpr_of {s : StateD} {i : Nat} (h : s.exprs.bound i = false) :
    s.freshExpr i = .ok () := by
  simp [StateD.freshExpr, h, pure, Except.pure]

end Entries

theorem nameLink : NameLink := by
  intro p p' s i r hr he
  cases r with
  | str pre x =>
    simp only [nameEntry, ebind_eq_ok, epure_eq_ok, liftO_eq_ok, lk_eq_ok, nextId_eq_ok] at he
    obtain ⟨_, ⟨hi, _⟩, hp, hpre, ⟨hs, st₁⟩, h1, ⟨h, st₂⟩, h2, rfl⟩ := he
    obtain ⟨np, hget, hdp⟩ := tbl_lookup hr.names hr.namesDec hpre
    obtain ⟨w1, x1, d1⟩ := internS_spec hr.wf h1
    obtain ⟨w2, x2, d2⟩ := mkNStr_spec w1 (decodeN_ext x1 hdp) d1 h2
    have hx : p.st ≤ st₂ := x1.trans x2
    have hr' := relExt p s st₂ hr w2 hx
    obtain ⟨hn, hnd⟩ := tbl_push hr'.names hr'.namesDec d2
    subst hi
    refine ⟨{ s with names := s.names.insert p.names.size (Name.str np x) }, ?_,
      ⟨w2, hn, hnd, hr'.levels, hr'.levelsDec, hr'.exprs, hr'.exprsDec, hr'.decls⟩, hx⟩
    simp only [parseNameEntryD, nameOf, nameOfF, StateD.lk, StateD.name_eq_ok.2 hget,
      StateD.freshName_of (tbl_fresh hr.names), epure, eok_bind]
  | num pre k =>
    simp only [nameEntry, ebind_eq_ok, epure_eq_ok, liftO_eq_ok, lk_eq_ok, nextId_eq_ok] at he
    obtain ⟨_, ⟨hi, _⟩, hp, hpre, ⟨h, st₁⟩, h1, rfl⟩ := he
    obtain ⟨np, hget, hdp⟩ := tbl_lookup hr.names hr.namesDec hpre
    obtain ⟨w1, x1, d1⟩ := mkNNum_spec hr.wf hdp h1
    have hr' := relExt p s st₁ hr w1 x1
    obtain ⟨hn, hnd⟩ := tbl_push hr'.names hr'.namesDec d1
    subst hi
    refine ⟨{ s with names := s.names.insert p.names.size (Name.num np k) }, ?_,
      ⟨w1, hn, hnd, hr'.levels, hr'.levelsDec, hr'.exprs, hr'.exprsDec, hr'.decls⟩, x1⟩
    simp only [parseNameEntryD, nameOf, nameOfF, StateD.lk, StateD.name_eq_ok.2 hget,
      StateD.freshName_of (tbl_fresh hr.names), epure, eok_bind]

namespace Entries

/-- The common end of a level line: the new handle decodes to con-leche's level. -/
theorem levelFinish {p : PState} {s : StateD} (hr : Rel p s) {i : Nat} {r : LevelRec} {l : Level}
    {h : Handle} {st₁ : Store} (hi : i = p.levels.size) (hl : levelOf s.lk r = .ok l) (w1 : st₁.WF)
    (x1 : p.st ≤ st₁) (d1 : st₁.decodeL h = some l) :
    ∃ s', parseLevelEntryD s i r = .ok s' ∧
      Rel { p with st := st₁, levels := p.levels.push h } s' ∧ p.st ≤ st₁ := by
  have hr' := relExt p s st₁ hr w1 x1
  obtain ⟨hlv, hlvd⟩ := tbl_push hr'.levels hr'.levelsDec d1
  subst hi
  refine ⟨{ s with levels := s.levels.insert p.levels.size l }, ?_,
    ⟨w1, hr'.names, hr'.namesDec, hlv, hlvd, hr'.exprs, hr'.exprsDec, hr'.decls⟩, x1⟩
  simp only [parseLevelEntryD, StateD.freshLevel_of (tbl_fresh hr.levels), hl, epure, eok_bind]

end Entries

theorem levelLink : LevelLink := by
  intro p p' s i r hr he
  cases r with
  | succ u =>
    simp only [levelEntry, ebind_eq_ok, epure_eq_ok, nextId_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨_, ⟨hi, _⟩, hu, hu', ⟨h, st₁⟩, h1, rfl⟩ := he
    obtain ⟨lu, gu, du⟩ := tbl_lookup hr.levels hr.levelsDec hu'
    obtain ⟨w1, x1, d1⟩ := mkLSucc_spec hr.wf du h1
    exact levelFinish hr hi (by simp only [levelOf, levelOfF, StateD.lk, StateD.level_eq_ok.2 gu,
      epure, eok_bind]) w1 x1 d1
  | max u v =>
    simp only [levelEntry, ebind_eq_ok, epure_eq_ok, nextId_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨_, ⟨hi, _⟩, hu, hu', hv, hv', ⟨h, st₁⟩, h1, rfl⟩ := he
    obtain ⟨lu, gu, du⟩ := tbl_lookup hr.levels hr.levelsDec hu'
    obtain ⟨lv, gv, dv⟩ := tbl_lookup hr.levels hr.levelsDec hv'
    obtain ⟨w1, x1, d1⟩ := mkLMax_spec hr.wf du dv h1
    exact levelFinish hr hi (by simp only [levelOf, levelOfF, StateD.lk, StateD.level_eq_ok.2 gu,
      StateD.level_eq_ok.2 gv, epure, eok_bind]) w1 x1 d1
  | imax u v =>
    simp only [levelEntry, ebind_eq_ok, epure_eq_ok, nextId_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨_, ⟨hi, _⟩, hu, hu', hv, hv', ⟨h, st₁⟩, h1, rfl⟩ := he
    obtain ⟨lu, gu, du⟩ := tbl_lookup hr.levels hr.levelsDec hu'
    obtain ⟨lv, gv, dv⟩ := tbl_lookup hr.levels hr.levelsDec hv'
    obtain ⟨w1, x1, d1⟩ := mkLIMax_spec hr.wf du dv h1
    exact levelFinish hr hi (by simp only [levelOf, levelOfF, StateD.lk, StateD.level_eq_ok.2 gu,
      StateD.level_eq_ok.2 gv, epure, eok_bind]) w1 x1 d1
  | param n =>
    simp only [levelEntry, ebind_eq_ok, epure_eq_ok, nextId_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨_, ⟨hi, _⟩, hn, hn', ⟨h, st₁⟩, h1, rfl⟩ := he
    obtain ⟨nn, gn, dn⟩ := tbl_lookup hr.names hr.namesDec hn'
    obtain ⟨w1, x1, d1⟩ := mkLParam_spec hr.wf dn h1
    exact levelFinish hr hi (by simp only [levelOf, levelOfF, StateD.lk, StateD.name_eq_ok.2 gn,
      epure, eok_bind]) w1 x1 d1

namespace Entries

/-- `decodeLList` is the `mapM` of `decodeL`. -/
theorem decodeLList_eq (st : Store) : ∀ hs : List Handle, st.decodeLList hs = hs.mapM st.decodeL
  | [] => rfl
  | u :: hs => by
    rw [Store.decodeLList, List.mapM_cons, decodeLList_eq st hs]
    cases st.decodeL u <;> cases hs.mapM st.decodeL <;> rfl

/-- A list of lookups in an id map: con-leche's lookups succeed with the decodes. -/
theorem mapM_lk {α : Type} {d : Handle → Option α} {a : Array Handle} {t : IdTable α}
    (ht : TblRel d a t) (hd : AllDec d a) {f : Nat → Except String α}
    (hf : ∀ i x, t.get? i = some x → f i = .ok x) :
    ∀ {l : List Nat} {hs : List Handle}, l.mapM (lk a) = .ok hs →
      ∃ xs, l.mapM f = .ok xs ∧ hs.mapM d = some xs
  | [], hs, h => by
    simp only [List.mapM_nil, epure_eq_ok] at h; subst h; exact ⟨[], rfl, rfl⟩
  | u :: l, hs, h => by
    simp only [List.mapM_cons, ebind_eq_ok, epure_eq_ok, lk_eq_ok] at h
    obtain ⟨hu, hu', hl, hl', rfl⟩ := h
    obtain ⟨x, gx, dx⟩ := tbl_lookup ht hd hu'
    obtain ⟨xs, fxs, dxs⟩ := mapM_lk ht hd hf hl'
    refine ⟨x :: xs, ?_, ?_⟩
    · rw [List.mapM_cons, hf _ _ gx, eok_bind, fxs, eok_bind]; rfl
    · rw [List.mapM_cons]; simp [dx, dxs]

/-- The node of an expression line: what the model interns decodes to con-leche's `exprOf`. -/
theorem exprNode_spec {p : PState} {s : StateD} (hr : Rel p s) {r : ExprRec} {h : Handle}
    {st₁ : Store} (he : exprNode p r = .ok (h, st₁)) :
    ∃ e, exprOf s.lk r = .ok e ∧ st₁.WF ∧ p.st ≤ st₁ ∧ st₁.decodeE h = some e := by
  cases r with
  | bvar k =>
    simp only [exprNode, liftO_eq_ok] at he
    obtain ⟨w1, x1, d1⟩ := mkBVar_spec hr.wf he
    exact ⟨_, by simp only [exprOf, exprOfF, Expr.mkBvar_eq, epure], w1, x1, d1⟩
  | sort u =>
    simp only [exprNode, ebind_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨hu, hu', h1⟩ := he
    obtain ⟨lu, gu, du⟩ := tbl_lookup hr.levels hr.levelsDec hu'
    obtain ⟨w1, x1, d1⟩ := mkSort_spec hr.wf du h1
    exact ⟨_, by simp only [exprOf, exprOfF, StateD.lk, StateD.level_eq_ok.2 gu, epure, eok_bind,
      Expr.mkSort], w1, x1, d1⟩
  | const n us =>
    simp only [exprNode, ebind_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨hn, hn', hus, hus', ⟨hl, st₁'⟩, h1, h2⟩ := he
    obtain ⟨nn, gn, dn⟩ := tbl_lookup hr.names hr.namesDec hn'
    obtain ⟨lus, flus, dlus⟩ := mapM_lk hr.levels hr.levelsDec
      (fun i x hx => StateD.level_eq_ok.2 hx) hus'
    obtain ⟨w1, x1, d1⟩ := internLs_spec hr.wf (by rw [decodeLList_eq]; exact dlus) h1
    obtain ⟨w2, x2, d2⟩ := mkConst_spec w1 (decodeN_ext x1 dn) d1 h2
    exact ⟨_, by simp only [exprOf, exprOfF, StateD.lk, StateD.name_eq_ok.2 gn, flus, epure,
      eok_bind, Expr.mkConst], w2, x1.trans x2, d2⟩
  | app f a =>
    simp only [exprNode, ebind_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨hf, hf', ha, ha', h1⟩ := he
    obtain ⟨ef, gf, df⟩ := tbl_lookup hr.exprs hr.exprsDec hf'
    obtain ⟨ea, ga, da⟩ := tbl_lookup hr.exprs hr.exprsDec ha'
    obtain ⟨w1, x1, d1⟩ := mkApp_spec hr.wf df da h1
    exact ⟨_, by simp only [exprOf, exprOfF, StateD.lk, StateD.expr_eq_ok.2 gf,
      StateD.expr_eq_ok.2 ga, epure, eok_bind, Expr.mkApp], w1, x1, d1⟩
  | lam nm bi ty bd =>
    simp only [exprNode, ebind_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨hf, hf', ha, ha', h1⟩ := he
    obtain ⟨ef, gf, df⟩ := tbl_lookup hr.exprs hr.exprsDec hf'
    obtain ⟨ea, ga, da⟩ := tbl_lookup hr.exprs hr.exprsDec ha'
    obtain ⟨w1, x1, d1⟩ := mkLam_spec hr.wf df da h1
    exact ⟨_, by simp only [exprOf, exprOfF, StateD.lk, StateD.expr_eq_ok.2 gf,
      StateD.expr_eq_ok.2 ga, epure, eok_bind, Expr.mkLam], w1, x1, d1⟩
  | forallE nm bi ty bd =>
    simp only [exprNode, ebind_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨hf, hf', ha, ha', h1⟩ := he
    obtain ⟨ef, gf, df⟩ := tbl_lookup hr.exprs hr.exprsDec hf'
    obtain ⟨ea, ga, da⟩ := tbl_lookup hr.exprs hr.exprsDec ha'
    obtain ⟨w1, x1, d1⟩ := mkForallE_spec hr.wf df da h1
    exact ⟨_, by simp only [exprOf, exprOfF, StateD.lk, StateD.expr_eq_ok.2 gf,
      StateD.expr_eq_ok.2 ga, epure, eok_bind, Expr.mkForallE], w1, x1, d1⟩
  | letE nm ty vl bd nd =>
    simp only [exprNode, ebind_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨ht, ht', hv, hv', hb, hb', h1⟩ := he
    obtain ⟨et, gt, dt⟩ := tbl_lookup hr.exprs hr.exprsDec ht'
    obtain ⟨ev, gv, dv⟩ := tbl_lookup hr.exprs hr.exprsDec hv'
    obtain ⟨eb, gb, db⟩ := tbl_lookup hr.exprs hr.exprsDec hb'
    obtain ⟨w1, x1, d1⟩ := mkLetE_spec hr.wf dt dv db h1
    exact ⟨_, by simp only [exprOf, exprOfF, StateD.lk, StateD.expr_eq_ok.2 gt,
      StateD.expr_eq_ok.2 gv, StateD.expr_eq_ok.2 gb, epure, eok_bind, Expr.mkLetE], w1, x1, d1⟩
  | proj tn ix sx =>
    simp only [exprNode, ebind_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨hn, hn', hs, hs', h1⟩ := he
    obtain ⟨nn, gn, dn⟩ := tbl_lookup hr.names hr.namesDec hn'
    obtain ⟨es, gs, ds⟩ := tbl_lookup hr.exprs hr.exprsDec hs'
    obtain ⟨w1, x1, d1⟩ := mkProj_spec hr.wf dn ds h1
    exact ⟨_, by simp only [exprOf, exprOfF, StateD.lk, StateD.name_eq_ok.2 gn,
      StateD.expr_eq_ok.2 gs, epure, eok_bind, Expr.mkProj], w1, x1, d1⟩
  | natVal n =>
    simp only [exprNode, liftO_eq_ok] at he
    obtain ⟨w1, x1, d1⟩ := mkNatLit_spec hr.wf he
    exact ⟨_, by simp only [exprOf, exprOfF, epure, Expr.mkLit], w1, x1, d1⟩
  | strVal x =>
    simp only [exprNode, ebind_eq_ok, liftO_eq_ok] at he
    obtain ⟨⟨hs, st₁'⟩, h1, h2⟩ := he
    obtain ⟨w1, x1, d1⟩ := internS_spec hr.wf h1
    obtain ⟨w2, x2, d2⟩ := mkStrLit_spec w1 d1 h2
    exact ⟨_, by simp only [exprOf, exprOfF, epure, Expr.mkLit], w2, x1.trans x2, d2⟩
  | byteArrayVal b =>
    simp only [exprNode, ebind_eq_ok, liftO_eq_ok] at he
    obtain ⟨⟨hb, st₁'⟩, h1, h2⟩ := he
    obtain ⟨w1, x1, d1⟩ := internB_spec hr.wf h1
    obtain ⟨w2, x2, d2⟩ := mkByteLit_spec w1 d1 h2
    exact ⟨_, by simp only [exprOf, exprOfF, epure, Expr.mkLit], w2, x1.trans x2, d2⟩

end Entries

theorem exprLink : ExprLink := by
  intro p p' s i r hr he
  simp only [exprEntry, ebind_eq_ok, epure_eq_ok, nextId_eq_ok] at he
  obtain ⟨_, ⟨hi, _⟩, ⟨h, st₁⟩, hn, rfl⟩ := he
  obtain ⟨e, hl, w1, x1, d1⟩ := exprNode_spec hr hn
  have hr' := relExt p s st₁ hr w1 x1
  obtain ⟨hex, hexd⟩ := tbl_push hr'.exprs hr'.exprsDec d1
  subst hi
  refine ⟨{ s with exprs := s.exprs.insert p.exprs.size e }, ?_,
    ⟨w1, hr'.names, hr'.namesDec, hr'.levels, hr'.levelsDec, hex, hexd, hr'.decls⟩, x1⟩
  simp only [parseExprEntryD, StateD.freshExpr_of (tbl_fresh hr.exprs), hl, epure, eok_bind]

theorem cvLink : CvLink := by
  intro p s c cv hr he
  simp only [cvH, ebind_eq_ok, epure_eq_ok, lk_eq_ok] at he
  obtain ⟨hn, hn', hl, hl', ht, ht', rfl⟩ := he
  obtain ⟨nn, gn, dn⟩ := tbl_lookup hr.names hr.namesDec hn'
  obtain ⟨ns, fns, dns⟩ := mapM_lk hr.names hr.namesDec (fun i x hx => StateD.name_eq_ok.2 hx) hl'
  obtain ⟨et, gt, dt⟩ := tbl_lookup hr.exprs hr.exprsDec ht'
  refine ⟨⟨nn, ns, et⟩, ?_, ?_⟩
  · simp only [cvOfF, StateD.name_eq_ok.2 gn, StateD.expr_eq_ok.2 gt, fns, epure, eok_bind]
  · simp [Store.decCV, Store.decNs, dn, dns, dt]

theorem declLinkSimple : DeclLinkSimple := by
  intro d hd p s dh hr he
  cases d with
  | ax cvr isUnsafe =>
    simp only [declOfH, ebind_eq_ok] at he
    obtain ⟨cv, hcv, h⟩ := he
    obtain ⟨x, hx, dx⟩ := cvLink p s cvr cv hr hcv
    cases isUnsafe with
    | true => cases h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, epure_eq_ok] at h
      subst h
      refine ⟨.axiomDecl x, ?_, by simp [Store.decD, dx]⟩
      simp [declOfF, hx, eok_bind, epure]
  | defn cvr value hints safety =>
    simp only [declOfH, ebind_eq_ok] at he
    obtain ⟨cv, hcv, h⟩ := he
    obtain ⟨x, hx, dx⟩ := cvLink p s cvr cv hr hcv
    by_cases hs : safety = "safe"
    · subst hs
      simp only [↓reduceIte, ebind_eq_ok, epure_eq_ok, lk_eq_ok] at h
      obtain ⟨hv, hv', rfl⟩ := h
      obtain ⟨ev, gv, dv⟩ := tbl_lookup hr.exprs hr.exprsDec hv'
      refine ⟨.defnDecl x ev (hintOf hints), ?_, by simp [Store.decD, dx, dv]⟩
      cases hints <;> simp [declOfF, hx, eok_bind, epure, StateD.expr_eq_ok.2 gv, hintOf]
    · simp only [hs, ↓reduceIte] at h; cases h
  | thm cvr value =>
    simp only [declOfH, ebind_eq_ok, epure_eq_ok, lk_eq_ok] at he
    obtain ⟨cv, hcv, hv, hv', rfl⟩ := he
    obtain ⟨x, hx, dx⟩ := cvLink p s cvr cv hr hcv
    obtain ⟨ev, gv, dv⟩ := tbl_lookup hr.exprs hr.exprsDec hv'
    refine ⟨.thmDecl x ev, ?_, by simp [Store.decD, dx, dv]⟩
    simp [declOfF, hx, eok_bind, epure, StateD.expr_eq_ok.2 gv]
  | opaq cvr value isUnsafe =>
    simp only [declOfH, ebind_eq_ok] at he
    obtain ⟨cv, hcv, h⟩ := he
    obtain ⟨x, hx, dx⟩ := cvLink p s cvr cv hr hcv
    cases isUnsafe with
    | true => cases h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ebind_eq_ok, epure_eq_ok, lk_eq_ok] at h
      obtain ⟨hv, hv', rfl⟩ := h
      obtain ⟨ev, gv, dv⟩ := tbl_lookup hr.exprs hr.exprsDec hv'
      refine ⟨.opaqueDecl x ev, ?_, by simp [Store.decD, dx, dv]⟩
      simp [declOfF, hx, eok_bind, epure, StateD.expr_eq_ok.2 gv]
  | quot cvr kind =>
    simp only [declOfH, ebind_eq_ok] at he
    obtain ⟨cv, hcv, h⟩ := he
    obtain ⟨x, hx, dx⟩ := cvLink p s cvr cv hr hcv
    split at h
    · simp only [epure, eok_bind, Except.ok.injEq] at h; subst h
      exact ⟨.quotDecl .type x, by simp [declOfF, hx, eok_bind, epure], by simp [Store.decD, dx]⟩
    · simp only [epure, eok_bind, Except.ok.injEq] at h; subst h
      exact ⟨.quotDecl .ctor x, by simp [declOfF, hx, eok_bind, epure], by simp [Store.decD, dx]⟩
    · simp only [epure, eok_bind, Except.ok.injEq] at h; subst h
      exact ⟨.quotDecl .lift x, by simp [declOfF, hx, eok_bind, epure], by simp [Store.decD, dx]⟩
    · simp only [epure, eok_bind, Except.ok.injEq] at h; subst h
      exact ⟨.quotDecl .ind x, by simp [declOfF, hx, eok_bind, epure], by simp [Store.decD, dx]⟩
    · cases h
  | ind tys cts rcs => exact absurd rfl (hd tys cts rcs)

end ConLecheX86.Link.Parse
