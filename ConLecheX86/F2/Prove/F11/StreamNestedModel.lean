-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.M4b.StreamRecs
import ConLecheX86.M4b.RecCheck
import ConLecheX86.M1.LinkBase
import ConLecheX86.M3a.AbstractLink
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.Walk.AbsModel
import ConLecheX86.F2.Gen.OpenIf
open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Prove.F11.StreamNested
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.StreamNested

section Generic

variable {σ : Type} [IndCtx σ]
set_option linter.unusedSectionVars false

/-! ## Runs of the tier's monad -/

theorem am_bind_ok {α β : Type} {m : AM σ α} {f : α → AM σ β} {s s1 : σ} {v : α}
    (h : m s = .ok (v, s1)) : (m >>= f) s = f v s1 := by
  show (do let p ← m s; f p.1 p.2 : Except Exit (β × σ)) = _
  rw [h]; rfl

theorem am_bind_ok_inv {α β : Type} {m : AM σ α} {f : α → AM σ β} {s s' : σ} {w : β}
    (h : (m >>= f) s = .ok (w, s')) : ∃ v s1, m s = .ok (v, s1) ∧ f v s1 = .ok (w, s') := by
  have e : (m >>= f) s = (do let p ← m s; f p.1 p.2 : Except Exit (β × σ)) := rfl
  rw [e] at h
  cases hm : m s with
  | error x => rw [hm] at h; cases h
  | ok p => rw [hm] at h; exact ⟨p.1, p.2, rfl, h⟩

theorem am_pure_run {α : Type} (v : α) (s : σ) : (pure v : AM σ α) s = .ok (v, s) := rfl

theorem getStore_run (s : σ) : (getStore : AM σ Store) s = .ok (IndCtx.store s, s) := rfl

/-! ## The readers -/

/-- The tag of an expression node, as M4b's `tagOf` answers it. -/
def etag : NodeE → ETag
  | .bvar _ => .bvar
  | .fvar _ _ => .fvar
  | .sort _ => .sort
  | .const _ _ => .const
  | .app _ _ => .app
  | .lam _ _ => .lam
  | .forallE _ _ => .forallE
  | .letE _ _ _ => .letE
  | .natLit _ => .lit
  | .strLit _ => .lit
  | .proj _ _ _ => .proj

theorem tagOf_run {h : Handle} {s : σ} {v : NodeE} (hv : (IndCtx.store s).viewE? h = some v) :
    (tagOf h : AM σ ETag) s = .ok (etag v, s) := by
  unfold tagOf
  rw [am_bind_ok (getStore_run s)]
  try dsimp only
  rw [hv]
  cases v <;> rfl

theorem viewBind_run {h t b : Handle} {s : σ} (hv : (IndCtx.store s).viewE? h = some (.forallE t b)) :
    (viewBind h : AM σ (Option (Handle × Handle))) s = .ok (some (t, b), s) := by
  unfold viewBind
  rw [am_bind_ok (getStore_run s)]
  try dsimp only
  rw [hv]; rfl

theorem viewConst_run {h n us : Handle} {s : σ} (hv : (IndCtx.store s).viewE? h = some (.const n us)) :
    (viewConst h : AM σ (Option (Handle × Handle))) s = .ok (some (n, us), s) := by
  unfold viewConst
  rw [am_bind_ok (getStore_run s)]
  try dsimp only
  rw [hv]; rfl

theorem viewLs_run {h : Handle} {l : List Handle} {s : σ} (hv : (IndCtx.store s).viewLs? h = some l) :
    (viewLs h : AM σ (List Handle)) s = .ok (l, s) := by
  unfold viewLs
  rw [am_bind_ok (getStore_run s)]
  try dsimp only
  rw [hv]; rfl

/-- **`tagOf` only reads**: a run that returns leaves the state, the node is an expression node of that tag. -/
theorem tagOf_inv {h : Handle} {s s' : σ} {g : ETag} (hr : (tagOf h : AM σ ETag) s = .ok (g, s')) :
    s' = s ∧ ∃ v, (IndCtx.store s).viewE? h = some v ∧ etag v = g := by
  cases hv : (IndCtx.store s).viewE? h with
  | none =>
    unfold tagOf at hr
    rw [am_bind_ok (getStore_run s)] at hr
    try dsimp only at hr
    rw [hv] at hr
    cases hr
  | some v =>
    rw [tagOf_run hv] at hr
    cases hr
    exact ⟨rfl, v, rfl, rfl⟩

theorem viewApp_inv {h : Handle} {s s' : σ} {r : Option (Handle × Handle)}
    (hr : (viewApp h : AM σ (Option (Handle × Handle))) s = .ok (r, s')) :
    s' = s ∧ ∀ f a, r = some (f, a) → (IndCtx.store s).viewE? h = some (.app f a) := by
  unfold viewApp at hr
  rw [am_bind_ok (getStore_run s)] at hr
  cases hv : (IndCtx.store s).viewE? h with
  | none => rw [hv] at hr; cases hr; exact ⟨rfl, fun f a e => by cases e⟩
  | some v =>
    rw [hv] at hr
    cases v with
    | app f' a' => cases hr; exact ⟨rfl, fun f a e => by cases e; rfl⟩
    | _ => cases hr; exact ⟨rfl, fun f a e => nomatch e⟩

/-- **`getAppFn` only reads.** -/
theorem getAppFn_state (F : Nat) (h : Handle) {s s' : σ} {r : Handle}
    (hr : (getAppFn F h : AM σ Handle) s = .ok (r, s')) : s' = s := by
  induction F generalizing h r s' with
  | zero => cases hr
  | succ F ih =>
    unfold getAppFn at hr
    obtain ⟨g, s1, h1, h2⟩ := am_bind_ok_inv hr
    obtain ⟨e1, -⟩ := tagOf_inv h1
    subst e1
    split at h2
    · obtain ⟨r2, s2, h3, h4⟩ := am_bind_ok_inv h2
      obtain ⟨e2, -⟩ := viewApp_inv h3
      subst e2
      split at h4
      · cases h4
      · exact ih _ h4
    · cases h2; rfl

/-- **`getAppArgs` only reads.** -/
theorem getAppArgs_state (F : Nat) (h : Handle) {s s' : σ} {r : List Handle}
    (hr : (getAppArgs F h : AM σ (List Handle)) s = .ok (r, s')) : s' = s := by
  induction F generalizing h r s' with
  | zero => cases hr
  | succ F ih =>
    unfold getAppArgs at hr
    obtain ⟨g, s1, h1, h2⟩ := am_bind_ok_inv hr
    obtain ⟨e1, -⟩ := tagOf_inv h1
    subst e1
    split at h2
    · obtain ⟨r2, s2, h3, h4⟩ := am_bind_ok_inv h2
      obtain ⟨e2, -⟩ := viewApp_inv h3
      subst e2
      split at h4
      · cases h4
      · obtain ⟨as, s3, h5, h6⟩ := am_bind_ok_inv h4
        have := ih _ h5
        subst this
        cases h6; rfl
    · cases h2; rfl

/-- **One step of `getAppArgs` on a nonempty answer**: the node is an application, its argument the last of the
answer, its function's arguments the rest (one fuel less). -/
theorem getAppArgs_step {F : Nat} {h : Handle} {s : σ} {as : List Handle}
    (hr : (getAppArgs F h : AM σ (List Handle)) s = .ok (as, s)) (hne : as ≠ []) :
    ∃ F' f a, F = F' + 1 ∧ (IndCtx.store s).viewE? h = some (.app f a) ∧
      (getAppArgs F' f : AM σ (List Handle)) s = .ok (as.dropLast, s) ∧ as.getLast hne = a := by
  cases F with
  | zero => cases hr
  | succ F =>
    unfold getAppArgs at hr
    obtain ⟨g, s1, h1, h2⟩ := am_bind_ok_inv hr
    obtain ⟨e1, v, hv, hg⟩ := tagOf_inv h1
    subst e1
    split at h2
    · obtain ⟨r2, s2, h3, h4⟩ := am_bind_ok_inv h2
      obtain ⟨e2, hva⟩ := viewApp_inv h3
      subst e2
      split at h4
      · cases h4
      · rename_i f a
        obtain ⟨as', s3, h5, h6⟩ := am_bind_ok_inv h4
        have e3 := getAppArgs_state F f h5
        subst e3
        cases h6
        refine ⟨F, f, a, rfl, hva f a rfl, ?_, ?_⟩
        · rw [List.dropLast_concat]; exact h5
        · simp
    · cases h2; exact absurd rfl hne

/-! ## `mapM` one element at a time -/

theorem mapM_take_succ {α β : Type} (f : α → AM σ β) (l : List α) (i : Nat) (hi : i < l.length)
    {s0 si sj : σ} {ys : List β} {y : β}
    (h1 : (l.take i).mapM f s0 = .ok (ys, si)) (h2 : f l[i] si = .ok (y, sj)) :
    (l.take (i + 1)).mapM f s0 = .ok (ys ++ [y], sj) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.mapM_append]
  rw [am_bind_ok h1]
  show (do let b ← [l[i]].mapM f; pure (ys ++ b) : AM σ (List β)) si = _
  rw [List.mapM_cons, List.mapM_nil]
  have e : (do let b ← (do let a ← f l[i]; let as ← (pure [] : AM σ (List β)); pure (a :: as)); pure (ys ++ b) :
      AM σ (List β)) = (do let a ← f l[i]; pure (ys ++ [a])) := by
    simp
  rw [e, am_bind_ok h2]; rfl

/-! ## The model of `ib_stream_nested_ok`, branch by branch -/

/-- The text's model: `generatedFireF2` then `streamNestedOkF2`. -/
noncomputable abbrev nestedModel (M : TargetMajor) (ty : Handle) (mI rP : Nat) : AM σ Bool := do
  let f ← generatedFireF2 M rP
  streamNestedOkF2 ty mI rP f

/-- A member major: `.plain`, the answer `true`, no effect. -/
theorem model_member {M : TargetMajor} {i : Nat} (hm : M.member = some i) (ty : Handle) (mI rP : Nat) (s : σ) :
    (nestedModel M ty mI rP : AM σ Bool) s = .ok (true, s) := by
  have e : (generatedFireF2 M rP : AM σ RecRuleFireH) = pure .plain := by
    unfold generatedFireF2; rw [hm]
  show ((generatedFireF2 M rP : AM σ RecRuleFireH) >>= _) s = _
  rw [e, am_bind_ok (am_pure_run _ s)]; rfl

/-- An outside major: `auxRuleFireF2`'s answer goes on to `streamNestedOkF2`. -/
theorem model_outside {M : TargetMajor} (hm : M.member = none) (ty : Handle) (mI rP : Nat) {s s1 : σ}
    {f : RecRuleFireH} (h1 : (auxRuleFireF2 M rP : AM σ RecRuleFireH) s = .ok (f, s1)) :
    (nestedModel M ty mI rP : AM σ Bool) s = (streamNestedOkF2 ty mI rP f : AM σ Bool) s1 := by
  have e : (generatedFireF2 M rP : AM σ RecRuleFireH) = auxRuleFireF2 M rP := by
    unfold generatedFireF2; rw [hm]
  show ((generatedFireF2 M rP : AM σ RecRuleFireH) >>= _) s = _
  rw [e, am_bind_ok h1]

theorem nested_eq (ty : Handle) (mI rP : Nat) (lvls pins : List Handle) :
    (streamNestedOkF2 ty mI rP (.nested lvls pins) : AM σ Bool) = (do
      match ← stripPis mI ty with
      | none => pure false
      | some (_, rest) =>
        if (← tagOf rest) == ETag.forallE then
          match ← viewBind rest with
          | none => failDanglingE
          | some (dom, _) => streamNestedDomF2 dom (mI - rP) lvls pins
        else pure false) := rfl

/-- `stripPis` answers `none`: `false`. -/
theorem nested_strip_none {ty : Handle} {mI rP : Nat} {lvls pins : List Handle} {s1 s2 : σ}
    (h2 : (stripPis mI ty : AM σ _) s1 = .ok (none, s2)) :
    (streamNestedOkF2 ty mI rP (.nested lvls pins) : AM σ Bool) s1 = .ok (false, s2) := by
  rw [nested_eq, am_bind_ok h2]; rfl

/-- The residual is not a `∀`: `false`. -/
theorem nested_not_pi {ty : Handle} {mI rP : Nat} {lvls pins tys : List Handle} {rest : Handle} {s1 s2 : σ}
    {v : NodeE} (h2 : (stripPis mI ty : AM σ _) s1 = .ok (some (tys, rest), s2))
    (hv : (IndCtx.store s2).viewE? rest = some v) (hne : etag v ≠ .forallE) :
    (streamNestedOkF2 ty mI rP (.nested lvls pins) : AM σ Bool) s1 = .ok (false, s2) := by
  rw [nested_eq, am_bind_ok h2]
  show ((tagOf rest : AM σ ETag) >>= _) s2 = _
  rw [am_bind_ok (tagOf_run hv)]
  have : (etag v == ETag.forallE) = false := by simpa using hne
  simp only [this]; rfl

/-- The residual is a `∀`: its domain goes on to `streamNestedDomF2`. -/
theorem nested_pi {ty : Handle} {mI rP : Nat} {lvls pins tys : List Handle} {rest dom bd : Handle} {s1 s2 : σ}
    (h2 : (stripPis mI ty : AM σ _) s1 = .ok (some (tys, rest), s2))
    (hv : (IndCtx.store s2).viewE? rest = some (.forallE dom bd)) :
    (streamNestedOkF2 ty mI rP (.nested lvls pins) : AM σ Bool) s1 =
      (streamNestedDomF2 dom (mI - rP) lvls pins : AM σ Bool) s2 := by
  rw [nested_eq, am_bind_ok h2]
  show ((tagOf rest : AM σ ETag) >>= _) s2 = _
  rw [am_bind_ok (tagOf_run hv)]
  show ((viewBind rest : AM σ _) >>= _) s2 = _
  rw [am_bind_ok (viewBind_run hv)]

/-- The head of the domain is not a constant: `false`. -/
theorem dom_not_const {dom hd : Handle} {n : Nat} {lvls pins : List Handle} {s : σ} {F : Nat} {w : NodeE}
    (hF : F = coreWalkFuel) (h1 : (getAppFn F dom : AM σ Handle) s = .ok (hd, s))
    (hw : (IndCtx.store s).viewE? hd = some w) (hne : etag w ≠ .const) :
    (streamNestedDomF2 dom n lvls pins : AM σ Bool) s = .ok (false, s) := by
  subst hF
  unfold streamNestedDomF2
  rw [am_bind_ok h1]
  show ((tagOf hd : AM σ ETag) >>= _) s = _
  rw [am_bind_ok (tagOf_run hw)]
  have : (etag w == ETag.const) = false := by simpa using hne
  simp only [this]; rfl

/-- The head's levels differ from the firing levels: `false`. -/
theorem dom_lvls_ne {dom hd cn us : Handle} {n : Nat} {lvls pins l : List Handle} {s : σ} {F : Nat}
    (hF : F = coreWalkFuel) (h1 : (getAppFn F dom : AM σ Handle) s = .ok (hd, s))
    (hw : (IndCtx.store s).viewE? hd = some (.const cn us)) (hl : (IndCtx.store s).viewLs? us = some l)
    (hne : l ≠ lvls) :
    (streamNestedDomF2 dom n lvls pins : AM σ Bool) s = .ok (false, s) := by
  subst hF
  unfold streamNestedDomF2
  rw [am_bind_ok h1]
  show ((tagOf hd : AM σ ETag) >>= _) s = _
  rw [am_bind_ok (tagOf_run hw)]
  show ((viewConst hd : AM σ _) >>= _) s = _
  rw [am_bind_ok (viewConst_run hw)]
  show ((viewLs us : AM σ _) >>= _) s = _
  rw [am_bind_ok (viewLs_run hl)]
  have : (l == lvls) = false := by simpa using hne
  simp only [this]; rfl

/-- The head's levels are the firing levels: the two `mapM`s and the comparison. -/
theorem dom_lvls_eq {dom hd cn us : Handle} {n : Nat} {lvls pins args : List Handle} {s : σ} {F : Nat}
    (hF : F = coreWalkFuel) (h1 : (getAppFn F dom : AM σ Handle) s = .ok (hd, s))
    (hw : (IndCtx.store s).viewE? hd = some (.const cn us)) (hl : (IndCtx.store s).viewLs? us = some lvls)
    (ha : (getAppArgs F dom : AM σ (List Handle)) s = .ok (args, s)) :
    (streamNestedDomF2 dom n lvls pins : AM σ Bool) s = (do
      let ps ← pins.mapM (liftLooseBVarsFastF2 coreWalkFuel n 0)
      let bs ← (List.range n).mapM (fun i => internBVarEF2 (n - 1 - i))
      pure (args == ps ++ bs) : AM σ Bool) s := by
  subst hF
  unfold streamNestedDomF2
  rw [am_bind_ok h1]
  show ((tagOf hd : AM σ ETag) >>= _) s = _
  rw [am_bind_ok (tagOf_run hw)]
  show ((viewConst hd : AM σ _) >>= _) s = _
  rw [am_bind_ok (viewConst_run hw)]
  show ((viewLs us : AM σ _) >>= _) s = _
  rw [am_bind_ok (viewLs_run hl)]
  simp only [beq_self_eq_true, ite_true]
  show ((getAppArgs coreWalkFuel dom : AM σ _) >>= _) s = _
  rw [am_bind_ok ha]

/-! ## The callees' models, taken apart -/

theorem strip_body_inv {n e : Handle} {s s' : σ} {v : Option Handle}
    (h : (do let r ← stripPis n e; pure (r.map (·.2)) : AM σ (Option Handle)) s = .ok (v, s')) :
    ∃ r, (stripPis n e : AM σ _) s = .ok (r, s') ∧ r.map (·.2) = v := by
  obtain ⟨r, s1, h1, h2⟩ := am_bind_ok_inv h
  cases h2
  exact ⟨r, h1, rfl⟩

theorem spine_inv {F : Nat} {e : Handle} {s s' : σ} {k : Nat} {hd : Handle}
    (h : (do
      let h ← getAppFn F e
      let as ← getAppArgs F e
      pure (as.length, h) : AM σ (Nat × Handle)) s = .ok ((k, hd), s')) :
    s' = s ∧ (getAppFn F e : AM σ Handle) s = .ok (hd, s) ∧
      ∃ as, (getAppArgs F e : AM σ (List Handle)) s = .ok (as, s) ∧ as.length = k := by
  obtain ⟨h1v, s1, h1, h2⟩ := am_bind_ok_inv h
  have e1 := getAppFn_state F e h1
  subst e1
  obtain ⟨as, s2, h3, h4⟩ := am_bind_ok_inv h2
  have e2 := getAppArgs_state F e h3
  subst e2
  cases h4
  exact ⟨rfl, h1, as, h3, rfl⟩

/-! ## The pins of `auxRuleFireF2` are live (when the class's parameters are) -/

section Pins

open ConLecheX86.Prove.F7 (LiveE)

/-- What a tier context must do with the store: `setStore` sets it. -/
def SetsStore (σ : Type) [IndCtx σ] : Prop := ∀ (s : σ) st, IndCtx.store (IndCtx.setStore s st) = st

theorem live_of_decode {st : Store} {h : Handle} (hd : (st.decodeE h).isSome) : LiveE st h := by
  unfold LiveE
  rw [Store.decodeE.eq_def] at hd
  cases hc : st.viewE? h with
  | none => rw [hc] at hd; simp at hd
  | some _ => rfl

/-- The abstraction of a stretch of variables keeps the store well formed, lets it grow, and its answer decodes, whatever
variables are open (con-leche's value would ask that none is). -/
theorem absRange_grows {p : MemoPolicy} {st st' : Store} {e r : Handle} {d k c : Nat} (hwf : st.WF) (hd : (st.decodeE e).isSome)
    (hrun : absRangeWF2 p st e d k c = some (r, st')) : st'.WF ∧ st.Ext st' ∧ (st'.decodeE r).isSome := by
  rw [ConLecheX86.F2.Prove.Walk.absRangeW_eq p hwf hd] at hrun
  split at hrun
  · cases hrun; exact ⟨hwf, Store.Ext.refl _, hd⟩
  split at hrun
  · cases hrun; exact ⟨hwf, Store.Ext.refl _, hd⟩
  split at hrun
  · exact ConLecheX86.F2.Prove.Walk.awr_grows d k e c st r st' hwf hd hrun
  · cases hrun

theorem abstractPrefix_live (hS : SetsStore σ) {k c d : Handle} {s s' : σ} {r : Handle}
    (hwf : (IndCtx.store s).WF) (hd : LiveE (IndCtx.store s) d)
    (h : (abstractPrefixF2 k c d : AM σ Handle) s = .ok (r, s')) :
    (IndCtx.store s').WF ∧ (IndCtx.store s).Ext (IndCtx.store s') ∧ LiveE (IndCtx.store s') r := by
  unfold abstractPrefixF2 abstractRangeFastF2 runStoreW at h
  rw [am_bind_ok (getStore_run s)] at h
  try dsimp only at h
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Link.decodeE_isSome_of_view hwf
    (Option.get_mem hd : (IndCtx.store s).viewE? d = some _))
  cases hw : absRangeWF2 memoNever (IndCtx.store s) d 0 k c with
  | none => rw [hw] at h; cases h
  | some p =>
    rw [hw] at h
    obtain ⟨r', st'⟩ := p
    obtain ⟨hwf', hext, hdec⟩ := absRange_grows hwf (by rw [hE]; rfl) hw
    have h2 : ((setStore st' : AM σ Unit) >>= fun _ => (pure r' : AM σ Handle)) s = .ok (r, s') := h
    rw [am_bind_ok (show (setStore st' : AM σ Unit) s = .ok ((), IndCtx.setStore s st') from rfl)] at h2
    cases h2
    rw [hS]
    exact ⟨hwf', hext, live_of_decode hdec⟩

theorem abstractPrefixList_live (hS : SetsStore σ) (rP : Nat) (ds : List Handle) {s s' : σ}
    {ps : List Handle} (hwf : (IndCtx.store s).WF) (hd : ∀ d ∈ ds, LiveE (IndCtx.store s) d)
    (h : (abstractPrefixListF2 rP ds : AM σ (List Handle)) s = .ok (ps, s')) :
    (IndCtx.store s').WF ∧ (IndCtx.store s).Ext (IndCtx.store s') ∧ ∀ p ∈ ps, LiveE (IndCtx.store s') p := by
  induction ds generalizing s ps with
  | nil => cases h; exact ⟨hwf, Store.Ext.refl _, fun p hp => nomatch hp⟩
  | cons d ds ih =>
    have e : (abstractPrefixListF2 rP (d :: ds) : AM σ (List Handle)) = (do
        let x ← abstractPrefixF2 rP 0 d
        let xs ← abstractPrefixListF2 rP ds
        pure (x :: xs)) := rfl
    rw [e] at h
    obtain ⟨x, s1, h1, h2⟩ := am_bind_ok_inv h
    obtain ⟨xs, s2, h3, h4⟩ := am_bind_ok_inv h2
    cases h4
    obtain ⟨hwf1, hx1, hl1⟩ := abstractPrefix_live hS hwf (hd d (List.mem_cons_self ..)) h1
    obtain ⟨hwf2, hx2, hl2⟩ := ih hwf1 (fun d' hd' => (hd d' (List.mem_cons_of_mem _ hd')).ext hx1) h3
    refine ⟨hwf2, hx1.trans hx2, fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hl1.ext hx2
    · exact hl2 p hp

/-- **The pins of `auxRuleFireF2` are live** in the store after it, when the class's parameters are live in the
store before it (a well-formed store). -/
theorem auxRuleFire_pins_live (hS : SetsStore σ) {M : TargetMajor} {rP : Nat} {s s' : σ}
    {lvls pins : List Handle} (hwf : (IndCtx.store s).WF) (hd : ∀ d ∈ M.ds, LiveE (IndCtx.store s) d)
    (h : (auxRuleFireF2 M rP : AM σ RecRuleFireH) s = .ok (.nested lvls pins, s')) :
    ∀ p ∈ pins, LiveE (IndCtx.store s') p := by
  unfold auxRuleFireF2 at h
  obtain ⟨l, s1, h1, h2⟩ := am_bind_ok_inv h
  obtain ⟨ps, s2, h3, h4⟩ := am_bind_ok_inv h2
  cases h4
  have e1 : s1 = s := by
    unfold viewLs at h1
    rw [am_bind_ok (getStore_run s)] at h1
    cases hv : (IndCtx.store s).viewLs? M.lvls with
    | none => rw [hv] at h1; cases h1
    | some _ => rw [hv] at h1; cases h1; rfl
  subst e1
  exact (abstractPrefixList_live hS rP M.ds hwf hd h3).2.2

end Pins

end Generic

end ConLecheX86.F2.Prove.F11.StreamNested
