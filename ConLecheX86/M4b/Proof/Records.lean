-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
module

public import ConLeche.Verify.CheckDeclInv
public import ConLecheX86.M4b.Proof.Frame
public import ConLecheX86.M4b.Proof.Compat

@[expose] public section

namespace ConLecheX86.Link.Ind

set_option autoImplicit false
set_option linter.unusedSectionVars false

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Ind

variable {σ : Type} [IndCtx σ] [IndLaw σ] {Pf : Env}

/-! ## A generic list denotation, and its transport -/

theorem mapM_option_ext {α β : Type} {f g : α → Option β}
    (h : ∀ x y, f x = some y → g x = some y) :
    ∀ (xs : List α) (ys : List β), xs.mapM f = some ys → xs.mapM g = some ys
  | [], ys, hm => hm
  | x :: xs, ys, hm => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at hm ⊢
    cases hx : f x with
    | none => rw [hx] at hm; simp at hm
    | some y =>
      rw [hx] at hm
      cases hxs : xs.mapM f with
      | none => rw [hxs] at hm; simp at hm
      | some zs =>
        rw [hxs] at hm
        simp only [Option.bind_some] at hm
        rw [h x y hx, mapM_option_ext h xs zs hxs]
        exact hm

theorem mapM_option_cons_inv {α β : Type} {f : α → Option β} {x : α} {xs : List α}
    {ys : List β} (h : (x :: xs).mapM f = some ys) :
    ∃ y ys', ys = y :: ys' ∧ f x = some y ∧ xs.mapM f = some ys' := by
  simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
  cases hx : f x with
  | none => rw [hx] at h; simp at h
  | some y =>
    rw [hx] at h
    cases hxs : xs.mapM f with
    | none => rw [hxs] at h; simp at h
    | some zs =>
      rw [hxs] at h
      simp only [Option.bind_some, Option.some.injEq] at h
      exact ⟨y, zs, h.symm, rfl, rfl⟩

theorem mapM_option_cons {α β : Type} {f : α → Option β} {x : α} {xs : List α}
    {y : β} {ys : List β} (hx : f x = some y) (hxs : xs.mapM f = some ys) :
    (x :: xs).mapM f = some (y :: ys) := by
  simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, hx, hxs,
    Option.bind_some]

theorem mapM_option_getElem?_bind {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ∀ (j : Nat),
      ys[j]? = xs[j]?.bind f := by
  intro xs
  induction xs with
  | nil =>
    intro ys h j
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; simp
  | cons x xs ih =>
    intro ys h j
    obtain ⟨y, ys', rfl, hx, hxs⟩ := mapM_option_cons_inv h
    cases j with
    | zero => simp [hx]
    | succ j => simpa using ih hxs j

theorem mapM_option_reverse {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → xs.reverse.mapM f = some ys.reverse := by
  intro xs
  induction xs with
  | nil => intro ys h; simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
           subst h; rfl
  | cons x xs ih =>
    intro ys h
    obtain ⟨y, ys', rfl, hx, hxs⟩ := mapM_option_cons_inv h
    simp only [List.reverse_cons, List.mapM_append, ih hxs, List.mapM_cons, List.mapM_nil, hx,
      Option.bind_eq_bind, Option.pure_def, Option.bind_some]

theorem mapM_option_snoc {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {x : α} {ys : List β}, (xs ++ [x]).mapM f = some ys →
      ∃ zs y, ys = zs ++ [y] ∧ xs.mapM f = some zs ∧ f x = some y := by
  intro xs
  induction xs with
  | nil =>
    intro x ys h
    simp only [List.nil_append, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def] at h
    cases hx : f x with
    | none => rw [hx] at h; simp at h
    | some y =>
      rw [hx] at h
      simp only [Option.bind_some, Option.some.injEq] at h
      subst h
      exact ⟨[], y, rfl, rfl, rfl⟩
  | cons a as ih =>
    intro x ys h
    simp only [List.cons_append, List.mapM_cons, Option.bind_eq_bind,
      Option.pure_def] at h
    cases ha : f a with
    | none => rw [ha] at h; simp at h
    | some b =>
      rw [ha] at h
      cases hr : (as ++ [x]).mapM f with
      | none => rw [hr] at h; simp at h
      | some rs =>
        rw [hr] at h
        simp only [Option.bind_some, Option.some.injEq] at h
        subst h
        obtain ⟨zs, y, rfl, hz, hy⟩ := ih hr
        refine ⟨b :: zs, y, rfl, ?_, hy⟩
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, ha, hz,
          Option.bind_some]

theorem mapM_option_append {α β : Type} {f : α → Option β} :
    ∀ {xs ys : List α} {a b : List β}, xs.mapM f = some a → ys.mapM f = some b →
      (xs ++ ys).mapM f = some (a ++ b) := by
  intro xs
  induction xs with
  | nil =>
    intro ys a b ha hb
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at ha
    subst ha; simpa using hb
  | cons x xs ih =>
    intro ys a b ha hb
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at ha
    cases hx : f x with
    | none => rw [hx] at ha; simp at ha
    | some y =>
      cases hxs : xs.mapM f with
      | none => rw [hx, hxs] at ha; simp at ha
      | some zs =>
        rw [hx, hxs] at ha
        simp only [Option.bind_some, Option.some.injEq] at ha
        subst ha
        simp only [List.cons_append, List.mapM_cons, Option.bind_eq_bind, Option.pure_def, hx,
          ih hxs hb, Option.bind_some]

theorem mapM_option_congr {α β : Type} {f g : α → Option β} (h : ∀ x, f x = g x)
    (xs : List α) : xs.mapM f = xs.mapM g := by
  rw [show f = g from funext h]

theorem mapM_option_nil_inv {α β : Type} {f : α → Option β} {ys : List β}
    (h : ([] : List α).mapM f = some ys) : ys = [] := by
  simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; exact h.symm

@[expose] def DExt {α β : Type} (d : Store → α → Option β) : Prop :=
  ∀ {st st' : Store}, Store.Ext st st' → ∀ x y, d st x = some y → d st' x = some y

theorem DExt.list {α β : Type} {d : Store → α → Option β} (h : DExt d) :
    DExt (fun st (xs : List α) => xs.mapM (d st)) :=
  fun hx xs ys hm => mapM_option_ext (fun x y => h hx x y) xs ys hm

theorem denote_ext' {st st' : Store} {h : Handle} {e : Expr}
    (hd : st.decodeE h = some e) (hx : Store.Ext st st') : st'.decodeE h = some e :=
  decodeE_ext hx hd

theorem denoteN_ext' {st st' : Store} {c : Handle} {x : ConLeche.Name}
    (hd : st.decodeN c = some x) (hx : Store.Ext st st') : st'.decodeN c = some x :=
  decodeN_ext hx hd

theorem denoteL_ext' {st st' : Store} {c : Handle} {u : Level}
    (hd : st.decodeL c = some u) (hx : Store.Ext st st') : st'.decodeL c = some u :=
  decodeL_ext hx hd

theorem denoteLs_ext' {st st' : Store} {c : Handle} {us : List Level}
    (hd : st.decodeLs c = some us) (hx : Store.Ext st st') : st'.decodeLs c = some us :=
  decodeLs_ext hx hd

theorem denoteCV_ext' {st st' : Store} {cv : CValH} {c : ConstantVal}
    (h : Store.decCV st cv = some c) (hx : Store.Ext st st') : Store.decCV st' cv = some c :=
  decCV_ext hx h

theorem denoteEList_ext' {st st' : Store} (hx : Store.Ext st st') :
    ∀ (rs : List Handle) (xs : List Expr),
      denoteEList st rs = some xs → denoteEList st' rs = some xs := by
  intro rs xs h
  rw [denoteEList_eq_mapM] at h ⊢
  exact mapM_option_ext (fun _ _ hd => decodeE_ext hx hd) rs xs h

theorem denoteNListE_ext' {st st' : Store} (hx : Store.Ext st st')
    (hs : List Handle) (xs : List ConLeche.Name)
    (h : denoteNList st hs = some xs) : denoteNList st' hs = some xs := by
  rw [denoteNList_eq_mapM] at h ⊢
  exact mapM_option_ext (fun _ _ hd => decodeN_ext hx hd) hs xs h

theorem denoteRules_ext' {st st' : Store} (hx : Store.Ext st st') :
    ∀ (rs : List RecRuleH) (xs : List RecRule),
      denoteRules st rs = some xs → denoteRules st' rs = some xs := by
  intro rs xs h
  rw [denoteRules_eq_mapM] at h ⊢
  exact mapM_option_ext (fun _ _ hd => decRule_ext hx hd) rs xs h

theorem dExt_denoteE : DExt Store.decodeE := fun hx _ _ h => denote_ext' h hx
theorem dExt_denoteCV : DExt Store.decCV := fun hx _ _ h => denoteCV_ext' h hx
theorem option_bind_ext {α β : Type} {o o' : Option α} {f : α → Option β} {y : β}
    (ho : ∀ a, o = some a → o' = some a) (h : o >>= f = some y) : o' >>= f = some y := by
  cases hc : o with
  | none => rw [hc] at h; exact nomatch h
  | some a => rw [hc] at h; rw [ho a hc]; exact h

/-! ## The block's shape -/

@[expose] def dCtor (st : Store) (c : CValH × Nat) : Option (ConstantVal × Nat) :=
  (Store.decCV st c.1).map (·, c.2)

@[expose] def dCtors (st : Store) (cs : List (CValH × Nat)) :
    Option (List (ConstantVal × Nat)) := cs.mapM (dCtor st)

@[expose] def dMember (st : Store) (m : Ind.MemberShape) : Option ConLeche.MemberShape := do
  let cvT ← Store.decCV st m.cvT
  let declared ← Store.decCV st m.declared
  let cs ← dCtors st m.ctors
  pure ⟨cvT, declared, m.nIdx, cs⟩

@[expose] def dRec (st : Store) (r : Ind.RecShape) : Option ConLeche.RecShape := do
  let cvR ← Store.decCV st r.cvR
  let rules ← denoteRules st r.rules
  pure ⟨cvR, r.rP, r.mI, r.tgt, rules, r.isK⟩

@[expose] def dShape (st : Store) (p : Ind.BlockShape) : Option ConLeche.BlockShape := do
  let members ← p.members.mapM (dMember st)
  let recs ← p.recs.mapM (dRec st)
  let elim ← Store.decodeN st p.elim
  let s ← Store.decodeL st p.resSort
  pure ⟨members, recs, p.nP, elim, s, p.large, p.isProp, p.flags⟩

theorem dCtor_ext : DExt dCtor := by
  intro st st' hx c y h
  simp only [dCtor, Option.map_eq_some_iff] at h ⊢
  obtain ⟨cv, hcv, rfl⟩ := h
  exact ⟨cv, denoteCV_ext' hcv hx, rfl⟩

theorem dCtors_ext : DExt dCtors := dCtor_ext.list

theorem dMember_ext : DExt dMember := by
  intro st st' hx m y h
  simp only [dMember] at h ⊢
  refine option_bind_ext (fun a ha => denoteCV_ext' ha hx) ?_
  cases hcv : Store.decCV st m.cvT with
  | none => rw [hcv] at h; exact nomatch h
  | some cv =>
    rw [hcv] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h ⊢
    refine option_bind_ext (fun a ha => denoteCV_ext' ha hx) ?_
    cases hdv : Store.decCV st m.declared with
    | none => rw [hdv] at h; exact nomatch h
    | some dv =>
      rw [hdv] at h
      simp only [Option.bind_eq_bind, Option.bind_some] at h ⊢
      exact option_bind_ext (fun a ha => dCtors_ext hx _ a ha) h

theorem dRec_ext : DExt dRec := by
  intro st st' hx r y h
  simp only [dRec] at h ⊢
  refine option_bind_ext (fun a ha => denoteCV_ext' ha hx) ?_
  cases hcv : Store.decCV st r.cvR with
  | none => rw [hcv] at h; exact nomatch h
  | some cv =>
    rw [hcv] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h ⊢
    exact option_bind_ext (fun a ha => denoteRules_ext' hx _ a ha) h

theorem dShape_ext : DExt dShape := by
  intro st st' hx p y h
  simp only [dShape] at h ⊢
  cases h1 : p.members.mapM (dMember st) with
  | none => rw [h1] at h; exact nomatch h
  | some ms =>
  cases h2 : p.recs.mapM (dRec st) with
  | none => rw [h1, h2] at h; exact nomatch h
  | some rs =>
  cases h3 : Store.decodeN st p.elim with
  | none => rw [h1, h2, h3] at h; exact nomatch h
  | some el =>
  cases h4 : Store.decodeL st p.resSort with
  | none => rw [h1, h2, h3, h4] at h; exact nomatch h
  | some s =>
  rw [h1, h2, h3, h4] at h
  rw [show p.members.mapM (dMember st') = some ms from dMember_ext.list hx _ _ h1,
    show p.recs.mapM (dRec st') = some rs from dRec_ext.list hx _ _ h2, denoteN_ext' h3 hx,
    denoteL_ext' h4 hx]
  exact h

/-! ## The positivity walk's records -/

@[expose] def kindOf : Ind.NestFieldKind → ConLeche.NestFieldKind
  | .ordinary => .ordinary
  | .recursive t => .recursive t
  | .reflexive t => .reflexive t
  | .inProgress => .inProgress
  | .nested r => .nested r

theorem kindOf_flat (k : Ind.NestFieldKind) :
    (kindOf k).flat = k.flat := by
  cases k <;> rfl

@[expose] def dKey (st : Store) (k : Ind.NestKey) : Option ConLeche.NestKey := do
  let c ← Store.decodeN st k.cname
  let us ← Store.decodeLs st k.lvls
  let ds ← denoteEList st k.ds
  pure ⟨c, us, ds⟩

@[expose] def dHole (st : Store) (h : Ind.NestHole) : Option ConLeche.NestHole :=
  (dKey st h.key).map fun k => ⟨k, h.base, h.nIdx⟩

@[expose] def dCtorNf (st : Store) (n : Ind.NestCtorNf) : Option ConLeche.NestCtorNf := do
  let c ← Store.decodeN st n.ctor
  let us ← Store.decodeLs st n.lvls
  let ds ← denoteEList st n.ds
  let ty ← Store.decodeE st n.ty
  pure ⟨c, us, ds, ty⟩

@[expose] def dState (st : Store) (ns : Ind.NestState) : Option ConLeche.NestState := do
  let keys ← ns.keys.toList.mapM (dKey st)
  let active ← ns.active.mapM (dKey st)
  let nfs ← ns.ctorNfs.toList.mapM (dCtorNf st)
  pure ⟨keys.toArray, active, nfs.toArray⟩

@[expose] def dProg (st : Store) (prog : List Ind.NestHole) : Option (List ConLeche.NestHole) :=
  (prog.mapM (dHole st)).map List.reverse

@[expose] def dCtx (st : Store) (find? : ConLeche.Name → Option ConstantInfo)
    (c : Ind.NestCtx) : Option ConLeche.NestCtx := do
  let names ← denoteNList st c.names
  let lps ← denoteNList st c.lps
  let params ← denoteEList st c.params
  let sort ← Store.decodeL st c.sort
  let formers ← c.formers.mapM (Store.decCV st)
  let lvls ← Store.decodeLs st c.lvls
  if lvls = lps.map .param then
    pure ⟨names, lps, c.nP, c.nIdxs, params, sort, find?, formers, c.bound⟩
  else none

theorem dKey_ext : DExt dKey := by
  intro st st' hx k y h
  simp only [dKey] at h ⊢
  cases h1 : Store.decodeN st k.cname with
  | none => rw [h1] at h; exact nomatch h
  | some c =>
  cases h2 : Store.decodeLs st k.lvls with
  | none => rw [h1, h2] at h; exact nomatch h
  | some us =>
  cases h3 : denoteEList st k.ds with
  | none => rw [h1, h2, h3] at h; exact nomatch h
  | some ds =>
  rw [h1, h2, h3] at h
  rw [denoteN_ext' h1 hx, denoteLs_ext' h2 hx, denoteEList_ext' hx _ _ h3]
  exact h

theorem dHole_ext : DExt dHole := by
  intro st st' hx k y h
  simp only [dHole, Option.map_eq_some_iff] at h ⊢
  obtain ⟨q, hq, rfl⟩ := h
  exact ⟨q, dKey_ext hx _ _ hq, rfl⟩

theorem dCtorNf_ext : DExt dCtorNf := by
  intro st st' hx k y h
  simp only [dCtorNf] at h ⊢
  cases h1 : Store.decodeN st k.ctor with
  | none => rw [h1] at h; exact nomatch h
  | some c =>
  cases h2 : Store.decodeLs st k.lvls with
  | none => rw [h1, h2] at h; exact nomatch h
  | some us =>
  cases h3 : denoteEList st k.ds with
  | none => rw [h1, h2, h3] at h; exact nomatch h
  | some ds =>
  cases h4 : Store.decodeE st k.ty with
  | none => rw [h1, h2, h3, h4] at h; exact nomatch h
  | some ty =>
  rw [h1, h2, h3, h4] at h
  rw [denoteN_ext' h1 hx, denoteLs_ext' h2 hx, denoteEList_ext' hx _ _ h3, denote_ext' h4 hx]
  exact h

theorem dState_ext : DExt dState := by
  intro st st' hx k y h
  simp only [dState] at h ⊢
  cases h1 : k.keys.toList.mapM (dKey st) with
  | none => rw [h1] at h; exact nomatch h
  | some a =>
  cases h2 : k.active.mapM (dKey st) with
  | none => rw [h1, h2] at h; exact nomatch h
  | some b =>
  cases h3 : k.ctorNfs.toList.mapM (dCtorNf st) with
  | none => rw [h1, h2, h3] at h; exact nomatch h
  | some c =>
  rw [h1, h2, h3] at h
  rw [show k.keys.toList.mapM (dKey st') = some a from dKey_ext.list hx _ _ h1,
    show k.active.mapM (dKey st') = some b from dKey_ext.list hx _ _ h2,
    show k.ctorNfs.toList.mapM (dCtorNf st') = some c from dCtorNf_ext.list hx _ _ h3]
  exact h

theorem dProg_ext : DExt dProg := by
  intro st st' hx k y h
  simp only [dProg, Option.map_eq_some_iff] at h ⊢
  obtain ⟨q, hq, rfl⟩ := h
  exact ⟨q, dHole_ext.list hx _ _ hq, rfl⟩

theorem dCtx_ext (find? : ConLeche.Name → Option ConstantInfo) :
    DExt (fun st c => dCtx st find? c) := by
  intro st st' hx k y h
  simp only [dCtx] at h ⊢
  cases h1 : denoteNList st k.names with
  | none => rw [h1] at h; exact nomatch h
  | some a =>
  cases h2 : denoteNList st k.lps with
  | none => rw [h1, h2] at h; exact nomatch h
  | some b =>
  cases h3 : denoteEList st k.params with
  | none => rw [h1, h2, h3] at h; exact nomatch h
  | some c =>
  cases h4 : Store.decodeL st k.sort with
  | none => rw [h1, h2, h3, h4] at h; exact nomatch h
  | some s =>
  cases h6 : k.formers.mapM (Store.decCV st) with
  | none => rw [h1, h2, h3, h4, h6] at h; exact nomatch h
  | some f =>
  cases h5 : Store.decodeLs st k.lvls with
  | none => rw [h1, h2, h3, h4, h6, h5] at h; exact nomatch h
  | some l =>
  rw [h1, h2, h3, h4, h6, h5] at h
  rw [denoteNListE_ext' hx _ _ h1, denoteNListE_ext' hx _ _ h2, denoteEList_ext' hx _ _ h3,
    denoteL_ext' h4 hx,
    show k.formers.mapM (Store.decCV st') = some f from dExt_denoteCV.list hx _ _ h6,
    denoteLs_ext' h5 hx]
  exact h

/-! ## The shape records, inverted -/

theorem dShape_inv {st : Store} {p : Ind.BlockShape} {pP : ConLeche.BlockShape}
    (h : dShape st p = some pP) :
    p.members.mapM (dMember st) = some pP.members ∧ p.recs.mapM (dRec st) = some pP.recs ∧
      p.nP = pP.nP ∧ Store.decodeN st p.elim = some pP.elim ∧
      Store.decodeL st p.resSort = some pP.resSort ∧ p.large = pP.large ∧
      p.isProp = pP.isProp := by
  simp only [dShape] at h
  cases h1 : p.members.mapM (dMember st) with
  | none => rw [h1] at h; exact nomatch h
  | some ms =>
  cases h2 : p.recs.mapM (dRec st) with
  | none => rw [h1, h2] at h; exact nomatch h
  | some rs =>
  cases h3 : Store.decodeN st p.elim with
  | none => rw [h1, h2, h3] at h; exact nomatch h
  | some el =>
  cases h4 : Store.decodeL st p.resSort with
  | none => rw [h1, h2, h3, h4] at h; exact nomatch h
  | some so =>
  rw [h1, h2, h3, h4] at h
  obtain rfl := (Option.some.inj h).symm
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem dShape_flags {st : Store} {p : Ind.BlockShape} {pP : ConLeche.BlockShape}
    (h : dShape st p = some pP) : p.flags = pP.flags := by
  simp only [dShape] at h
  cases h1 : p.members.mapM (dMember st) with
  | none => rw [h1] at h; exact nomatch h
  | some ms =>
  cases h2 : p.recs.mapM (dRec st) with
  | none => rw [h1, h2] at h; exact nomatch h
  | some rs =>
  cases h3 : Store.decodeN st p.elim with
  | none => rw [h1, h2, h3] at h; exact nomatch h
  | some el =>
  cases h4 : Store.decodeL st p.resSort with
  | none => rw [h1, h2, h3, h4] at h; exact nomatch h
  | some so =>
  rw [h1, h2, h3, h4] at h
  obtain rfl := (Option.some.inj h).symm
  rfl

theorem dMember_inv {st : Store} {m : Ind.MemberShape} {mP : ConLeche.MemberShape}
    (h : dMember st m = some mP) :
    Store.decCV st m.cvT = some mP.cvT ∧ m.nIdx = mP.nIdx ∧
      dCtors st m.ctors = some mP.ctors ∧
      Store.decCV st m.declared = some mP.declared := by
  simp only [dMember] at h
  cases h1 : Store.decCV st m.cvT with
  | none => rw [h1] at h; exact nomatch h
  | some cv =>
  cases h3 : Store.decCV st m.declared with
  | none => rw [h1, h3] at h; exact nomatch h
  | some dv =>
  cases h2 : dCtors st m.ctors with
  | none => rw [h1, h3, h2] at h; exact nomatch h
  | some cs =>
  rw [h1, h3, h2] at h
  obtain rfl := (Option.some.inj h).symm
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem dRec_inv {st : Store} {r : Ind.RecShape} {rP : ConLeche.RecShape}
    (h : dRec st r = some rP) :
    Store.decCV st r.cvR = some rP.cvR ∧ r.rP = rP.rP ∧ r.mI = rP.mI ∧
      r.tgt = rP.tgt ∧ denoteRules st r.rules = some rP.rules ∧ r.isK = rP.isK := by
  simp only [dRec] at h
  cases h1 : Store.decCV st r.cvR with
  | none => rw [h1] at h; exact nomatch h
  | some cv =>
  cases h2 : denoteRules st r.rules with
  | none => rw [h1, h2] at h; exact nomatch h
  | some rh =>
  rw [h1, h2] at h
  obtain rfl := (Option.some.inj h).symm
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end ConLecheX86.Link.Ind
