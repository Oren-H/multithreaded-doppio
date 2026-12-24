-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module
public import ConLecheX86.M4b.Proof.Rel
public import ConLecheX86.M4b.Proof.Run
public import ConLecheX86.M4b.Proof.Frame
public import ConLecheX86.M4b.Proof.Compat
public import ConLecheX86.M4b.Proof.Sk.Need
public import ConLecheX86.M3a.LiftLink

@[expose] public section

namespace ConLecheX86.Link.Ind

set_option autoImplicit false
set_option linter.unusedSectionVars false

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Ind

variable {σ : Type} [IndCtx σ] [IndLaw σ] {Pf : Env}

/-! ## The memo invariant -/

def LooseMemoOK (tbl : Std.HashMap (Handle × Nat) Bool) (st : Store) : Prop :=
  ∀ (k : Handle × Nat) (r : Bool), tbl[k]? = some r →
    ∃ e, Store.decodeE st k.1 = some e ∧ r = Expr.hasLooseBVarB k.2 e

theorem LooseMemoOK.empty {st : Store} : LooseMemoOK ∅ st := by
  intro k r h; simp at h

theorem LooseMemoOK.insert {tbl : Std.HashMap (Handle × Nat) Bool} {st : Store}
    (hm : LooseMemoOK tbl st) {h : Handle} {i : Nat} {hP : Expr} {r : Bool}
    (hd : Store.decodeE st h = some hP) (heq : r = Expr.hasLooseBVarB i hP) :
    LooseMemoOK (tbl.insert (h, i) r) st := by
  intro k r' hk
  rw [Std.HashMap.getElem?_insert] at hk
  split at hk
  · rename_i hbeq
    cases hk
    rw [← eq_of_beq hbeq]
    exact ⟨hP, hd, heq⟩
  · exact hm k r' hk

theorem getStore_ok' {s s' : σ} {st : Store}
    (h : (Ind.getStore : AM σ Store) s = .ok (st, s')) : st = IndCtx.store s ∧ s' = s := by
  have he : ((IndCtx.store s, s) : Store × σ) = (st, s') := Except.ok.inj h
  exact ⟨(congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩

theorem setStore_ok' {s s' : σ} {st : Store} {u : Unit}
    (h : (Ind.setStore st : AM σ Unit) s = .ok (u, s')) : s' = IndCtx.setStore s st :=
  AM.modify_ok h

/-- the pure-grade frame of a store replacement that only GREW the store. -/
theorem PStep.ofGrows' {s : σ} {st' : Store} (hok : StateOK s) (hg : Kept.Grows (IndCtx.store s) st')
    (hwf : st'.WF) : PStep s (IndCtx.setStore s st') := by
  have hst : IndCtx.store (IndCtx.setStore s st') = st' := (hI (σ := σ)).store_set s st'
  refine ⟨⟨by rw [hst]; exact hwf, by rw [hst]; exact hg.ext.ctx.trans hok.ctx⟩, by rw [hst]; exact hg.ext, fun P env V hk => ?_⟩
  exact (hI (σ := σ)).grow hk hg hwf

/-- con-ron `intern_run` (model form): an accepting intern is M1's `Store.intern` at the state's
store, and a pure-grade step. -/
theorem intern_run'_sp {s s' : σ} {v : Node} {h : Handle} (hok : StateOK s)
    (hk : (IndCtx.store s).KidsOK v) (hrun : Ind.intern v s = .ok (h, s')) :
    (IndCtx.store s).intern v = some (h, IndCtx.store s') ∧ PStep s s' := by
  unfold Ind.intern at hrun
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨hst1, hs1⟩ := getStore_ok' h1
  rw [hst1, hs1] at h2
  revert h2
  cases hi : (IndCtx.store s).intern v with
  | none => intro h2; exact absurd h2 (fun hc => AM.fail_ok hc)
  | some p =>
    obtain ⟨h₀, st'⟩ := p
    intro h2
    obtain ⟨u, s₂, h3, h4⟩ := AM.bind_ok h2
    have e2 := setStore_ok' h3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    subst e2
    have hst : IndCtx.store (IndCtx.setStore s st') = st' := (hI (σ := σ)).store_set s st'
    obtain ⟨hwf', -, -, -⟩ := intern_spec hok.wf hk hi
    exact ⟨by rw [hst], PStep.ofGrows' hok (Kept.intern_grows hok.wf hk hi) hwf'⟩

theorem internBVarE_run' {s s' : σ} {i : Nat} {h : Handle} (hok : StateOK s)
    (hrun : (Ind.internE (.bvar i) : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.bvar i) := by
  obtain ⟨hi, hp⟩ := intern_run'_sp (v := .e (.bvar i)) hok trivial hrun
  exact ⟨hp, (mkBVar_spec hok.wf hi).2.2⟩

theorem internConstE_run'_sp {s s' : σ} {n us h : Handle} {nn : ConLeche.Name} {lus : List Level}
    (hok : StateOK s) (hn : (IndCtx.store s).decodeN n = some nn)
    (hus : (IndCtx.store s).decodeLs us = some lus)
    (hrun : (Ind.internE (.const n us) : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.const nn lus) := by
  obtain ⟨hi, hp⟩ := intern_run'_sp (v := .e (.const n us)) hok
    (by simp only [Store.KidsOK, hn, hus, Option.isSome_some, and_self]) hrun
  exact ⟨hp, (mkConst_spec hok.wf hn hus hi).2.2⟩

theorem internProjE_run'_sp {s s' : σ} {n e h : Handle} {j : Nat} {nn : ConLeche.Name} {ee : Expr}
    (hok : StateOK s) (hn : (IndCtx.store s).decodeN n = some nn)
    (he : (IndCtx.store s).decodeE e = some ee)
    (hrun : (Ind.internE (.proj n j e) : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.proj nn j ee) := by
  obtain ⟨hi, hp⟩ := intern_run'_sp (v := .e (.proj n j e)) hok
    (by simp only [Store.KidsOK, hn, he, Option.isSome_some, and_self]) hrun
  exact ⟨hp, (mkProj_spec hok.wf hn he hi).2.2⟩

theorem internParamL_run' {s s' : σ} {n h : Handle} {nn : ConLeche.Name} (hok : StateOK s)
    (hn : (IndCtx.store s).decodeN n = some nn)
    (hrun : (Ind.internLNode (.param n) : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeL h = some (.param nn) := by
  obtain ⟨hi, hp⟩ := intern_run'_sp (v := .l (.param n)) hok
    (by simp only [Store.KidsOK, hn, Option.isSome_some]) hrun
  exact ⟨hp, (mkLParam_spec hok.wf hn hi).2.2⟩

theorem internZeroL_run' {s s' : σ} {h : Handle} (hok : StateOK s)
    (hrun : (Ind.internLNode .zero : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeL h = some .zero := by
  obtain ⟨hi, hp⟩ := intern_run'_sp (v := .l .zero) hok trivial hrun
  exact ⟨hp, (mkLZero_spec hok.wf hi).2.2⟩

/-- Compat's `denoteLList` is M1's `decodeLList`. -/
theorem denoteLList_eq_decodeLList' (st : Store) :
    ∀ hs : List Handle, denoteLList st hs = st.decodeLList hs
  | [] => rfl
  | h :: hs => by
    simp only [denoteLList, Store.decodeLList, denoteLList_eq_decodeLList' st hs]
    cases st.decodeL h <;> cases st.decodeLList hs <;> rfl

theorem internLsNode_run' {s s' : σ} {hs : List Handle} {h : Handle} {lus : List Level}
    (hok : StateOK s) (hd : denoteLList (IndCtx.store s) hs = some lus)
    (hrun : (Ind.internLsNode hs : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeLs h = some lus := by
  rw [denoteLList_eq_decodeLList'] at hd
  have hk : (IndCtx.store s).KidsOK (.ls hs) := by
    have h0 := decodeLList_isSome (IndCtx.store s) hs
    rw [hd] at h0
    exact List.all_eq_true.mp h0.symm
  obtain ⟨hi, hp⟩ := intern_run'_sp (v := .ls hs) hok hk hrun
  exact ⟨hp, (internLs_spec hok.wf hd hi).2.2⟩

/-! ### The list denotations -/

/-- `List.mapM` in `Option` carries over along a pointwise implication. -/
theorem mapM_some_mono' {α β : Type} {f g : α → Option β}
    (hfg : ∀ a b, f a = some b → g a = some b) :
    ∀ {l : List α} {L : List β}, l.mapM f = some L → l.mapM g = some L
  | [], _, h => h
  | a :: l, L, h => by
    rw [List.mapM_cons] at h ⊢
    cases hfa : f a with
    | none => rw [hfa] at h; exact nomatch h
    | some b =>
      cases hl : l.mapM f with
      | none => rw [hfa, hl] at h; exact nomatch h
      | some bs =>
        rw [hfa, hl] at h
        rw [hfg a b hfa, mapM_some_mono' hfg hl]
        exact h

theorem denoteNList_ext' {st st' : Store} (hx : st.Ext st') {hs : List Handle}
    {ns : List ConLeche.Name} (hd : denoteNList st hs = some ns) : denoteNList st' hs = some ns := by
  rw [denoteNList_eq_mapM] at hd ⊢
  exact mapM_some_mono' (fun _ _ h => decodeN_ext hx h) hd

theorem denoteLList_ext' {st st' : Store} (hx : st.Ext st') {hs : List Handle}
    {us : List Level} (hd : denoteLList st hs = some us) : denoteLList st' hs = some us := by
  rw [denoteLList_eq_mapM] at hd ⊢
  exact mapM_some_mono' (fun _ _ h => decodeL_ext hx h) hd

theorem denoteEList_ext'_sp {st st' : Store} (hx : st.Ext st') {hs : List Handle}
    {es : List Expr} (hd : denoteEList st hs = some es) : denoteEList st' hs = some es := by
  rw [denoteEList_eq_mapM] at hd ⊢
  exact mapM_some_mono' (fun _ _ h => decodeE_ext hx h) hd

theorem denoteEList_cons' {st : Store} {h : Handle} {hs : List Handle} {x : Expr}
    {xs : List Expr} (h1 : st.decodeE h = some x) (h2 : denoteEList st hs = some xs) :
    denoteEList st (h :: hs) = some (x :: xs) := by
  simp only [denoteEList, h1, h2]

theorem denoteEList_cons_inv' {st : Store} {h : Handle} {hs : List Handle} {L : List Expr}
    (hd : denoteEList st (h :: hs) = some L) :
    ∃ x xs, st.decodeE h = some x ∧ denoteEList st hs = some xs ∧ L = x :: xs := by
  simp only [denoteEList] at hd
  revert hd
  cases h1 : st.decodeE h with
  | none => intro hd; exact nomatch hd
  | some x =>
    cases h2 : denoteEList st hs with
    | none => intro hd; exact nomatch hd
    | some xs => intro hd; exact ⟨x, xs, rfl, rfl, (Option.some.inj hd).symm⟩

theorem denoteEList_nil_inv' {st : Store} {L : List Expr} (hd : denoteEList st [] = some L) :
    L = [] := (Option.some.inj hd).symm

theorem denoteEList_len' {st : Store} :
    ∀ {hs : List Handle} {L : List Expr}, denoteEList st hs = some L → hs.length = L.length
  | [], L, hd => by rw [denoteEList_nil_inv' hd]; rfl
  | h :: hs, L, hd => by
    obtain ⟨x, xs, -, h2, rfl⟩ := denoteEList_cons_inv' hd
    simp only [List.length_cons, denoteEList_len' h2]

theorem denoteEList_append' {st : Store} :
    ∀ {l₁ l₂ : List Handle} {L₁ L₂ : List Expr}, denoteEList st l₁ = some L₁ →
      denoteEList st l₂ = some L₂ → denoteEList st (l₁ ++ l₂) = some (L₁ ++ L₂)
  | [], _, L₁, _, h1, h2 => by rw [denoteEList_nil_inv' h1]; exact h2
  | h :: hs, _, L₁, _, h1, h2 => by
    obtain ⟨x, xs, hx, hxs, rfl⟩ := denoteEList_cons_inv' h1
    exact denoteEList_cons' hx (denoteEList_append' hxs h2)

theorem denoteEList_snoc' {st : Store} {l : List Handle} {L : List Expr} {a : Handle} {x : Expr}
    (hl : denoteEList st l = some L) (ha : st.decodeE a = some x) :
    denoteEList st (l ++ [a]) = some (L ++ [x]) :=
  denoteEList_append' hl (denoteEList_cons' ha rfl)

theorem denoteEList_take' {st : Store} :
    ∀ {hs : List Handle} {L : List Expr}, denoteEList st hs = some L →
      ∀ n, denoteEList st (hs.take n) = some (L.take n)
  | [], L, hd, n => by rw [denoteEList_nil_inv' hd]; simp only [List.take_nil]; rfl
  | h :: hs, L, hd, n => by
    obtain ⟨x, xs, hx, hxs, rfl⟩ := denoteEList_cons_inv' hd
    cases n with
    | zero => rfl
    | succ n => exact denoteEList_cons' hx (denoteEList_take' hxs n)

theorem denoteEList_reverse' {st : Store} :
    ∀ {hs : List Handle} {L : List Expr}, denoteEList st hs = some L →
      denoteEList st hs.reverse = some L.reverse
  | [], L, hd => by rw [denoteEList_nil_inv' hd]; rfl
  | h :: hs, L, hd => by
    obtain ⟨x, xs, hx, hxs, rfl⟩ := denoteEList_cons_inv' hd
    simp only [List.reverse_cons]
    exact denoteEList_snoc' (denoteEList_reverse' hxs) hx

theorem denoteEList_getElem' {st : Store} :
    ∀ {hs : List Handle} {L : List Expr}, denoteEList st hs = some L →
      ∀ (i : Nat) (h₁ : i < hs.length) (h₂ : i < L.length), st.decodeE hs[i] = some L[i]
  | [], _, _, i, h₁, _ => absurd h₁ (Nat.not_lt_zero _)
  | h :: hs, L, hd, i, h₁, h₂ => by
    obtain ⟨x, xs, hx, hxs, rfl⟩ := denoteEList_cons_inv' hd
    cases i with
    | zero => exact hx
    | succ i =>
      exact denoteEList_getElem' hxs i (Nat.lt_of_succ_lt_succ h₁) (Nat.lt_of_succ_lt_succ h₂)

/-- the list denotation is injective on a well-formed store (M1's `decodeE_inj`, pointwise). -/
theorem denoteEList_inj' {st : Store} (hwf : st.WF) :
    ∀ {l₁ l₂ : List Handle} {L : List Expr}, denoteEList st l₁ = some L →
      denoteEList st l₂ = some L → l₁ = l₂
  | [], l₂, L, h1, h2 => by
    rw [denoteEList_nil_inv' h1] at h2
    cases l₂ with
    | nil => rfl
    | cons b bs =>
      obtain ⟨_, _, _, _, hc⟩ := denoteEList_cons_inv' h2
      exact nomatch hc
  | a :: as, l₂, L, h1, h2 => by
    obtain ⟨x, xs, hx, hxs, rfl⟩ := denoteEList_cons_inv' h1
    cases l₂ with
    | nil => exact nomatch (denoteEList_nil_inv' h2)
    | cons b bs =>
      obtain ⟨y, ys, hy, hys, he⟩ := denoteEList_cons_inv' h2
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      rw [decodeE_inj hwf hx hy, denoteEList_inj' hwf hxs hys]

/-- con-ron `beq_of_denoteEList` (model form): on a well-formed store, con-leche's `==` on decoded
expression lists is the handle-list compare. -/
theorem beq_of_denoteEList'_sp {st : Store} (hwf : st.WF) {l₁ l₂ : List Handle}
    {L₁ L₂ : List Expr} (h1 : denoteEList st l₁ = some L₁) (h2 : denoteEList st l₂ = some L₂) :
    (L₁ == L₂) = (l₁ == l₂) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · rintro rfl; exact denoteEList_inj' hwf h1 h2
  · rintro rfl; rw [h1] at h2; exact Option.some.inj h2

/-! ### The views -/

/-- the kind tag of an expression node (`Ind.tagOf`'s answer). -/
def tagN' : NodeE → ETag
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

theorem view_run'_sp {s s' : σ} {h : Handle} {v : NodeE}
    (hrun : (Ind.view h : AM σ NodeE) s = .ok (v, s')) :
    s' = s ∧ (IndCtx.store s).viewE? h = some v := by
  unfold Ind.view at hrun
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨hst1, hs1⟩ := getStore_ok' h1
  rw [hst1, hs1] at h2
  revert h2
  cases hv : (IndCtx.store s).viewE? h with
  | none => intro h2; exact absurd h2 (fun hc => AM.fail_ok hc)
  | some w => intro h2; obtain ⟨rfl, rfl⟩ := AM.pure_ok h2; exact ⟨rfl, rfl⟩

theorem tagOf_run'_sp {s s' : σ} {h : Handle} {t : ETag}
    (hrun : (Ind.tagOf h : AM σ ETag) s = .ok (t, s')) :
    s' = s ∧ ∃ w, (IndCtx.store s).viewE? h = some w ∧ t = tagN' w := by
  unfold Ind.tagOf at hrun
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨hst1, hs1⟩ := getStore_ok' h1
  rw [hst1, hs1] at h2
  revert h2
  cases hv : (IndCtx.store s).viewE? h with
  | none => intro h2; exact absurd h2 (fun hc => AM.fail_ok hc)
  | some w =>
    intro h2
    cases w <;> (obtain ⟨rfl, rfl⟩ := AM.pure_ok h2; exact ⟨rfl, _, rfl, rfl⟩)

theorem viewApp_run'_sp {s s' : σ} {h : Handle} {o : Option (Handle × Handle)}
    (hrun : (Ind.viewApp h : AM σ (Option (Handle × Handle))) s = .ok (o, s')) :
    s' = s ∧ o = (match (IndCtx.store s).viewE? h with
      | some (.app f a) => some (f, a) | _ => none) := by
  unfold Ind.viewApp at hrun
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨hst1, hs1⟩ := getStore_ok' h1
  rw [hst1, hs1] at h2
  revert h2
  cases hv : (IndCtx.store s).viewE? h with
  | none => intro h2; obtain ⟨rfl, rfl⟩ := AM.pure_ok h2; exact ⟨rfl, rfl⟩
  | some w =>
    cases w <;> (intro h2; obtain ⟨rfl, rfl⟩ := AM.pure_ok h2; exact ⟨rfl, rfl⟩)

theorem viewBind_run'_sp {s s' : σ} {h : Handle} {o : Option (Handle × Handle)}
    (hrun : (Ind.viewBind h : AM σ (Option (Handle × Handle))) s = .ok (o, s')) :
    s' = s ∧ o = (match (IndCtx.store s).viewE? h with
      | some (.lam t b) => some (t, b) | some (.forallE t b) => some (t, b) | _ => none) := by
  unfold Ind.viewBind at hrun
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨hst1, hs1⟩ := getStore_ok' h1
  rw [hst1, hs1] at h2
  revert h2
  cases hv : (IndCtx.store s).viewE? h with
  | none => intro h2; obtain ⟨rfl, rfl⟩ := AM.pure_ok h2; exact ⟨rfl, rfl⟩
  | some w =>
    cases w <;> (intro h2; obtain ⟨rfl, rfl⟩ := AM.pure_ok h2; exact ⟨rfl, rfl⟩)

/-! ### A decode under a view (M1's `decodeE_of_view`, by shape) -/

theorem decV_bvar' {st : Store} (hwf : st.WF) {h : Handle} {j : Nat} {e : Expr}
    (hv : st.viewE? h = some (.bvar j)) (hd : st.decodeE h = some e) : e = .bvar j := by
  have h0 := decodeE_of_view hwf hv
  rw [hd] at h0
  exact Option.some.inj h0

theorem decV_fvar' {st : Store} (hwf : st.WF) {h : Handle} {k : Nat} {ty : Handle} {e : Expr}
    (hv : st.viewE? h = some (.fvar k ty)) (hd : st.decodeE h = some e) :
    ∃ t, e = .fvar (Store.numIn st.ctx h k) t := by
  have h0 := decodeE_of_view hwf hv
  rw [hd] at h0
  obtain ⟨t, -, ht⟩ := Option.map_eq_some_iff.1 h0.symm
  exact ⟨t, ht.symm⟩

theorem decV_sort' {st : Store} (hwf : st.WF) {h : Handle} {u : Handle} {e : Expr}
    (hv : st.viewE? h = some (.sort u)) (hd : st.decodeE h = some e) :
    ∃ l, e = .sort l := by
  have h0 := decodeE_of_view hwf hv
  rw [hd] at h0
  obtain ⟨l, -, hl⟩ := Option.map_eq_some_iff.1 h0.symm
  exact ⟨l, hl.symm⟩

theorem decV_const' {st : Store} (hwf : st.WF) {h : Handle} {n us : Handle} {e : Expr}
    (hv : st.viewE? h = some (.const n us)) (hd : st.decodeE h = some e) :
    ∃ nn lus, e = .const nn lus := by
  have h0 := decodeE_of_view hwf hv
  rw [hd] at h0
  obtain ⟨x, y, -, -, hxy⟩ := opt2_eq_some.1 h0.symm
  exact ⟨x, y, hxy.symm⟩

theorem decV_natLit' {st : Store} (hwf : st.WF) {h : Handle} {n : Nat} {e : Expr}
    (hv : st.viewE? h = some (.natLit n)) (hd : st.decodeE h = some e) :
    e = .lit (.natVal n) := by
  have h0 := decodeE_of_view hwf hv
  rw [hd] at h0
  exact Option.some.inj h0

theorem decV_strLit' {st : Store} (hwf : st.WF) {h : Handle} {x : Handle} {e : Expr}
    (hv : st.viewE? h = some (.strLit x)) (hd : st.decodeE h = some e) :
    ∃ l, e = .lit l := by
  obtain ⟨l, -, h⟩ := decodeE_bytesLit hv hd
  exact ⟨l, h⟩

theorem decV_app' {st : Store} (hwf : st.WF) {h f a : Handle} {e : Expr}
    (hv : st.viewE? h = some (.app f a)) (hd : st.decodeE h = some e) :
    ∃ ef ea, e = .app ef ea ∧ st.decodeE f = some ef ∧ st.decodeE a = some ea := by
  have h0 := decodeE_of_view hwf hv
  rw [hd] at h0
  obtain ⟨x, y, hx, hy, hxy⟩ := opt2_eq_some.1 h0.symm
  exact ⟨x, y, hxy.symm, hx, hy⟩

theorem decV_lam' {st : Store} (hwf : st.WF) {h ty b : Handle} {e : Expr}
    (hv : st.viewE? h = some (.lam ty b)) (hd : st.decodeE h = some e) :
    ∃ et eb, e = .lam et eb ∧ st.decodeE ty = some et ∧ st.decodeE b = some eb := by
  have h0 := decodeE_of_view hwf hv
  rw [hd] at h0
  obtain ⟨x, y, hx, hy, hxy⟩ := opt2_eq_some.1 h0.symm
  exact ⟨x, y, hxy.symm, hx, hy⟩

theorem decV_forallE' {st : Store} (hwf : st.WF) {h ty b : Handle} {e : Expr}
    (hv : st.viewE? h = some (.forallE ty b)) (hd : st.decodeE h = some e) :
    ∃ et eb, e = .forallE et eb ∧ st.decodeE ty = some et ∧ st.decodeE b = some eb := by
  have h0 := decodeE_of_view hwf hv
  rw [hd] at h0
  obtain ⟨x, y, hx, hy, hxy⟩ := opt2_eq_some.1 h0.symm
  exact ⟨x, y, hxy.symm, hx, hy⟩

theorem decV_letE' {st : Store} (hwf : st.WF) {h ty v b : Handle} {e : Expr}
    (hv : st.viewE? h = some (.letE ty v b)) (hd : st.decodeE h = some e) :
    ∃ et ev eb, e = .letE et ev eb ∧ st.decodeE ty = some et ∧ st.decodeE v = some ev ∧
      st.decodeE b = some eb := by
  have h0 := decodeE_of_view hwf hv
  rw [hd] at h0
  obtain ⟨x, y, z, hx, hy, hz, hxyz⟩ := opt3_eq_some.1 h0.symm
  exact ⟨x, y, z, hxyz.symm, hx, hy, hz⟩

theorem decV_proj' {st : Store} (hwf : st.WF) {h sn sub : Handle} {k : Nat} {e : Expr}
    (hv : st.viewE? h = some (.proj sn k sub)) (hd : st.decodeE h = some e) :
    ∃ nn es, e = .proj nn k es ∧ st.decodeE sub = some es := by
  have h0 := decodeE_of_view hwf hv
  rw [hd] at h0
  obtain ⟨x, y, -, hy, hxy⟩ := opt2_eq_some.1 h0.symm
  exact ⟨x, y, hxy.symm, hy⟩

/-! ### The spine walks -/

/-- con-ron `getAppFn_run` (model form): a read-only walk; the answer decodes to the spine's
head. -/
theorem getAppFn_run' : ∀ (fuel : Nat) {s s' : σ} {h r : Handle} {e : Expr}, StateOK s →
    (IndCtx.store s).decodeE h = some e → Ind.getAppFn fuel h s = .ok (r, s') →
    s' = s ∧ (IndCtx.store s).decodeE r = some e.getAppFn := by
  intro fuel
  induction fuel with
  | zero => intro s s' h r e _ _ hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | succ fuel ih =>
    intro s s' h r e hok hd hrun
    rw [Ind.getAppFn] at hrun
    obtain ⟨t, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨rfl, w, hw, rfl⟩ := tagOf_run'_sp h1
    split at h2
    · rename_i htag
      obtain ⟨o, s₂, h3, h4⟩ := AM.bind_ok h2
      obtain ⟨rfl, ho⟩ := viewApp_run'_sp h3
      cases w <;> simp only [tagN', beq_self_eq_true] at htag
      all_goals first
        | (exact absurd htag (by decide))
        | skip
      rename_i f a
      rw [hw] at ho
      subst ho
      obtain ⟨ef, ea, rfl, hf, -⟩ := decV_app' hok.wf hw hd
      simp only [Expr.getAppFn]
      exact ih hok hf h4
    · rename_i htag
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      refine ⟨rfl, ?_⟩
      rw [hd]
      cases e with
      | app ef ea =>
        obtain ⟨f, a, hv, -⟩ := decodeE_app_inv hd
        rw [hv] at hw
        cases Option.some.inj hw
        exact absurd rfl htag
      | _ => rfl

/-- con-ron `getAppArgs_run` (model form): a read-only walk; the answer denotes the spine's
arguments. -/
theorem getAppArgs_run' : ∀ (fuel : Nat) {s s' : σ} {h : Handle} {r : List Handle} {e : Expr},
    StateOK s → (IndCtx.store s).decodeE h = some e → Ind.getAppArgs fuel h s = .ok (r, s') →
    s' = s ∧ denoteEList (IndCtx.store s) r = some e.getAppArgs := by
  intro fuel
  induction fuel with
  | zero => intro s s' h r e _ _ hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | succ fuel ih =>
    intro s s' h r e hok hd hrun
    rw [Ind.getAppArgs] at hrun
    obtain ⟨t, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨rfl, w, hw, rfl⟩ := tagOf_run'_sp h1
    split at h2
    · rename_i htag
      obtain ⟨o, s₂, h3, h4⟩ := AM.bind_ok h2
      obtain ⟨rfl, ho⟩ := viewApp_run'_sp h3
      cases w <;> simp only [tagN', beq_self_eq_true] at htag
      all_goals first
        | (exact absurd htag (by decide))
        | skip
      rename_i f a
      rw [hw] at ho
      subst ho
      obtain ⟨ef, ea, rfl, hf, ha⟩ := decV_app' hok.wf hw hd
      obtain ⟨as, s₃, h5, h6⟩ := AM.bind_ok h4
      obtain ⟨rfl, has⟩ := ih hok hf h5
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h6
      exact ⟨rfl, denoteEList_snoc' has ha⟩
    · rename_i htag
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      refine ⟨rfl, ?_⟩
      cases e with
      | app ef ea =>
        obtain ⟨f, a, hv, -⟩ := decodeE_app_inv hd
        rw [hv] at hw
        cases Option.some.inj hw
        exact absurd rfl htag
      | _ => rfl

/-- con-ron `stripPis_pstep` (model form): a read-only walk; on success the residual decodes to
the pure side's residual, on failure the pure side fails too. -/
theorem stripPis_run' : ∀ (k : Nat) {s s' : σ} {h : Handle} {e : Expr}
    {o : Option (List Handle × Handle)}, StateOK s → (IndCtx.store s).decodeE h = some e →
    Ind.stripPis k h s = .ok (o, s') →
    s' = s ∧ (o = none → e.stripPis k = none) ∧
      (∀ bs rest, o = some (bs, rest) → ∃ bsP restP, e.stripPis k = some (bsP, restP) ∧
        (IndCtx.store s).decodeE rest = some restP) := by
  intro k
  induction k with
  | zero =>
    intro s s' h e o _ hd hrun
    rw [Ind.stripPis] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    refine ⟨rfl, (fun hc => nomatch hc), fun bs rest hc => ?_⟩
    cases hc
    exact ⟨[], e, rfl, hd⟩
  | succ k ih =>
    intro s s' h e o hok hd hrun
    rw [Ind.stripPis] at hrun
    obtain ⟨t, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨rfl, w, hw, rfl⟩ := tagOf_run'_sp h1
    split at h2
    · rename_i htag
      obtain ⟨ob, s₂, h3, h4⟩ := AM.bind_ok h2
      obtain ⟨rfl, ho⟩ := viewBind_run'_sp h3
      cases w <;> simp only [tagN', beq_self_eq_true] at htag
      all_goals first
        | (exact absurd htag (by decide))
        | skip
      rename_i ty b
      rw [hw] at ho
      subst ho
      obtain ⟨et, eb, rfl, -, hb⟩ := decV_forallE' hok.wf hw hd
      obtain ⟨o', s₃, h5, h6⟩ := AM.bind_ok h4
      obtain ⟨rfl, hn, hs⟩ := ih hok hb h5
      cases o' with
      | none =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h6
        refine ⟨rfl, fun _ => ?_, fun bs rest hc => (nomatch hc)⟩
        simp only [Expr.stripPis, hn rfl, Option.map_none]
      | some p =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h6
        obtain ⟨bsP, restP, hsp, hr⟩ := hs p.1 p.2 rfl
        refine ⟨rfl, (fun hc => nomatch hc), fun bs rest hc => ?_⟩
        cases hc
        exact ⟨et :: bsP, restP, by simp only [Expr.stripPis, hsp, Option.map_some], hr⟩
    · rename_i htag
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      refine ⟨rfl, fun _ => ?_, fun bs rest hc => (nomatch hc)⟩
      cases e with
      | forallE et eb =>
        obtain ⟨f, a, hv, -⟩ := decodeE_forallE_inv hd
        rw [hv] at hw
        cases Option.some.inj hw
        exact absurd rfl htag
      | _ => rfl

/-! ### The loose-bvar bound -/

/-- the memo of the model's `bvarBoundGoSh`: every recorded bound is its decode's `bvarBound`. -/
def BMemoOK' (memo : Std.HashMap Handle Nat) (st : Store) : Prop :=
  ∀ (k : Handle) (r : Nat), memo[k]? = some r → ∃ e, st.decodeE k = some e ∧ r = e.bvarBound

theorem BMemoOK'.empty {st : Store} : BMemoOK' ∅ st := by
  intro k r h; simp at h

theorem BMemoOK'.insert {memo : Std.HashMap Handle Nat} {st : Store} (hm : BMemoOK' memo st)
    {h : Handle} {e : Expr} {r : Nat} (hd : st.decodeE h = some e) (heq : r = e.bvarBound) :
    BMemoOK' (memo.insert h r) st := by
  intro k r' hk
  rw [Std.HashMap.getElem?_insert] at hk
  split at hk
  · rename_i hbeq
    cases hk
    rw [← eq_of_beq hbeq]
    exact ⟨e, hd, heq⟩
  · exact hm k r' hk

/-- the model's memoized `bvarBound` walk (the saturated branch of `bvarB`): read-only, and its
answer is `bvarBound` of the decode. -/
theorem bvarBoundGoSh_run' : ∀ (fuel : Nat) (memo : Std.HashMap Handle Nat) {s s' : σ}
    {h : Handle} {e : Expr} {r : Nat × Std.HashMap Handle Nat}, StateOK s →
    (IndCtx.store s).decodeE h = some e → BMemoOK' memo (IndCtx.store s) →
    Ind.bvarBoundGoSh memo fuel h s = .ok (r, s') →
    s' = s ∧ r.1 = e.bvarBound ∧ BMemoOK' r.2 (IndCtx.store s) := by
  intro fuel
  induction fuel with
  | zero => intro memo s s' h e r _ _ _ hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | succ fuel ih =>
    intro memo s s' h e r hok hd hm hrun
    rw [Ind.bvarBoundGoSh] at hrun
    revert hrun
    cases hlk : memo[h]? with
    | some r₀ =>
      intro hrun
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
      obtain ⟨e', he', hr⟩ := hm h r₀ hlk
      rw [hd] at he'
      cases Option.some.inj he'
      exact ⟨rfl, hr, hm⟩
    | none =>
      intro hrun
      obtain ⟨v, s₁, hv, h2⟩ := AM.bind_ok hrun
      obtain ⟨hs1, hw⟩ := view_run'_sp hv
      subst s₁
      have fin : ∀ {s₂ : σ} {q : Nat × Std.HashMap Handle Nat}, s₂ = s → q.1 = e.bvarBound →
          BMemoOK' q.2 (IndCtx.store s) →
          (pure (q.1, q.2.insert h q.1) : AM σ (Nat × Std.HashMap Handle Nat)) s₂
            = .ok (r, s') →
          s' = s ∧ r.1 = e.bvarBound ∧ BMemoOK' r.2 (IndCtx.store s) := by
        intro s₂ q hs hq hmq hz
        obtain ⟨hr, hs'⟩ := AM.pure_ok hz
        subst hr
        exact ⟨hs'.trans hs, hq, hmq.insert hd hq⟩
      have leaf : ∀ {b : Nat}, b = e.bvarBound →
          ((pure (b, memo) : AM σ (Nat × Std.HashMap Handle Nat)) >>=
            fun p => pure (p.1, p.2.insert h p.1)) s = .ok (r, s') →
          s' = s ∧ r.1 = e.bvarBound ∧ BMemoOK' r.2 (IndCtx.store s) := by
        intro b hb hz
        obtain ⟨q, s₂, k1, k2⟩ := AM.bind_ok hz
        obtain ⟨hq, hs2⟩ := AM.pure_ok k1
        subst hq
        exact fin hs2 hb hm k2
      cases v with
      | bvar j =>
        obtain rfl := decV_bvar' hok.wf hw hd
        exact leaf rfl h2
      | fvar k ty =>
        obtain ⟨t, rfl⟩ := decV_fvar' hok.wf hw hd
        exact leaf rfl h2
      | sort u =>
        obtain ⟨l, rfl⟩ := decV_sort' hok.wf hw hd
        exact leaf rfl h2
      | const n us =>
        obtain ⟨nn, lus, rfl⟩ := decV_const' hok.wf hw hd
        exact leaf rfl h2
      | natLit n =>
        obtain rfl := decV_natLit' hok.wf hw hd
        exact leaf rfl h2
      | strLit x =>
        obtain ⟨l, rfl⟩ := decV_strLit' hok.wf hw hd
        exact leaf rfl h2
      | app f a =>
        obtain ⟨ef, ea, rfl, hf, ha⟩ := decV_app' hok.wf hw hd
        dsimp only at h2
        obtain ⟨q1, s₃, k1, k2⟩ := AM.bind_ok h2
        obtain ⟨hs3, hq1, hm1⟩ := ih memo hok hf hm k1
        subst s₃
        obtain ⟨rf, m1⟩ := q1
        dsimp only at k2 hq1 hm1
        obtain ⟨q2, s₄, k3, k4⟩ := AM.bind_ok k2
        obtain ⟨hs4, hq2, hm2⟩ := ih m1 hok ha hm1 k3
        subst s₄
        obtain ⟨ra, m2⟩ := q2
        dsimp only at k4 hq2 hm2
        obtain ⟨q, s₅, k5, k6⟩ := AM.bind_ok k4
        obtain ⟨hq, hs5⟩ := AM.pure_ok k5
        subst hq
        exact fin hs5 (by simp only [Expr.bvarBound, hq1, hq2]) hm2 k6
      | lam ty b =>
        obtain ⟨et, eb, rfl, ht, hb⟩ := decV_lam' hok.wf hw hd
        dsimp only at h2
        obtain ⟨q1, s₃, k1, k2⟩ := AM.bind_ok h2
        obtain ⟨hs3, hq1, hm1⟩ := ih memo hok ht hm k1
        subst s₃
        obtain ⟨rt, m1⟩ := q1
        dsimp only at k2 hq1 hm1
        obtain ⟨q2, s₄, k3, k4⟩ := AM.bind_ok k2
        obtain ⟨hs4, hq2, hm2⟩ := ih m1 hok hb hm1 k3
        subst s₄
        obtain ⟨rb, m2⟩ := q2
        dsimp only at k4 hq2 hm2
        obtain ⟨q, s₅, k5, k6⟩ := AM.bind_ok k4
        obtain ⟨hq, hs5⟩ := AM.pure_ok k5
        subst hq
        exact fin hs5 (by simp only [Expr.bvarBound, hq1, hq2]) hm2 k6
      | forallE ty b =>
        obtain ⟨et, eb, rfl, ht, hb⟩ := decV_forallE' hok.wf hw hd
        dsimp only at h2
        obtain ⟨q1, s₃, k1, k2⟩ := AM.bind_ok h2
        obtain ⟨hs3, hq1, hm1⟩ := ih memo hok ht hm k1
        subst s₃
        obtain ⟨rt, m1⟩ := q1
        dsimp only at k2 hq1 hm1
        obtain ⟨q2, s₄, k3, k4⟩ := AM.bind_ok k2
        obtain ⟨hs4, hq2, hm2⟩ := ih m1 hok hb hm1 k3
        subst s₄
        obtain ⟨rb, m2⟩ := q2
        dsimp only at k4 hq2 hm2
        obtain ⟨q, s₅, k5, k6⟩ := AM.bind_ok k4
        obtain ⟨hq, hs5⟩ := AM.pure_ok k5
        subst hq
        exact fin hs5 (by simp only [Expr.bvarBound, hq1, hq2]) hm2 k6
      | letE ty w b =>
        obtain ⟨et, ev, eb, rfl, ht, hv', hb⟩ := decV_letE' hok.wf hw hd
        dsimp only at h2
        obtain ⟨q1, s₃, k1, k2⟩ := AM.bind_ok h2
        obtain ⟨hs3, hq1, hm1⟩ := ih memo hok ht hm k1
        subst s₃
        obtain ⟨rt, m1⟩ := q1
        dsimp only at k2 hq1 hm1
        obtain ⟨q2, s₄, k3, k4⟩ := AM.bind_ok k2
        obtain ⟨hs4, hq2, hm2⟩ := ih m1 hok hv' hm1 k3
        subst s₄
        obtain ⟨rv, m2⟩ := q2
        dsimp only at k4 hq2 hm2
        obtain ⟨q3, s₅, k5, k6⟩ := AM.bind_ok k4
        obtain ⟨hs5, hq3, hm3⟩ := ih m2 hok hb hm2 k5
        subst s₅
        obtain ⟨rb, m3⟩ := q3
        dsimp only at k6 hq3 hm3
        obtain ⟨q, s₆, k7, k8⟩ := AM.bind_ok k6
        obtain ⟨hq, hs6⟩ := AM.pure_ok k7
        subst hq
        exact fin hs6 (by simp only [Expr.bvarBound, hq1, hq2, hq3]) hm3 k8
      | proj sn k sub =>
        obtain ⟨nn, es, rfl, hs⟩ := decV_proj' hok.wf hw hd
        dsimp only at h2
        obtain ⟨q, s₃, k1, k2⟩ := AM.bind_ok h2
        obtain ⟨hs3, hq, hmq⟩ := ih memo hok hs hm k1
        subst s₃
        exact fin rfl (by simp only [Expr.bvarBound, hq]) hmq k2

/-! ### M3a's `instantiateLiftFast` at the pure frame -/

/-- con-ron `InstLVec.ext`: a push-order vector keeps denoting along a grown store. -/
theorem InstLVec.ext' {st st' : Store} {vs : Array Handle} {ws : List Expr}
    (h : ExprOps.InstLVec st vs ws) (hx : st.Ext st') : ExprOps.InstLVec st' vs ws := by
  unfold ExprOps.InstLVec at h ⊢
  rw [← denoteEList_eq_mapM] at h ⊢
  exact denoteEList_ext'_sp hx h

/-- a push-order vector, reversed, is M3a's `ValsDec` of con-leche's innermost-first list. -/
theorem valsDec_of_instLVec' {st : Store} {vs : Array Handle} {ws : List Expr}
    (h : ExprOps.InstLVec st vs ws) : ValsDec st vs.reverse ws := by
  unfold ExprOps.InstLVec at h
  rw [← denoteEList_eq_mapM] at h
  have hr : denoteEList st vs.reverse.toList = some ws := by
    rw [Array.toList_reverse]
    have := denoteEList_reverse' h
    rwa [List.reverse_reverse] at this
  refine ⟨?_, fun i h₁ h₂ => ?_⟩
  · rw [← Array.length_toList]; exact denoteEList_len' hr
  · have := denoteEList_getElem' hr i (by rw [Array.length_toList]; exact h₁) h₂
    rwa [Array.getElem_toList] at this

/-- con-ron `ExprOps.instantiateLiftFast_run` (model form, at the pure frame). -/
theorem instantiateLiftFast_run' {fuel : Nat} {s s' : σ} {e r : Handle} {vs : Array Handle}
    {ws : List Expr} {E : Expr} {d : Nat} (hok : StateOK s)
    (hvs : ExprOps.InstLVec (IndCtx.store s) vs ws) (he : (IndCtx.store s).decodeE e = some E)
    (hrun : Ind.instantiateLiftFast fuel e vs d s = .ok (r, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE r = some (E.instantiateLift ws d) := by
  unfold Ind.instantiateLiftFast Ind.runStoreW at hrun
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨hst1, hs1⟩ := getStore_ok' h1
  rw [hst1, hs1] at h2
  dsimp only at h2
  revert h2
  cases hi : instLiftW memoNever (IndCtx.store s) e vs.reverse d with
  | none => intro h2; exact absurd h2 (fun hc => AM.fail_ok hc)
  | some p =>
    obtain ⟨r₀, st'⟩ := p
    intro h2
    obtain ⟨u, s₂, h3, h4⟩ := AM.bind_ok h2
    have e2 := setStore_ok' h3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    subst e2
    have hst : IndCtx.store (IndCtx.setStore s st') = st' := (hI (σ := σ)).store_set s st'
    obtain ⟨hwf', hg, hdec⟩ := instLiftW_spec hok.wf he (valsDec_of_instLVec' hvs) hi
    exact ⟨PStep.ofGrows' hok hg hwf', by rw [hst]; exact hdec⟩

/-! ## Level lists over handles -/

theorem paramLevels_go_run : ∀ (lps : List Handle) {lpsP : List ConLeche.Name}
    {s s' : σ} {r : List Handle}, StateOK s →
    denoteNList (IndCtx.store s) lps = some lpsP →
    Ind.paramLevels.go lps s = .ok (r, s') →
    PStep s s' ∧ denoteLList (IndCtx.store s') r = some (lpsP.map Level.param) := by
  intro lps
  induction lps with
  | nil =>
    intro lpsP s s' r hok hd hrun
    simp only [denoteNList, Option.some.injEq] at hd
    subst hd
    simp only [Ind.paramLevels.go] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, rfl⟩
  | cons n ns ih =>
    intro lpsP s s' r hok hd hrun
    simp only [denoteNList] at hd
    cases hn : Store.decodeN (IndCtx.store s) n with
    | none => rw [hn] at hd; simp at hd
    | some x =>
      cases hns : denoteNList (IndCtx.store s) ns with
      | none => rw [hn, hns] at hd; simp at hd
      | some xs =>
        rw [hn, hns] at hd
        obtain rfl := (Option.some.inj hd).symm
        simp only [Ind.paramLevels.go] at hrun
        obtain ⟨u, s₁, h1, h2⟩ := AM.bind_ok hrun
        obtain ⟨rest, s₂, h3, h4⟩ := AM.bind_ok h2
        obtain ⟨hstep1, hu⟩ := internParamL_run' hok hn h1
        obtain ⟨hstep2, hrest⟩ :=
          ih hstep1.ok (denoteNList_ext' hstep1.ext hns) h3
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
        refine ⟨hstep1.trans hstep2, ?_⟩
        simp only [denoteLList, decodeL_ext hstep2.ext hu, hrest, List.map_cons]

theorem paramLevels_spec (lps : List Handle) (lpsP : List ConLeche.Name) :
    PSpec σ (fun st => denoteNList st lps = some lpsP)
      (Ind.paramLevels lps) (RLs (lpsP.map Level.param)) := by
  intro s₀ s' r hok hd hrun
  simp only [Ind.paramLevels] at hrun
  obtain ⟨us, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨hstep1, hus⟩ := paramLevels_go_run lps hok hd h1
  obtain ⟨hstep2, hr⟩ := internLsNode_run' hstep1.ok hus h2
  exact ⟨hstep1.trans hstep2, hr⟩

/-! ## The spines -/

theorem structPsAt_go_run (o nP : Nat) : ∀ (n k : Nat) {s s' : σ}
    {r : List Handle}, StateOK s → Ind.structPsAt.go o nP n k s = .ok (r, s') →
    PStep s s' ∧ denoteEList (IndCtx.store s') r
      = some ((List.range n).map fun j => Expr.bvar (o + nP - 1 - (k + j))) := by
  intro n
  induction n with
  | zero =>
    intro k s s' r hok hrun
    simp only [Ind.structPsAt.go] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, rfl⟩
  | succ n ih =>
    intro k s s' r hok hrun
    simp only [Ind.structPsAt.go] at hrun
    obtain ⟨b, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨rest, s₂, h3, h4⟩ := AM.bind_ok h2
    obtain ⟨hstep1, hb⟩ := internBVarE_run' hok h1
    obtain ⟨hstep2, hrest⟩ := ih (k + 1) hstep1.ok h3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    refine ⟨hstep1.trans hstep2, ?_⟩
    have hkey : ((List.range (n + 1)).map fun j => Expr.bvar (o + nP - 1 - (k + j)))
        = Expr.bvar (o + nP - 1 - k) ::
          ((List.range n).map fun j => Expr.bvar (o + nP - 1 - (k + 1 + j))) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      refine List.map_congr_left (fun j _ => ?_)
      simp only [Function.comp_apply]
      congr 1
      omega
    rw [hkey]
    exact denoteEList_cons' (decodeE_ext hstep2.ext hb) hrest

theorem structPsAt_spec (o nP : Nat) :
    PSpec σ PT (Ind.structPsAt o nP) (REL (ConLeche.structPsAt o nP)) := by
  intro s₀ s' r hok _ hrun
  obtain ⟨hstep, hd⟩ := structPsAt_go_run o nP nP 0 hok hrun
  refine ⟨hstep, ?_⟩
  show r.mapM (IndCtx.store s').decodeE = _
  rw [← denoteEList_eq_mapM]
  simpa only [ConLeche.structPsAt, Nat.zero_add] using hd

theorem structElimLevel_spec (elim : Handle) (elimP : ConLeche.Name)
    (large : Bool) :
    PSpec σ (fun st => Store.decodeN st elim = some elimP)
      (Ind.structElimLevel elim large)
      (RL (ConLeche.structElimLevel elimP large)) := by
  intro s₀ s' r hok hd hrun
  cases large with
  | true =>
    simp only [Ind.structElimLevel, ite_true] at hrun
    obtain ⟨hstep, hr⟩ := internParamL_run' hok hd hrun
    exact ⟨hstep, by simpa only [ConLeche.structElimLevel, ite_true] using hr⟩
  | false =>
    simp only [Ind.structElimLevel, Bool.false_eq_true, ite_false] at hrun
    obtain ⟨hstep, hr⟩ := internZeroL_run' hok hrun
    exact ⟨hstep, by
      simpa only [ConLeche.structElimLevel, Bool.false_eq_true, ite_false]
        using hr⟩

theorem structCtorResidOk_spec (T : Handle) (TP : ConLeche.Name)
    (lps : List Handle) (lpsP : List ConLeche.Name) (nP o nIdx : Nat)
    (cbody : Handle) (cbodyP : Expr) :
    PSpec σ (fun st => Store.decodeN st T = some TP ∧
        denoteNList st lps = some lpsP ∧
        Store.decodeE st cbody = some cbodyP)
      (Ind.structCtorResidOk T lps nP o nIdx cbody)
      (RV (ConLeche.structCtorResidOk TP lpsP nP o nIdx cbodyP)) := by
  intro s₀ s' r hok hp hrun
  obtain ⟨hT, hlps, hcb⟩ := hp
  simp only [Ind.structCtorResidOk] at hrun
  obtain ⟨us, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨hs1, hus⟩ := paramLevels_spec lps lpsP _ _ us hok hlps h1
  obtain ⟨hd, s₂, h3, h4⟩ := AM.bind_ok h2
  obtain ⟨hs2, hhd⟩ := internConstE_run'_sp hs1.ok (decodeN_ext hs1.ext hT) hus h3
  have hcb2 : Store.decodeE (IndCtx.store s₂) cbody = some cbodyP :=
    decodeE_ext (hs1.ext.trans hs2.ext) hcb
  obtain ⟨fn, s₃, h5, h6⟩ := AM.bind_ok h4
  obtain ⟨rfl, hfn⟩ := getAppFn_run' _ hs2.ok hcb2 h5
  obtain ⟨args, s₄, h7, h8⟩ := AM.bind_ok h6
  obtain ⟨rfl, hargs⟩ := getAppArgs_run' _ hs2.ok hcb2 h7
  obtain ⟨ps, s₅, h9, h10⟩ := AM.bind_ok h8
  obtain ⟨hs5, hps0⟩ := structPsAt_spec o nP _ _ ps hs2.ok trivial h9
  have hps : denoteEList (IndCtx.store s₅) ps = some (ConLeche.structPsAt o nP) := by
    rw [denoteEList_eq_mapM]; exact hps0
  obtain ⟨rfl, rfl⟩ := AM.pure_ok h10
  refine ⟨hs1.trans (hs2.trans hs5), ?_⟩
  show _ = ConLeche.structCtorResidOk TP lpsP nP o nIdx cbodyP
  have hlen : ps.length = nP := by
    have := denoteEList_len' hps
    simpa [ConLeche.structPsAt] using this
  have hargs5 := denoteEList_ext'_sp hs5.ext hargs
  rw [hlen, ConLeche.structCtorResidOk,
    beq_decodeE hs5.ok.wf (decodeE_ext hs5.ext hfn) (decodeE_ext hs5.ext hhd),
    ← beq_of_denoteEList'_sp hs5.ok.wf (denoteEList_take' hargs5 nP) hps,
    denoteEList_len' hargs5]

/-! ## The projection bodies -/

theorem structProjPs_eq (nP : Nat) :
    ConLeche.structPsAt 1 nP = ConLeche.structProjPs nP := by
  simp only [ConLeche.structPsAt, ConLeche.structProjPs]
  congr 1
  funext k
  congr 1
  omega

theorem structProjPs_spec (nP : Nat) :
    PSpec σ PT (Ind.structProjPs nP) (REL (ConLeche.structProjPs nP)) := by
  rw [← structProjPs_eq]
  exact structPsAt_spec 1 nP

theorem structProjArgP_spec (T : Handle) (TP : ConLeche.Name) (j : Nat) :
    PSpec σ (fun st => Store.decodeN st T = some TP)
      (Ind.structProjArgP T j) (RE (ConLeche.structProjArgP TP j)) := by
  intro s₀ s' r hok hT hrun
  simp only [Ind.structProjArgP] at hrun
  obtain ⟨b, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨hstep1, hb⟩ := internBVarE_run' hok h1
  obtain ⟨hstep2, hr⟩ :=
    internProjE_run'_sp hstep1.ok (decodeN_ext hstep1.ext hT) hb h2
  exact ⟨hstep1.trans hstep2, hr⟩

theorem projVals_push {st : Store} {vs : Array Handle} {ws : List Expr}
    {a : Handle} {x : Expr} (h : ExprOps.InstLVec st vs ws)
    (hx : Store.decodeE st a = some x) : ExprOps.InstLVec st (vs.push a) (x :: ws) := by
  unfold ExprOps.InstLVec at h ⊢
  rw [← denoteEList_eq_mapM] at h ⊢
  simp only [Array.toList_push, List.reverse_cons]
  exact denoteEList_snoc' h hx

theorem bvarB_pstep {fuel : Nat} {s₀ s' : σ} {e : Handle} {eP : Expr}
    {r : Nat} (hok : StateOK s₀) (hd : Store.decodeE (IndCtx.store s₀) e = some eP)
    (hrun : Ind.bvarB fuel e s₀ = .ok (r, s')) :
    PStep s₀ s' ∧ (IndCtx.store s') = (IndCtx.store s₀) ∧ r = Expr.bvarB eP := by
  rw [Expr.bvarB_eq]
  unfold Ind.bvarB at hrun
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨hst1, hs1⟩ := getStore_ok' h1
  rw [hst1, hs1] at h2
  revert h2
  cases hv : (IndCtx.store s₀).viewE? e with
  | none => intro h2; exact absurd h2 (fun hc => AM.fail_ok hc)
  | some w =>
    intro h2
    obtain ⟨hle, hlt⟩ := lbr_spec hok.wf hd
    dsimp only at h2
    split at h2
    · rename_i hsat
      obtain ⟨p, s₂, h3, h4⟩ := AM.bind_ok h2
      obtain ⟨rfl, hp, -⟩ := bvarBoundGoSh_run' fuel ∅ hok hd BMemoOK'.empty h3
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
      exact ⟨PStep.refl hok, rfl, hp⟩
    · rename_i hsat
      have hne : (IndCtx.store s₀).lbr e ≠ satLbr := by simpa using hsat
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      exact ⟨PStep.refl hok, rfl, hlt (Nat.lt_of_le_of_ne hle hne)⟩

theorem hasLooseBVarB_cut {i : Nat} {e : Expr} (hc : e.bvarB ≤ i) :
    Expr.hasLooseBVarB i e = false := by
  cases e <;> (rw [Expr.hasLooseBVarB]; exact ite_eq_left hc)

theorem hasLooseBVarB_bvar {i j : Nat} (hc : ¬ (Expr.bvar j).bvarB ≤ i) :
    Expr.hasLooseBVarB i (.bvar j) = (i == j) := by
  rw [Expr.hasLooseBVarB]; exact ite_eq_right hc

theorem hasLooseBVarB_app {i : Nat} {f a : Expr}
    (hc : ¬ (Expr.app f a).bvarB ≤ i) :
    Expr.hasLooseBVarB i (.app f a) =
      (Expr.hasLooseBVarB i f || Expr.hasLooseBVarB i a) := by
  rw [Expr.hasLooseBVarB]; exact ite_eq_right hc

theorem hasLooseBVarB_lam {i : Nat} {ty b : Expr}
    (hc : ¬ (Expr.lam ty b).bvarB ≤ i) :
    Expr.hasLooseBVarB i (.lam ty b) =
      (Expr.hasLooseBVarB i ty || Expr.hasLooseBVarB (i + 1) b) := by
  rw [Expr.hasLooseBVarB]; exact ite_eq_right hc

theorem hasLooseBVarB_forallE {i : Nat} {ty b : Expr}
    (hc : ¬ (Expr.forallE ty b).bvarB ≤ i) :
    Expr.hasLooseBVarB i (.forallE ty b) =
      (Expr.hasLooseBVarB i ty || Expr.hasLooseBVarB (i + 1) b) := by
  rw [Expr.hasLooseBVarB]; exact ite_eq_right hc

theorem hasLooseBVarB_letE {i : Nat} {t v b : Expr}
    (hc : ¬ (Expr.letE t v b).bvarB ≤ i) :
    Expr.hasLooseBVarB i (.letE t v b) =
      (Expr.hasLooseBVarB i t || Expr.hasLooseBVarB i v ||
        Expr.hasLooseBVarB (i + 1) b) := by
  rw [Expr.hasLooseBVarB]; exact ite_eq_right hc

theorem hasLooseBVarB_proj {i : Nat} {n : ConLeche.Name} {k : Nat} {e : Expr}
    (hc : ¬ (Expr.proj n k e).bvarB ≤ i) :
    Expr.hasLooseBVarB i (.proj n k e) = Expr.hasLooseBVarB i e := by
  rw [Expr.hasLooseBVarB]; exact ite_eq_right hc

theorem hasLooseBVarBGo_spec (memo : Std.HashMap (Handle × Nat) Bool) (i : Nat)
    (fuel : Nat) (h : Handle) (hP : Expr) :
    PSpec σ (fun st => Store.decodeE st h = some hP ∧ LooseMemoOK memo st)
      (Ind.hasLooseBVarBGoSh memo i fuel h)
      (fun st r => r.1 = Expr.hasLooseBVarB i hP ∧ LooseMemoOK r.2 st) := by
  induction fuel generalizing memo i h hP with
  | zero =>
    intro s₀ s' r hok hp hrun
    rw [Ind.hasLooseBVarBGoSh] at hrun
    exact absurd hrun (fun hc => AM.fail_ok hc)
  | succ fuel ih =>
    intro s₀ s' r hok hp hrun
    obtain ⟨hd, hm⟩ := hp
    rw [Ind.hasLooseBVarBGoSh] at hrun
    obtain ⟨bb, s₁, hb, h2⟩ := AM.bind_ok hrun
    obtain ⟨hstep0, hst0, rfl⟩ := bvarB_pstep hok hd hb
    have hok1 : StateOK s₁ := hstep0.ok
    have hd1 : Store.decodeE (IndCtx.store s₁) h = some hP := by rw [hst0]; exact hd
    have hm1 : LooseMemoOK memo (IndCtx.store s₁) := by rw [hst0]; exact hm
    have fin : ∀ {s₂ s₃ : σ} {y r' : Bool × Std.HashMap (Handle × Nat) Bool},
        PStep s₁ s₂ → y.1 = Expr.hasLooseBVarB i hP →
        LooseMemoOK y.2 (IndCtx.store s₂) →
        (pure (Ind.hasLooseBVarBInsSh h i y) :
            AM σ (Bool × Std.HashMap (Handle × Nat) Bool)) s₂ = .ok (r', s₃) →
        PStep s₀ s₃ ∧ r'.1 = Expr.hasLooseBVarB i hP ∧
          LooseMemoOK r'.2 (IndCtx.store s₃) := by
      intro s₂ s₃ y r' hs hy hmy hz
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hz
      exact ⟨hstep0.trans hs, hy,
        LooseMemoOK.insert hmy (decodeE_ext hs.ext hd1) hy⟩
    have hit : ∀ {s₃ : σ} {r₀ : Bool}
        {r' : Bool × Std.HashMap (Handle × Nat) Bool},
        memo[(h, i)]? = some r₀ →
        (pure ((r₀, memo) : Bool × Std.HashMap (Handle × Nat) Bool) :
            AM σ (Bool × Std.HashMap (Handle × Nat) Bool)) s₁ = .ok (r', s₃) →
        PStep s₀ s₃ ∧ r'.1 = Expr.hasLooseBVarB i hP ∧
          LooseMemoOK r'.2 (IndCtx.store s₃) := by
      intro s₃ r₀ r' hlk hz
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hz
      obtain ⟨e, he, hre⟩ := hm1 (h, i) r₀ hlk
      obtain rfl := Option.some.inj (hd1.symm.trans he)
      exact ⟨hstep0, hre, hm1⟩
    split at h2
    ·
      rename_i hc
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      exact ⟨hstep0, (hasLooseBVarB_cut hc).symm, hm1⟩
    · rename_i hc
      obtain ⟨v, s₂, hv, h3⟩ := AM.bind_ok h2
      obtain ⟨hs2, hw⟩ := view_run'_sp hv
      subst s₂
      cases v with
      | bvar j =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h3
        obtain rfl := decV_bvar' hok1.wf hw hd1
        exact ⟨hstep0, (hasLooseBVarB_bvar hc).symm, hm1⟩
      | fvar k ty =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h3
        obtain ⟨t, rfl⟩ := decV_fvar' hok1.wf hw hd1
        exact ⟨hstep0, by rw [Expr.hasLooseBVarB]; split <;> rfl, hm1⟩
      | sort u =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h3
        obtain ⟨l, rfl⟩ := decV_sort' hok1.wf hw hd1
        exact ⟨hstep0, by rw [Expr.hasLooseBVarB]; split <;> rfl, hm1⟩
      | const n us =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h3
        obtain ⟨nm, ls, rfl⟩ := decV_const' hok1.wf hw hd1
        exact ⟨hstep0, by rw [Expr.hasLooseBVarB]; split <;> rfl, hm1⟩
      | natLit n =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h3
        obtain rfl := decV_natLit' hok1.wf hw hd1
        exact ⟨hstep0, by rw [Expr.hasLooseBVarB]; split <;> rfl, hm1⟩
      | strLit x =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h3
        obtain ⟨l, rfl⟩ := decV_strLit' hok1.wf hw hd1
        exact ⟨hstep0, by rw [Expr.hasLooseBVarB]; split <;> rfl, hm1⟩
      | app f a =>
        obtain ⟨ef, ea, rfl, hf, ha⟩ := decV_app' hok1.wf hw hd1
        dsimp only at h3
        revert h3
        cases hlk : memo[(h, i)]? with
        | some r₀ => intro h3; exact hit hlk h3
        | none =>
          intro h3
          obtain ⟨q1, s₄, k1, k2⟩ := AM.bind_ok h3
          obtain ⟨hsA, hrA, hmA⟩ := ih memo i f ef s₁ s₄ q1 hok1 ⟨hf, hm1⟩ k1
          obtain ⟨b1, m1⟩ := q1
          have hrA' : b1 = Expr.hasLooseBVarB i ef := hrA
          cases b1
          · obtain ⟨p2, s₃, hc2, hz⟩ := AM.bind_ok k2
            obtain ⟨hsB, hrB, hmB⟩ :=
              ih m1 i a ea s₄ s₃ p2 hsA.ok ⟨decodeE_ext hsA.ext ha, hmA⟩ hc2
            exact fin (hsA.trans hsB)
              (by simp [hasLooseBVarB_app hc, ← hrA', hrB]) hmB hz
          · obtain ⟨p2, s₃, hc2, hz⟩ := AM.bind_ok k2
            obtain ⟨rfl, rfl⟩ := AM.pure_ok hc2
            exact fin hsA (by simp [hasLooseBVarB_app hc, ← hrA']) hmA hz
      | lam ty b =>
        obtain ⟨et, eb, rfl, hty, hbd⟩ := decV_lam' hok1.wf hw hd1
        dsimp only at h3
        revert h3
        cases hlk : memo[(h, i)]? with
        | some r₀ => intro h3; exact hit hlk h3
        | none =>
          intro h3
          obtain ⟨q1, s₄, k1, k2⟩ := AM.bind_ok h3
          obtain ⟨hsA, hrA, hmA⟩ := ih memo i ty et s₁ s₄ q1 hok1 ⟨hty, hm1⟩ k1
          obtain ⟨b1, m1⟩ := q1
          have hrA' : b1 = Expr.hasLooseBVarB i et := hrA
          cases b1
          · obtain ⟨p2, s₃, hc2, hz⟩ := AM.bind_ok k2
            obtain ⟨hsB, hrB, hmB⟩ :=
              ih m1 (i + 1) b eb s₄ s₃ p2 hsA.ok ⟨decodeE_ext hsA.ext hbd, hmA⟩ hc2
            exact fin (hsA.trans hsB)
              (by simp [hasLooseBVarB_lam hc, ← hrA', hrB]) hmB hz
          · obtain ⟨p2, s₃, hc2, hz⟩ := AM.bind_ok k2
            obtain ⟨rfl, rfl⟩ := AM.pure_ok hc2
            exact fin hsA (by simp [hasLooseBVarB_lam hc, ← hrA']) hmA hz
      | forallE ty b =>
        obtain ⟨et, eb, rfl, hty, hbd⟩ := decV_forallE' hok1.wf hw hd1
        dsimp only at h3
        revert h3
        cases hlk : memo[(h, i)]? with
        | some r₀ => intro h3; exact hit hlk h3
        | none =>
          intro h3
          obtain ⟨q1, s₄, k1, k2⟩ := AM.bind_ok h3
          obtain ⟨hsA, hrA, hmA⟩ := ih memo i ty et s₁ s₄ q1 hok1 ⟨hty, hm1⟩ k1
          obtain ⟨b1, m1⟩ := q1
          have hrA' : b1 = Expr.hasLooseBVarB i et := hrA
          cases b1
          · obtain ⟨p2, s₃, hc2, hz⟩ := AM.bind_ok k2
            obtain ⟨hsB, hrB, hmB⟩ :=
              ih m1 (i + 1) b eb s₄ s₃ p2 hsA.ok ⟨decodeE_ext hsA.ext hbd, hmA⟩ hc2
            exact fin (hsA.trans hsB)
              (by simp [hasLooseBVarB_forallE hc, ← hrA', hrB]) hmB hz
          · obtain ⟨p2, s₃, hc2, hz⟩ := AM.bind_ok k2
            obtain ⟨rfl, rfl⟩ := AM.pure_ok hc2
            exact fin hsA (by simp [hasLooseBVarB_forallE hc, ← hrA']) hmA hz
      | letE lt lv lb =>
        obtain ⟨et, ev, eb, rfl, hty, hval, hbd⟩ := decV_letE' hok1.wf hw hd1
        dsimp only at h3
        revert h3
        cases hlk : memo[(h, i)]? with
        | some r₀ => intro h3; exact hit hlk h3
        | none =>
          intro h3
          obtain ⟨q1, s₄, k1, k2⟩ := AM.bind_ok h3
          obtain ⟨hsA, hrA, hmA⟩ := ih memo i lt et s₁ s₄ q1 hok1 ⟨hty, hm1⟩ k1
          obtain ⟨b1, m1⟩ := q1
          have hrA' : b1 = Expr.hasLooseBVarB i et := hrA
          cases b1
          · obtain ⟨q2, s₅, k3, k4⟩ := AM.bind_ok k2
            obtain ⟨hsB, hrB, hmB⟩ :=
              ih m1 i lv ev s₄ s₅ q2 hsA.ok ⟨decodeE_ext hsA.ext hval, hmA⟩ k3
            obtain ⟨b2, m2⟩ := q2
            have hrB' : b2 = Expr.hasLooseBVarB i ev := hrB
            cases b2
            · obtain ⟨p3, s₃, hc3, hz⟩ := AM.bind_ok k4
              obtain ⟨hsC, hrC, hmC⟩ :=
                ih m2 (i + 1) lb eb s₅ s₃ p3 hsB.ok
                  ⟨decodeE_ext (hsA.ext.trans hsB.ext) hbd, hmB⟩ hc3
              exact fin ((hsA.trans hsB).trans hsC)
                (by simp [hasLooseBVarB_letE hc, ← hrA', ← hrB', hrC]) hmC hz
            · obtain ⟨p3, s₃, hc3, hz⟩ := AM.bind_ok k4
              obtain ⟨rfl, rfl⟩ := AM.pure_ok hc3
              exact fin (hsA.trans hsB)
                (by simp [hasLooseBVarB_letE hc, ← hrA', ← hrB']) hmB hz
          · obtain ⟨p2, s₃, hc2, hz⟩ := AM.bind_ok k2
            obtain ⟨rfl, rfl⟩ := AM.pure_ok hc2
            exact fin hsA (by simp [hasLooseBVarB_letE hc, ← hrA']) hmA hz
      | proj pn pk psub =>
        obtain ⟨nm, es, rfl, hsub⟩ := decV_proj' hok1.wf hw hd1
        dsimp only at h3
        revert h3
        cases hlk : memo[(h, i)]? with
        | some r₀ => intro h3; exact hit hlk h3
        | none =>
          intro h3
          obtain ⟨p1, s₃, hc1, hz⟩ := AM.bind_ok h3
          obtain ⟨hsA, hrA, hmA⟩ := ih memo i psub es s₁ s₃ p1 hok1 ⟨hsub, hm1⟩ hc1
          exact fin hsA (by simp [hasLooseBVarB_proj hc, hrA]) hmA hz

theorem hasLooseBVarBFast_spec (i : Nat) (e : Handle) (eP : Expr) :
    PSpec σ (fun st => Store.decodeE st e = some eP)
      (Ind.hasLooseBVarBFastSh i e) (RV (Expr.hasLooseBVarB i eP)) := by
  intro s₀ s' r hok hd hrun
  simp only [Ind.hasLooseBVarBFastSh] at hrun
  obtain ⟨p, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨hstep, hr, _⟩ :=
    hasLooseBVarBGo_spec ∅ i Ind.coreWalkFuel e eP s₀ s₁ p hok
      ⟨hd, LooseMemoOK.empty⟩ h1
  obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
  exact ⟨hstep, hr⟩

/-! ## A field used later -/

theorem structUsedLater_spec (cty : Handle) (ctyP : Expr) (nP j : Nat) :
    PSpec σ (fun st => Store.decodeE st cty = some ctyP)
      (Ind.structUsedLater cty nP j)
      (RV (ConLeche.structUsedLater ctyP nP j)) := by
  intro s₀ s' r hok hd hrun
  simp only [Ind.structUsedLater] at hrun
  obtain ⟨o, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨hs1, hn, hsome⟩ := stripPis_run' _ hok hd h1
  subst s₁
  show PStep s₀ s' ∧ r = ConLeche.structUsedLater ctyP nP j
  rw [ConLeche.structUsedLater]
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
    rw [hn rfl]
    exact ⟨PStep.refl hok, rfl⟩
  | some p =>
    obtain ⟨bs, rest⟩ := p
    obtain ⟨bsP, restP, hsp, hr⟩ := hsome bs rest rfl
    rw [hsp]
    exact hasLooseBVarBFast_spec 0 rest restP _ _ r hok hr h2

/-! ## The projection bodies -/

theorem structProjBodiesGo_spec (T : Handle) (TP : ConLeche.Name) (k : Nat) :
    ∀ (vs : Array Handle) (ws : List Expr) (i : Nat) (h : Handle) (hP : Expr),
    PSpec σ (fun st => Store.decodeN st T = some TP ∧ ExprOps.InstLVec st vs ws ∧
        Store.decodeE st h = some hP)
      (Ind.structProjBodiesGo T vs k i h)
      (ROp REL (ConLeche.structProjBodiesGo TP ws k i hP)) := by
  induction k with
  | zero =>
    intro vs ws i h hP s₀ s' r hok _ hrun
    rw [Ind.structProjBodiesGo] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, [], by simp only [ConLeche.structProjBodiesGo], rfl⟩
  | succ k ih =>
    intro vs ws i h hP s₀ s' r hok hpre hrun
    obtain ⟨hT, hvs, hh⟩ := hpre
    rw [Ind.structProjBodiesGo] at hrun
    obtain ⟨t, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨hs1, w, hw, rfl⟩ := tagOf_run'_sp h1
    subst s₁
    split at h2
    · rename_i htag
      obtain ⟨v, s₂, hv, h3⟩ := AM.bind_ok h2
      obtain ⟨hs2, hw2⟩ := view_run'_sp hv
      subst s₂
      rw [hw] at hw2
      cases Option.some.inj hw2
      cases w <;> simp only [tagN', beq_self_eq_true] at htag
      all_goals first
        | (exact absurd htag (by decide))
        | skip
      rename_i fdom body
      obtain ⟨fdomP, bodyP, rfl, hfd, hbd⟩ := decV_forallE' hok.wf hw hh
      dsimp only at h3
      obtain ⟨b, s2, k2, hz2⟩ := AM.bind_ok h3
      obtain ⟨p2, hb⟩ := instantiateLiftFast_run' hok hvs hfd k2
      obtain ⟨a, s3, k3, hz3⟩ := AM.bind_ok hz2
      obtain ⟨p3, ha⟩ := structProjArgP_spec T TP i s2 s3 a p2.ok
        (decodeN_ext p2.ext hT) k3
      have q3 : PStep s₀ s3 := p2.trans p3
      obtain ⟨o, s4, k4, hz4⟩ := AM.bind_ok hz3
      obtain ⟨p4, ho⟩ := ih (vs.push a) (ConLeche.structProjArgP TP i :: ws) (i + 1)
        body bodyP s3 s4 o p3.ok
        ⟨decodeN_ext q3.ext hT, projVals_push (InstLVec.ext' hvs q3.ext) ha,
          decodeE_ext q3.ext hbd⟩ k4
      have q4 : PStep s₀ s4 := q3.trans p4
      cases o with
      | none =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok hz4
        refine ⟨q4, ?_⟩
        show ConLeche.structProjBodiesGo TP ws (k + 1) i (.forallE fdomP bodyP) = none
        simp only [ConLeche.structProjBodiesGo]
        rw [show ConLeche.structProjBodiesGo TP _ k (i + 1) _ = none from ho]
        rfl
      | some l =>
        obtain ⟨lP, hl, hdl⟩ := ho
        have hdl' : denoteEList (IndCtx.store s4) l = some lP := by
          rw [denoteEList_eq_mapM]; exact hdl
        have hbl : denoteEList (IndCtx.store s4) (b :: l) =
            some (fdomP.instantiateLift ws :: lP) :=
          denoteEList_cons' (decodeE_ext (p3.ext.trans p4.ext) hb) hdl'
        rw [denoteEList_eq_mapM] at hbl
        obtain ⟨rfl, rfl⟩ := AM.pure_ok hz4
        refine ⟨q4, fdomP.instantiateLift ws :: lP, ?_, hbl⟩
        simp only [ConLeche.structProjBodiesGo]
        rw [hl]; rfl
    · rename_i htag
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      refine ⟨PStep.refl hok, ?_⟩
      show ConLeche.structProjBodiesGo TP ws (k + 1) i hP = none
      cases hP with
      | forallE et eb =>
        obtain ⟨f, a, hv, -⟩ := decodeE_forallE_inv hh
        rw [hv] at hw
        cases Option.some.inj hw
        exact absurd rfl htag
      | _ => rfl

theorem projVals_params {st : Store} {ps : List Handle} {nP : Nat}
    (h : denoteEList st ps = some (ConLeche.structProjPs nP)) :
    ExprOps.InstLVec st ps.toArray (ConLeche.structProjPs nP).reverse := by
  unfold ExprOps.InstLVec
  rw [List.reverse_reverse, List.toList_toArray, ← denoteEList_eq_mapM]
  exact h

theorem structProjBodies_spec (T : Handle) (TP : ConLeche.Name) (nP nF : Nat)
    (cty : Handle) (ctyP : Expr) :
    PSpec σ (fun st => Store.decodeN st T = some TP ∧ Store.decodeE st cty = some ctyP)
      (Ind.structProjBodies T nP nF cty)
      (ROp REA (ConLeche.structProjBodies TP nP nF ctyP)) := by
  intro s₀ s' r hok hpre hrun
  obtain ⟨hT, hc⟩ := hpre
  simp only [Ind.structProjBodies] at hrun
  obtain ⟨o, s1, k1, hz1⟩ := AM.bind_ok hrun
  obtain ⟨hs1, hn, hsome⟩ := stripPis_run' _ hok hc k1
  subst s1
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hz1
    refine ⟨PStep.refl hok, ?_⟩
    show ConLeche.structProjBodies TP nP nF ctyP = none
    simp only [ConLeche.structProjBodies, hn rfl]
  | some p =>
    obtain ⟨bs, rest⟩ := p
    obtain ⟨bsP, x, hsp, hx⟩ := hsome bs rest rfl
    obtain ⟨ps, s2, k2, hz2⟩ := AM.bind_ok hz1
    obtain ⟨p2, hps0⟩ := structProjPs_spec nP s₀ s2 ps hok trivial k2
    have hps : denoteEList (IndCtx.store s2) ps = some (ConLeche.structProjPs nP) := by
      rw [denoteEList_eq_mapM]; exact hps0
    obtain ⟨o2, s3, k3, hz3⟩ := AM.bind_ok hz2
    obtain ⟨p3, ho2⟩ := structProjBodiesGo_spec T TP nF ps.toArray _ 0 rest x s2 s3 o2
      p2.ok ⟨decodeN_ext p2.ext hT, projVals_params hps, decodeE_ext p2.ext hx⟩ k3
    have q3 : PStep s₀ s3 := p2.trans p3
    cases o2 with
    | none =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hz3
      refine ⟨q3, ?_⟩
      show ConLeche.structProjBodies TP nP nF ctyP = none
      simp only [ConLeche.structProjBodies, hsp]
      rw [show ConLeche.structProjBodiesGo TP _ nF 0 x = none from ho2]
      rfl
    | some l =>
      obtain ⟨lP, hl, hdl⟩ := ho2
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hz3
      refine ⟨q3, lP.toArray, ?_, ?_⟩
      · simp only [ConLeche.structProjBodies, hsp, hl]; rfl
      · exact hdl

/-! ## `mentionsConst`, memoised -/

end ConLecheX86.Link.Ind
