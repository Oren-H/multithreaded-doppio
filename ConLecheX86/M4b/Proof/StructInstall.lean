-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
module
public import ConLecheX86.M4b.Proof.StructParts
public import ConLecheX86.M4b.Proof.Rel
public import ConLecheX86.M4b.Proof.Frame
public import ConLecheX86.M4b.Proof.Compat
public import ConLecheX86.M4b.Proof.Sk.Need

@[expose] public section

namespace ConLecheX86.Link.Ind

set_option autoImplicit false
set_option linter.unusedSectionVars false

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Ind

variable {σ : Type} [IndCtx σ] [IndLaw σ] {Pf : Env}

theorem getStore_bind_si' {α : Type} (f : Store → AM σ α) (s : σ) :
    ((Ind.getStore : AM σ Store) >>= f) s = f (IndCtx.store s) s := rfl

theorem view_run_si' {s s' : σ} {h : Handle} {v : NodeE}
    (hrun : Ind.view h s = .ok (v, s')) : s' = s ∧ (IndCtx.store s).viewE? h = some v := by
  unfold Ind.view at hrun
  rw [getStore_bind_si'] at hrun
  cases hw : (IndCtx.store s).viewE? h with
  | none => rw [hw] at hrun; exact absurd hrun (fun h => AM.fail_ok h)
  | some w =>
    rw [hw] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, rfl⟩

/-- con-ron `fvarTypeD_run`, on our model. -/
theorem fvarTypeD_run_si' {s₀ s' : σ} {h r : Handle} {hP : Expr}
    (hok : StateOK s₀) (hd : Store.decodeE (IndCtx.store s₀) h = some hP)
    (hrun : Ind.fvarTypeD h s₀ = .ok (r, s')) :
    s' = s₀ ∧ Store.decodeE (IndCtx.store s₀) r = some hP.fvarTypeD := by
  unfold Ind.fvarTypeD at hrun
  obtain ⟨t, s1, k1, z1⟩ := AM.bind_ok hrun
  unfold Ind.tagOf at k1
  rw [getStore_bind_si'] at k1
  have hdv := fun {w : NodeE} (hw : (IndCtx.store s₀).viewE? h = some w) =>
    ConLecheX86.Link.decodeE_of_view hok.wf hw
  cases hw : (IndCtx.store s₀).viewE? h with
  | none => rw [hw] at k1; exact absurd k1 (fun h => AM.fail_ok h)
  | some w =>
    rw [hw] at k1
    have hd' := hdv hw
    rw [hd] at hd'
    cases w <;> dsimp only at hd'
    case fvar i ty =>
      obtain ⟨rfl, hs1⟩ := AM.pure_ok k1
      rw [hs1, ite_eq_left (by decide)] at z1
      obtain ⟨o, s2, k2, z2⟩ := AM.bind_ok z1
      unfold Ind.viewFVarTy at k2
      rw [getStore_bind_si', hw] at k2
      obtain ⟨rfl, hs2⟩ := AM.pure_ok k2
      rw [hs2] at z2
      obtain ⟨rfl, hs3⟩ := AM.pure_ok z2
      refine ⟨hs3, ?_⟩
      cases hT : Store.decodeE (IndCtx.store s₀) r with
      | none => rw [hT] at hd'; exact nomatch hd'
      | some T =>
        rw [hT] at hd'
        simp only [Option.map_some, Option.some.injEq] at hd'
        subst hd'
        rfl
    all_goals
      obtain ⟨rfl, hs1⟩ := AM.pure_ok k1
      rw [hs1, ite_eq_right (by decide)] at z1
      obtain ⟨rfl, hs2⟩ := AM.pure_ok z1
      refine ⟨hs2, ?_⟩
      rw [hd]
      cases hP with
      | fvar idx T =>
        obtain ⟨_, ty', -, hv', -⟩ := ConLecheX86.Link.decodeE_fvar_inv hd
        rw [hw] at hv'; exact nomatch hv'
      | _ => rfl

/-! ### The list denotations -/

/-- con-ron `denoteEList_ext`. -/
theorem denoteEList_ext_si' {st st' : Store} (hx : Store.Ext st st') :
    ∀ (hs : List Handle) (es : List Expr), denoteEList st hs = some es → denoteEList st' hs = some es
  | [], es, h => h
  | a :: hs, es, h => by
    simp only [denoteEList] at h ⊢
    cases ha : Store.decodeE st a with
    | none => rw [ha] at h; exact nomatch h
    | some x =>
      cases hr : denoteEList st hs with
      | none => rw [ha, hr] at h; exact nomatch h
      | some xs =>
        rw [ha, hr] at h
        rw [ConLecheX86.Link.decodeE_ext hx ha, denoteEList_ext_si' hx hs xs hr]
        exact h

/-- con-ron `ExprOps.denoteEList_getElem?`. -/
theorem denoteEList_getElem?_si' {st : Store} :
    ∀ (hs : List Handle) (es : List Expr), denoteEList st hs = some es →
      ∀ (j : Nat) (a : Handle), hs[j]? = some a → ∃ aP, es[j]? = some aP ∧ st.decodeE a = some aP
  | [], _, _, j, a, h => by simp at h
  | b :: hs, es, hd, j, a, h => by
    simp only [denoteEList] at hd
    cases hb : Store.decodeE st b with
    | none => rw [hb] at hd; exact nomatch hd
    | some x =>
      cases hr : denoteEList st hs with
      | none => rw [hb, hr] at hd; exact nomatch hd
      | some xs =>
        rw [hb, hr] at hd
        obtain rfl := (Option.some.inj hd).symm
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h ⊢
          subst h; exact ⟨x, rfl, hb⟩
        | succ j =>
          simp only [List.getElem?_cons_succ] at h ⊢
          exact denoteEList_getElem?_si' hs xs hr j a h

/-- con-ron `denoteEList_length`. -/
theorem denoteEList_length_si' {st : Store} :
    ∀ (hs : List Handle) (es : List Expr), denoteEList st hs = some es → es.length = hs.length
  | [], es, h => by simp only [denoteEList, Option.some.injEq] at h; subst h; rfl
  | b :: hs, es, hd => by
    simp only [denoteEList] at hd
    cases hb : Store.decodeE st b with
    | none => rw [hb] at hd; exact nomatch hd
    | some x =>
      cases hr : denoteEList st hs with
      | none => rw [hb, hr] at hd; exact nomatch hd
      | some xs =>
        rw [hb, hr] at hd
        obtain rfl := (Option.some.inj hd).symm
        simp only [List.length_cons, denoteEList_length_si' hs xs hr]

/-! ### Interning a name that is already in the store -/

/-- An intern of a node the store already holds answers its handle and leaves the store as it was. -/
theorem intern_found_si' {s s' : σ} {v : Node} {h r : Handle}
    (hok : StateOK s) (hn : (IndCtx.store s).node? h = some v)
    (hrun : Ind.intern v s = .ok (r, s')) :
    r = h ∧ PStep s s' ∧ IndCtx.store s' = IndCtx.store s := by
  have hidx : (IndCtx.store s).index[v]? = some h := (hok.wf.index v h).mpr hn
  have hi : (IndCtx.store s).intern v = some (h, IndCtx.store s) := by
    unfold Store.intern; rw [hidx]
  unfold Ind.intern at hrun
  rw [getStore_bind_si', hi] at hrun
  obtain ⟨u, s1, k1, z1⟩ := AM.bind_ok hrun
  unfold Ind.setStore at k1
  have hs1 : s1 = IndCtx.setStore s (IndCtx.store s) := AM.modify_ok k1
  obtain ⟨rfl, hs2⟩ := AM.pure_ok z1
  subst hs2 hs1
  have hst : IndCtx.store (IndCtx.setStore s (IndCtx.store s)) = IndCtx.store s :=
    (hI (σ := σ)).store_set _ _
  refine ⟨rfl, ⟨⟨by rw [hst]; exact hok.wf, by rw [hst]; exact hok.ctx⟩, by rw [hst]; exact Store.Ext.refl _,
    fun P env V hk => ?_⟩, hst⟩
  exact (hI (σ := σ)).grow hk (Kept.Grows.refl _) hok.wf

/-- `internName` at a name the store already holds (every well-known name, `WkOK`): its handle, and
the store as it was. -/
theorem internName_found_si' : ∀ (n : Name) {s s' : σ} {h r : Handle},
    StateOK s → (IndCtx.store s).decodeN h = some n →
    Ind.internName n s = .ok (r, s') → r = h ∧ PStep s s' ∧ IndCtx.store s' = IndCtx.store s
  | .anonymous, s, s', h, r, hok, hd, hrun => by
    have hv := ConLecheX86.Link.decodeN_inv hd
    rw [Ind.internName] at hrun
    exact intern_found_si' hok (ConLecheX86.Link.node?_of_viewN hv) hrun
  | .str pre x, s, s', h, r, hok, hd, hrun => by
    obtain ⟨ph, xh, hv, -, -, hp, hx⟩ := ConLecheX86.Link.decodeN_inv hd
    rw [Ind.internName] at hrun
    obtain ⟨p, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨hpe, p1, e1⟩ := internName_found_si' pre hok hp k1
    obtain ⟨sh, s2, k2, z2⟩ := AM.bind_ok z1
    have hx1 : (IndCtx.store s1).viewS? xh = some x := by rw [e1]; exact hx
    obtain ⟨hse, p2, e2⟩ := intern_found_si' p1.ok (ConLecheX86.Link.node?_of_viewS hx1) k2
    have hv2 : (IndCtx.store s2).viewN? h = some (.str p sh) := by rw [e2, e1, hpe, hse]; exact hv
    obtain ⟨rfl, p3, e3⟩ := intern_found_si' p2.ok (ConLecheX86.Link.node?_of_viewN hv2) z2
    exact ⟨rfl, p1.trans (p2.trans p3), by rw [e3, e2, e1]⟩
  | .num pre k, s, s', h, r, hok, hd, hrun => by
    obtain ⟨ph, hv, -, hp⟩ := ConLecheX86.Link.decodeN_inv hd
    rw [Ind.internName] at hrun
    obtain ⟨p, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨hpe, p1, e1⟩ := internName_found_si' pre hok hp k1
    have hv2 : (IndCtx.store s1).viewN? h = some (.num p k) := by rw [e1, hpe]; exact hv
    obtain ⟨rfl, p3, e3⟩ := intern_found_si' p1.ok (ConLecheX86.Link.node?_of_viewN hv2) z1
    exact ⟨rfl, p1.trans p3, by rw [e3, e1]⟩

/-! ## The parameter domains, pinned definitionally -/

theorem checkStructDomsAt_spec {env : Env} (fe : EnvV)
    (henv : EnvWF env) (off : Nat)
    (fvs doms : List Handle) (fvsP domsP : List Expr) (j : Nat)
    (hws : ∀ i, i < j → ∀ a b, fvsP[i]? = some a → domsP[i]? = some b →
      Expr.WScoped (off + i) a.fvarTypeD ∧ Expr.WScoped (off + i) b) :
    CSpec σ Pf env fe
      (fun st => denoteEList st fvs = some fvsP ∧
        denoteEList st doms = some domsP)
      (Ind.checkStructDomsAt .verified fe off fvs doms j)
      (fun _ _ => ConLeche.checkStructDomsAt (ConLeche.pureOps .verified)
        env off fvsP domsP j = (.ok () : CheckM Unit)) := by
  induction j with
  | zero =>
    intro s₀ s' r hok _ hrun
    simp only [Ind.checkStructDomsAt] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨CoreStep.refl hok, rfl⟩
  | succ j ih =>
    intro s₀ s' r hok hpre hrun
    obtain ⟨hfvs, hdoms⟩ := hpre
    simp only [Ind.checkStructDomsAt] at hrun
    obtain ⟨a, s1, k1, hz1⟩ := AM.bind_ok hrun
    cases ha : fvs[j]? with
    | none =>
      rw [ha] at k1; simp only [Ind.unwrapOr] at k1; exact absurd k1 (fun h => AM.fail_ok h)
    | some a' =>
    rw [ha] at k1; simp only [Ind.unwrapOr] at k1
    obtain ⟨rfl, hs1⟩ := AM.pure_ok k1
    rw [hs1] at hz1
    obtain ⟨b, s2, k2, hz2⟩ := AM.bind_ok hz1
    cases hb : doms[j]? with
    | none =>
      rw [hb] at k2; simp only [Ind.unwrapOr] at k2; exact absurd k2 (fun h => AM.fail_ok h)
    | some b' =>
    rw [hb] at k2; simp only [Ind.unwrapOr] at k2
    obtain ⟨rfl, hs2⟩ := AM.pure_ok k2
    rw [hs2] at hz2
    obtain ⟨aP, haP, hda⟩ := denoteEList_getElem?_si' fvs fvsP hfvs j a ha
    obtain ⟨bP, hbP, hdb⟩ := denoteEList_getElem?_si' doms domsP hdoms j b hb
    obtain ⟨t, s3, k3, hz3⟩ := AM.bind_ok hz2
    obtain ⟨hs3, ht⟩ := fvarTypeD_run_si' hok.state hda k3
    rw [hs3] at hz3
    obtain ⟨c, s4, k4, hz4⟩ := AM.bind_ok hz3
    obtain ⟨hws1, hws2⟩ := hws j (Nat.lt_succ_self j) aP bP haP hbP
    obtain ⟨hk4, hx4, hF1⟩ := (hI (σ := σ)).defeq henv hok.kok ht hdb hws1 hws2 k4
    have hok4 : CheckOK Pf env fe s4 := ⟨⟨(hI (σ := σ)).wf hk4, (hI (σ := σ)).ctx hk4⟩, hk4, hok.ext⟩
    obtain ⟨hc, hz5⟩ := AM.dunless_ok AM.Never.fail_any hz4
    subst hc
    obtain ⟨hstep, hF2⟩ := ih (fun i hi => hws i (Nat.lt_succ_of_lt hi)) s4 s' r
      hok4 ⟨denoteEList_ext_si' hx4 _ _ hfvs, denoteEList_ext_si' hx4 _ _ hdoms⟩ hz5
    refine ⟨⟨hstep.ok, hx4.trans hstep.ext⟩, ?_⟩
    simp only [ConLeche.checkStructDomsAt, haP, hbP, ConLeche.unwrapOr, pure_bind, hF1]
    exact hF2

/-! ## The projection table -/

theorem denoteProjTable_inv {st : Store} {t : ProjTableH} {tP : ProjTable}
    (h : Store.decPT st t = some tP) :
    ∃ sn lps c bs, tP = ⟨sn, lps, t.numParams, c, t.numFields, bs⟩ ∧
      Store.decodeN st t.structName = some sn ∧
      denoteNList st t.levelParams = some lps ∧
      denoteEArray st t.bodies = some bs := by
  simp only [Store.decPT, Store.decNs] at h
  cases h1 : st.decodeN t.structName <;> cases h2 : t.levelParams.mapM st.decodeN <;>
    cases h3 : st.decodeN t.ctor <;> cases h4 : t.bodies.toList.mapM st.decodeE <;>
    simp only [h1, h2, h3, h4, Option.bind_eq_bind, Option.bind_none, Option.bind_some,
      Option.pure_def, reduceCtorEq] at h
  rename_i sn lps c bs
  refine ⟨sn, lps, c, bs.toArray, (Option.some.inj h).symm, rfl, ?_, ?_⟩
  · rw [denoteNList_eq_mapM]; exact h2
  · simp only [denoteEArray, denoteEList_eq_mapM, h4]

/-- An expression node's decode, by the node's kind (M1's `decodeE_of_view`, taken apart). -/
theorem decodeE_view_si' {st : Store} (hwf : st.WF) {h : Handle} {v : NodeE} {e : Expr}
    (hv : st.viewE? h = some v) (hd : st.decodeE h = some e) :
    match v with
    | .bvar i => e = .bvar i
    | .fvar idx ty => ∃ T, st.decodeE ty = some T ∧ e = .fvar (Store.numIn st.ctx h idx) T
    | .sort u => ∃ U, st.decodeL u = some U ∧ e = .sort U
    | .const n us => ∃ N Us, st.decodeN n = some N ∧ st.decodeLs us = some Us ∧ e = .const N Us
    | .app f a => ∃ F A, st.decodeE f = some F ∧ st.decodeE a = some A ∧ e = .app F A
    | .lam ty b => ∃ T B, st.decodeE ty = some T ∧ st.decodeE b = some B ∧ e = .lam T B
    | .forallE ty b => ∃ T B, st.decodeE ty = some T ∧ st.decodeE b = some B ∧ e = .forallE T B
    | .letE ty w b => ∃ T W B, st.decodeE ty = some T ∧ st.decodeE w = some W ∧
        st.decodeE b = some B ∧ e = .letE T W B
    | .natLit n => e = .lit (.natVal n)
    | .strLit x => ∃ l, IsBytesLit x l ∧ e = .lit l
    | .proj sn i x => ∃ N X, st.decodeN sn = some N ∧ st.decodeE x = some X ∧ e = .proj N i X := by
  have h0 := ConLecheX86.Link.decodeE_of_view hwf hv
  rw [hd] at h0
  cases v <;> dsimp only at h0 ⊢
  · exact Option.some.inj h0
  · obtain ⟨T, hT, rfl⟩ := Option.map_eq_some_iff.mp h0.symm; exact ⟨T, hT, rfl⟩
  · obtain ⟨T, hT, rfl⟩ := Option.map_eq_some_iff.mp h0.symm; exact ⟨T, hT, rfl⟩
  · obtain ⟨x, y, h1, h2, h3⟩ := ConLecheX86.Link.opt2_eq_some.mp h0.symm; exact ⟨x, y, h1, h2, h3.symm⟩
  · obtain ⟨x, y, h1, h2, h3⟩ := ConLecheX86.Link.opt2_eq_some.mp h0.symm; exact ⟨x, y, h1, h2, h3.symm⟩
  · obtain ⟨x, y, h1, h2, h3⟩ := ConLecheX86.Link.opt2_eq_some.mp h0.symm; exact ⟨x, y, h1, h2, h3.symm⟩
  · obtain ⟨x, y, h1, h2, h3⟩ := ConLecheX86.Link.opt2_eq_some.mp h0.symm; exact ⟨x, y, h1, h2, h3.symm⟩
  · obtain ⟨x, y, z, h1, h2, h3, h4⟩ := ConLecheX86.Link.opt3_eq_some.mp h0.symm
    exact ⟨x, y, z, h1, h2, h3, h4.symm⟩
  · exact Option.some.inj h0
  · exact decodeE_bytesLit hv hd
  · obtain ⟨x, y, h1, h2, h3⟩ := ConLecheX86.Link.opt2_eq_some.mp h0.symm; exact ⟨x, y, h1, h2, h3.symm⟩

/-- con-ron `ExprOps.hasFvarFast_spec`, in run form: M1's header bit (`hasFV_spec`). -/
theorem hasFvarFast_run_si' {fuel : Nat} {s s' : σ} {e : Handle} {eP : Expr} {b : Bool}
    (hok : StateOK s) (hd : (IndCtx.store s).decodeE e = some eP)
    (hrun : Ind.hasFvarFast fuel e s = .ok (b, s')) : s' = s ∧ b = eP.hasFvar := by
  unfold Ind.hasFvarFast at hrun
  rw [getStore_bind_si'] at hrun
  cases hv : (IndCtx.store s).viewE? e with
  | none => rw [hv] at hrun; exact absurd hrun (fun h => AM.fail_ok h)
  | some w =>
    rw [hv] at hrun
    obtain ⟨hb, hs⟩ := AM.pure_ok hrun
    exact ⟨hs, by rw [hb]; exact ConLecheX86.Link.hasFV_spec hok.wf hd⟩

/-- A walk's memo: every entry is the walk's value `F` on the term its handle decodes to. -/
def MemoOK_si' {β : Type} (F : Expr → β) (st : Store) (memo : Std.HashMap Handle β) : Prop :=
  ∀ h r, memo[h]? = some r → ∃ e, st.decodeE h = some e ∧ r = F e

theorem MemoOK_si'.empty {β : Type} (F : Expr → β) (st : Store) : MemoOK_si' F st ∅ := by
  intro h r hr; simp at hr

theorem MemoOK_si'.insert {β : Type} {F : Expr → β} {st : Store} {memo : Std.HashMap Handle β}
    {h : Handle} {e : Expr} {r : β} (hm : MemoOK_si' F st memo) (hd : st.decodeE h = some e)
    (hr : r = F e) : MemoOK_si' F st (memo.insert h r) := by
  intro x y hx
  rw [Std.HashMap.getElem?_insert] at hx
  split at hx
  · rename_i hhx
    have : h = x := by simpa using hhx
    subst this
    exact ⟨e, hd, by rw [← hr]; exact (Option.some.inj hx).symm⟩
  · exact hm x y hx

theorem MemoOK_si'.hit {β : Type} {F : Expr → β} {st : Store} {memo : Std.HashMap Handle β}
    {h : Handle} {e : Expr} {r : β} (hm : MemoOK_si' F st memo) (hd : st.decodeE h = some e)
    (hh : memo[h]? = some r) : r = F e := by
  obtain ⟨e', hd', hr⟩ := hm h r hh
  rw [hd] at hd'; obtain rfl := Option.some.inj hd'
  exact hr

/-- con-ron's `bvarBoundMemo` walk (`bvarBoundGoSh`), in run form: the exact `Expr.bvarBound`. -/
theorem bvarBoundGoSh_run_si' {s : σ} (hok : StateOK s) :
    ∀ (fuel : Nat) (memo : Std.HashMap Handle Nat) (h : Handle) (e : Expr) (s' : σ) (r : Nat)
      (memo' : Std.HashMap Handle Nat),
      MemoOK_si' Expr.bvarBound (IndCtx.store s) memo → (IndCtx.store s).decodeE h = some e →
      Ind.bvarBoundGoSh memo fuel h s = .ok ((r, memo'), s') →
      s' = s ∧ r = e.bvarBound ∧ MemoOK_si' Expr.bvarBound (IndCtx.store s) memo'
  | 0, memo, h, e, s', r, memo', _, _, hrun => by
    simp only [Ind.bvarBoundGoSh] at hrun; exact absurd hrun (fun h => AM.fail_ok h)
  | fuel + 1, memo, h, e, s', r, memo', hm, hd, hrun => by
    simp only [Ind.bvarBoundGoSh] at hrun
    cases hmh : memo[h]? with
    | some r0 =>
      rw [hmh] at hrun
      obtain ⟨hr, hs⟩ := AM.pure_ok hrun
      have hr0 := MemoOK_si'.hit hm hd hmh
      simp only [Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact ⟨hs, hr0, hm⟩
    | none =>
      rw [hmh] at hrun
      obtain ⟨v, s0, kv, zv⟩ := AM.bind_ok hrun
      obtain ⟨hs0, hv⟩ := view_run_si' kv
      rw [hs0] at zv
      have hsh := decodeE_view_si' hok.wf hv hd
      have fin : ∀ (X : AM σ (Nat × Std.HashMap Handle Nat)),
          (∀ p s1, X s = .ok (p, s1) → s1 = s ∧ p.1 = e.bvarBound ∧ MemoOK_si' Expr.bvarBound (IndCtx.store s) p.2) →
          (X >>= fun p => pure (p.1, p.2.insert h p.1)) s = .ok ((r, memo'), s') →
          s' = s ∧ r = e.bvarBound ∧ MemoOK_si' Expr.bvarBound (IndCtx.store s) memo' := by
        intro X hX hrun'
        obtain ⟨p, s1, k1, z1⟩ := AM.bind_ok hrun'
        obtain ⟨hs1, hp1, hmp⟩ := hX p s1 k1
        rw [hs1] at z1
        obtain ⟨hr, hs⟩ := AM.pure_ok z1
        simp only [Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact ⟨hs, hp1, MemoOK_si'.insert hmp hd hp1⟩
      cases v <;> dsimp only at hsh zv
      case bvar i =>
        refine fin _ (fun p s1 zv => ?_) zv
        subst hsh; obtain ⟨rfl, rfl⟩ := AM.pure_ok zv; exact ⟨rfl, rfl, hm⟩
      case fvar idx ty =>
        refine fin _ (fun p s1 zv => ?_) zv
        obtain ⟨T, -, rfl⟩ := hsh; obtain ⟨rfl, rfl⟩ := AM.pure_ok zv; exact ⟨rfl, rfl, hm⟩
      case sort u =>
        refine fin _ (fun p s1 zv => ?_) zv
        obtain ⟨T, -, rfl⟩ := hsh; obtain ⟨rfl, rfl⟩ := AM.pure_ok zv; exact ⟨rfl, rfl, hm⟩
      case const n us =>
        refine fin _ (fun p s1 zv => ?_) zv
        obtain ⟨N, U, -, -, rfl⟩ := hsh; obtain ⟨rfl, rfl⟩ := AM.pure_ok zv; exact ⟨rfl, rfl, hm⟩
      case natLit n =>
        refine fin _ (fun p s1 zv => ?_) zv
        subst hsh; obtain ⟨rfl, rfl⟩ := AM.pure_ok zv; exact ⟨rfl, rfl, hm⟩
      case strLit x =>
        refine fin _ (fun p s1 zv => ?_) zv
        obtain ⟨T, -, rfl⟩ := hsh; obtain ⟨rfl, rfl⟩ := AM.pure_ok zv; exact ⟨rfl, rfl, hm⟩
      case app f a =>
        obtain ⟨F, A, hF, hA, rfl⟩ := hsh
        obtain ⟨⟨rf, m1⟩, t1, g1, y1⟩ := AM.bind_ok zv
        obtain ⟨ht1, hrf, hm1⟩ := bvarBoundGoSh_run_si' hok fuel memo f F t1 rf m1 hm hF g1
        rw [ht1] at y1
        obtain ⟨⟨ra, m2⟩, t2, g2, y2⟩ := AM.bind_ok y1
        obtain ⟨ht2, hra, hm2⟩ := bvarBoundGoSh_run_si' hok fuel m1 a A t2 ra m2 hm1 hA g2
        rw [ht2] at y2
        refine fin _ (fun p s1 y3 => ?_) y2
        obtain ⟨rfl, rfl⟩ := AM.pure_ok y3
        exact ⟨rfl, by simp only [Expr.bvarBound, hrf, hra], hm2⟩
      case lam ty b =>
        obtain ⟨F, A, hF, hA, rfl⟩ := hsh
        obtain ⟨⟨rf, m1⟩, t1, g1, y1⟩ := AM.bind_ok zv
        obtain ⟨ht1, hrf, hm1⟩ := bvarBoundGoSh_run_si' hok fuel memo ty F t1 rf m1 hm hF g1
        rw [ht1] at y1
        obtain ⟨⟨ra, m2⟩, t2, g2, y2⟩ := AM.bind_ok y1
        obtain ⟨ht2, hra, hm2⟩ := bvarBoundGoSh_run_si' hok fuel m1 b A t2 ra m2 hm1 hA g2
        rw [ht2] at y2
        refine fin _ (fun p s1 y3 => ?_) y2
        obtain ⟨rfl, rfl⟩ := AM.pure_ok y3
        exact ⟨rfl, by simp only [Expr.bvarBound, hrf, hra], hm2⟩
      case forallE ty b =>
        obtain ⟨F, A, hF, hA, rfl⟩ := hsh
        obtain ⟨⟨rf, m1⟩, t1, g1, y1⟩ := AM.bind_ok zv
        obtain ⟨ht1, hrf, hm1⟩ := bvarBoundGoSh_run_si' hok fuel memo ty F t1 rf m1 hm hF g1
        rw [ht1] at y1
        obtain ⟨⟨ra, m2⟩, t2, g2, y2⟩ := AM.bind_ok y1
        obtain ⟨ht2, hra, hm2⟩ := bvarBoundGoSh_run_si' hok fuel m1 b A t2 ra m2 hm1 hA g2
        rw [ht2] at y2
        refine fin _ (fun p s1 y3 => ?_) y2
        obtain ⟨rfl, rfl⟩ := AM.pure_ok y3
        exact ⟨rfl, by simp only [Expr.bvarBound, hrf, hra], hm2⟩
      case letE ty w b =>
        obtain ⟨T, W, B, hT, hW, hB, rfl⟩ := hsh
        obtain ⟨⟨rt, m1⟩, t1, g1, y1⟩ := AM.bind_ok zv
        obtain ⟨ht1, hrt, hm1⟩ := bvarBoundGoSh_run_si' hok fuel memo ty T t1 rt m1 hm hT g1
        rw [ht1] at y1
        obtain ⟨⟨rv, m2⟩, t2, g2, y2⟩ := AM.bind_ok y1
        obtain ⟨ht2, hrv, hm2⟩ := bvarBoundGoSh_run_si' hok fuel m1 w W t2 rv m2 hm1 hW g2
        rw [ht2] at y2
        obtain ⟨⟨rb, m3⟩, t3, g3, y3⟩ := AM.bind_ok y2
        obtain ⟨ht3, hrb, hm3⟩ := bvarBoundGoSh_run_si' hok fuel m2 b B t3 rb m3 hm2 hB g3
        rw [ht3] at y3
        refine fin _ (fun p s1 y4 => ?_) y3
        obtain ⟨rfl, rfl⟩ := AM.pure_ok y4
        exact ⟨rfl, by simp only [Expr.bvarBound, hrt, hrv, hrb], hm3⟩
      case proj sn i x =>
        obtain ⟨N, X, -, hX, rfl⟩ := hsh
        refine fin _ (fun p s1 zv => ?_) zv
        obtain ⟨ht1, hrx, hm1⟩ := bvarBoundGoSh_run_si' hok fuel memo x X s1 p.1 p.2 hm hX zv
        exact ⟨ht1, by rw [hrx]; rfl, hm1⟩

/-- con-ron `bvarB` in run form: M1's header field, or the walk on the saturated branch; both are
`Expr.bvarBound` (`lbr_spec`). -/
theorem bvarB_run_si' {fuel : Nat} {s s' : σ} {e : Handle} {eP : Expr} {r : Nat}
    (hok : StateOK s) (hd : (IndCtx.store s).decodeE e = some eP)
    (hrun : Ind.bvarB fuel e s = .ok (r, s')) : s' = s ∧ r = eP.bvarBound := by
  unfold Ind.bvarB at hrun
  rw [getStore_bind_si'] at hrun
  cases hv : (IndCtx.store s).viewE? e with
  | none => rw [hv] at hrun; exact absurd hrun (fun h => AM.fail_ok h)
  | some w =>
    rw [hv] at hrun
    dsimp only at hrun
    obtain ⟨-, hlt⟩ := ConLecheX86.Link.lbr_spec hok.wf hd
    by_cases hsat : ((IndCtx.store s).lbr e == satLbr) = true
    · rw [ite_eq_left hsat] at hrun
      obtain ⟨⟨r0, m⟩, s1, k1, z1⟩ := AM.bind_ok hrun
      obtain ⟨hs1, hr0, -⟩ :=
        bvarBoundGoSh_run_si' hok fuel ∅ e eP s1 r0 m (MemoOK_si'.empty _ _) hd k1
      rw [hs1] at z1
      obtain ⟨hr, hs⟩ := AM.pure_ok z1
      exact ⟨hs, by rw [hr]; exact hr0⟩
    · rw [ite_eq_right hsat] at hrun
      obtain ⟨hr, hs⟩ := AM.pure_ok hrun
      have hne : (IndCtx.store s).lbr e ≠ satLbr := by simpa using hsat
      have hle := (ConLecheX86.Link.lbr_spec hok.wf hd).1
      exact ⟨hs, by rw [hr]; exact hlt (by omega)⟩

/-- con-ron `ExprOps.looseBVarsBoundedFast_spec`, in run form. -/
theorem looseBVarsBoundedFast_run_si' {fuel k : Nat} {s s' : σ} {e : Handle} {eP : Expr} {b : Bool}
    (hok : StateOK s) (hd : (IndCtx.store s).decodeE e = some eP)
    (hrun : Ind.looseBVarsBoundedFast fuel k e s = .ok (b, s')) :
    s' = s ∧ b = eP.looseBVarsBounded k := by
  unfold Ind.looseBVarsBoundedFast at hrun
  obtain ⟨r, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨hs1, hr⟩ := bvarB_run_si' hok hd k1
  rw [hs1] at z1
  obtain ⟨hb, hs⟩ := AM.pure_ok z1
  refine ⟨hs, ?_⟩
  rw [hb, hr, Bool.eq_iff_iff, decide_eq_true_iff, Expr.looseBVarsBounded_iff]

theorem readNameM_run_si' {s s' : σ} {h : Handle} {n : Name}
    (hrun : Ind.readNameM h s = .ok (n, s')) : s' = s ∧ (IndCtx.store s).decodeN h = some n := by
  unfold Ind.readNameM at hrun
  rw [getStore_bind_si'] at hrun
  cases hv : (IndCtx.store s).decodeN h with
  | none => rw [hv] at hrun; exact absurd hrun (fun h => AM.fail_ok h)
  | some w =>
    rw [hv] at hrun
    obtain ⟨rfl, hs⟩ := AM.pure_ok hrun
    exact ⟨hs, rfl⟩

theorem readLevelM_run_si' {s s' : σ} {h : Handle} {u : Level}
    (hrun : Ind.readLevelM h s = .ok (u, s')) : s' = s ∧ (IndCtx.store s).decodeL h = some u := by
  unfold Ind.readLevelM at hrun
  rw [getStore_bind_si'] at hrun
  cases hv : (IndCtx.store s).decodeL h with
  | none => rw [hv] at hrun; exact absurd hrun (fun h => AM.fail_ok h)
  | some w =>
    rw [hv] at hrun
    obtain ⟨rfl, hs⟩ := AM.pure_ok hrun
    exact ⟨hs, rfl⟩

theorem readLevelsM_run_si' {s s' : σ} {h : Handle} {us : List Level}
    (hrun : Ind.readLevelsM h s = .ok (us, s')) :
    s' = s ∧ (IndCtx.store s).decodeLs h = some us := by
  unfold Ind.readLevelsM at hrun
  rw [getStore_bind_si'] at hrun
  cases hv : (IndCtx.store s).decodeLs h with
  | none => rw [hv] at hrun; exact absurd hrun (fun h => AM.fail_ok h)
  | some w =>
    rw [hv] at hrun
    obtain ⟨rfl, hs⟩ := AM.pure_ok hrun
    exact ⟨hs, rfl⟩

/-- The level parameters read back, name by name. -/
theorem readNames_run_si' {s : σ} :
    ∀ (lps : List Handle) (lpsP : List Name) (s' : σ) (ks : List Name),
      denoteNList (IndCtx.store s) lps = some lpsP → lps.mapM Ind.readNameM s = .ok (ks, s') →
      s' = s ∧ ks = lpsP
  | [], lpsP, s', ks, hd, hrun => by
    simp only [denoteNList, Option.some.injEq] at hd
    subst hd
    rw [List.mapM_nil] at hrun
    obtain ⟨rfl, hs⟩ := AM.pure_ok hrun
    exact ⟨hs, rfl⟩
  | a :: lps, lpsP, s', ks, hd, hrun => by
    simp only [denoteNList] at hd
    cases ha : (IndCtx.store s).decodeN a with
    | none => rw [ha] at hd; exact nomatch hd
    | some x =>
      cases hr : denoteNList (IndCtx.store s) lps with
      | none => rw [ha, hr] at hd; exact nomatch hd
      | some xs =>
        rw [ha, hr] at hd
        obtain rfl := (Option.some.inj hd).symm
        rw [List.mapM_cons] at hrun
        obtain ⟨n, s1, k1, z1⟩ := AM.bind_ok hrun
        obtain ⟨hs1, hn⟩ := readNameM_run_si' k1
        rw [hs1] at z1
        obtain ⟨ns, s2, k2, z2⟩ := AM.bind_ok z1
        obtain ⟨hs2, hns⟩ := readNames_run_si' lps xs s2 ns hr k2
        rw [hs2] at z2
        obtain ⟨hk, hs⟩ := AM.pure_ok z2
        rw [ha] at hn
        obtain rfl := Option.some.inj hn
        exact ⟨hs, by rw [hk, hns]⟩

theorem alpdGoSh_run_si' {s : σ} (hok : StateOK s) (ps : List Name) :
    ∀ (fuel : Nat) (memo : Std.HashMap Handle Bool) (h : Handle) (e : Expr) (s' : σ) (r : Bool)
      (memo' : Std.HashMap Handle Bool),
      MemoOK_si' (Expr.allLevelParamsDefined ps) (IndCtx.store s) memo →
      (IndCtx.store s).decodeE h = some e →
      Ind.allLevelParamsDefinedGoSh ps memo fuel h s = .ok ((r, memo'), s') →
      s' = s ∧ r = e.allLevelParamsDefined ps ∧
        MemoOK_si' (Expr.allLevelParamsDefined ps) (IndCtx.store s) memo'
  | 0, memo, h, e, s', r, memo', _, _, hrun => by
    simp only [Ind.allLevelParamsDefinedGoSh] at hrun; exact absurd hrun (fun h => AM.fail_ok h)
  | fuel + 1, memo, h, e, s', r, memo', hm, hd, hrun => by
    rw [Ind.allLevelParamsDefinedGoSh] at hrun
    cases hmh : memo[h]? with
    | some r0 =>
      rw [hmh] at hrun
      obtain ⟨hr, hs⟩ := AM.pure_ok hrun
      have hr0 := MemoOK_si'.hit hm hd hmh
      simp only [Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact ⟨hs, hr0, hm⟩
    | none =>
      rw [hmh] at hrun
      obtain ⟨v, s0, kv, zv⟩ := AM.bind_ok hrun
      obtain ⟨hs0, hv⟩ := view_run_si' kv
      rw [hs0] at zv
      have hsh := decodeE_view_si' hok.wf hv hd
      have fin : ∀ (X : AM σ (Bool × Std.HashMap Handle Bool)),
          (∀ p s1, X s = .ok (p, s1) → s1 = s ∧ p.1 = e.allLevelParamsDefined ps ∧
            MemoOK_si' (Expr.allLevelParamsDefined ps) (IndCtx.store s) p.2) →
          (X >>= fun p => pure (p.1, p.2.insert h p.1)) s = .ok ((r, memo'), s') →
          s' = s ∧ r = e.allLevelParamsDefined ps ∧
            MemoOK_si' (Expr.allLevelParamsDefined ps) (IndCtx.store s) memo' := by
        intro X hX hrun'
        obtain ⟨p, s1, k1, z1⟩ := AM.bind_ok hrun'
        obtain ⟨hs1, hp1, hmp⟩ := hX p s1 k1
        rw [hs1] at z1
        obtain ⟨hr, hs⟩ := AM.pure_ok z1
        simp only [Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact ⟨hs, hp1, MemoOK_si'.insert hmp hd hp1⟩
      cases v <;> dsimp only at hsh zv
      case bvar i =>
        refine fin _ (fun p s1 zv => ?_) zv
        subst hsh; obtain ⟨rfl, rfl⟩ := AM.pure_ok zv; exact ⟨rfl, rfl, hm⟩
      case natLit n =>
        refine fin _ (fun p s1 zv => ?_) zv
        subst hsh; obtain ⟨rfl, rfl⟩ := AM.pure_ok zv; exact ⟨rfl, rfl, hm⟩
      case strLit x =>
        refine fin _ (fun p s1 zv => ?_) zv
        obtain ⟨T, -, rfl⟩ := hsh; obtain ⟨rfl, rfl⟩ := AM.pure_ok zv; exact ⟨rfl, rfl, hm⟩
      case sort u =>
        obtain ⟨U, hU, rfl⟩ := hsh
        obtain ⟨l, t1, g1, y1⟩ := AM.bind_ok zv
        obtain ⟨ht1, hl⟩ := readLevelM_run_si' g1
        rw [hU] at hl; obtain rfl := Option.some.inj hl
        rw [ht1] at y1
        refine fin _ (fun p s1 zv => ?_) y1
        obtain ⟨rfl, rfl⟩ := AM.pure_ok zv; exact ⟨rfl, rfl, hm⟩
      case const n us =>
        obtain ⟨N, Us, -, hUs, rfl⟩ := hsh
        obtain ⟨l, t1, g1, y1⟩ := AM.bind_ok zv
        obtain ⟨ht1, hl⟩ := readLevelsM_run_si' g1
        rw [hUs] at hl; obtain rfl := Option.some.inj hl
        rw [ht1] at y1
        refine fin _ (fun p s1 zv => ?_) y1
        obtain ⟨rfl, rfl⟩ := AM.pure_ok zv; exact ⟨rfl, rfl, hm⟩
      case fvar idx ty =>
        obtain ⟨T, hT, rfl⟩ := hsh
        refine fin _ (fun p s1 zv => ?_) zv
        obtain ⟨ht1, hrx, hm1⟩ := alpdGoSh_run_si' hok ps fuel memo ty T s1 p.1 p.2 hm hT zv
        exact ⟨ht1, by rw [hrx]; rfl, hm1⟩
      case proj sn i x =>
        obtain ⟨N, X, -, hX, rfl⟩ := hsh
        refine fin _ (fun p s1 zv => ?_) zv
        obtain ⟨ht1, hrx, hm1⟩ := alpdGoSh_run_si' hok ps fuel memo x X s1 p.1 p.2 hm hX zv
        exact ⟨ht1, by rw [hrx]; rfl, hm1⟩
      case app f a =>
        obtain ⟨F, A, hF, hA, rfl⟩ := hsh
        obtain ⟨⟨b1, m1⟩, t1, g1, y1⟩ := AM.bind_ok zv
        obtain ⟨ht1, hb1, hm1⟩ := alpdGoSh_run_si' hok ps fuel memo f F t1 b1 m1 hm hF g1
        rw [ht1] at y1
        dsimp only at y1
        cases b1
        · rw [ite_eq_right (by decide)] at y1
          refine fin _ (fun p s1 y2 => ?_) y1
          obtain ⟨rfl, rfl⟩ := AM.pure_ok y2
          exact ⟨rfl, by simp only [Expr.allLevelParamsDefined, ← hb1, Bool.false_and], hm1⟩
        · rw [ite_eq_left (by decide)] at y1
          refine fin _ (fun p s1 y2 => ?_) y1
          obtain ⟨ht2, hb2, hm2⟩ := alpdGoSh_run_si' hok ps fuel m1 a A s1 p.1 p.2 hm1 hA y2
          exact ⟨ht2, by simp only [Expr.allLevelParamsDefined, ← hb1, hb2, Bool.true_and], hm2⟩
      case lam ty b =>
        obtain ⟨F, A, hF, hA, rfl⟩ := hsh
        obtain ⟨⟨b1, m1⟩, t1, g1, y1⟩ := AM.bind_ok zv
        obtain ⟨ht1, hb1, hm1⟩ := alpdGoSh_run_si' hok ps fuel memo ty F t1 b1 m1 hm hF g1
        rw [ht1] at y1
        dsimp only at y1
        cases b1
        · rw [ite_eq_left (by decide)] at y1
          refine fin _ (fun p s1 y2 => ?_) y1
          obtain ⟨rfl, rfl⟩ := AM.pure_ok y2
          exact ⟨rfl, by simp only [Expr.allLevelParamsDefined, ← hb1, Bool.false_and], hm1⟩
        · rw [ite_eq_right (by decide)] at y1
          refine fin _ (fun p s1 y2 => ?_) y1
          obtain ⟨ht2, hb2, hm2⟩ := alpdGoSh_run_si' hok ps fuel m1 b A s1 p.1 p.2 hm1 hA y2
          exact ⟨ht2, by simp only [Expr.allLevelParamsDefined, ← hb1, hb2, Bool.true_and], hm2⟩
      case forallE ty b =>
        obtain ⟨F, A, hF, hA, rfl⟩ := hsh
        obtain ⟨⟨b1, m1⟩, t1, g1, y1⟩ := AM.bind_ok zv
        obtain ⟨ht1, hb1, hm1⟩ := alpdGoSh_run_si' hok ps fuel memo ty F t1 b1 m1 hm hF g1
        rw [ht1] at y1
        dsimp only at y1
        cases b1
        · rw [ite_eq_left (by decide)] at y1
          refine fin _ (fun p s1 y2 => ?_) y1
          obtain ⟨rfl, rfl⟩ := AM.pure_ok y2
          exact ⟨rfl, by simp only [Expr.allLevelParamsDefined, ← hb1, Bool.false_and], hm1⟩
        · rw [ite_eq_right (by decide)] at y1
          refine fin _ (fun p s1 y2 => ?_) y1
          obtain ⟨ht2, hb2, hm2⟩ := alpdGoSh_run_si' hok ps fuel m1 b A s1 p.1 p.2 hm1 hA y2
          exact ⟨ht2, by simp only [Expr.allLevelParamsDefined, ← hb1, hb2, Bool.true_and], hm2⟩
      case letE ty w b =>
        obtain ⟨T, W, B, hT, hW, hB, rfl⟩ := hsh
        obtain ⟨⟨b1, m1⟩, t1, g1, y1⟩ := AM.bind_ok zv
        obtain ⟨ht1, hb1, hm1⟩ := alpdGoSh_run_si' hok ps fuel memo ty T t1 b1 m1 hm hT g1
        rw [ht1] at y1
        dsimp only at y1
        cases b1
        · rw [ite_eq_left (by decide)] at y1
          refine fin _ (fun p s1 y2 => ?_) y1
          obtain ⟨rfl, rfl⟩ := AM.pure_ok y2
          exact ⟨rfl, by simp only [Expr.allLevelParamsDefined, ← hb1, Bool.false_and], hm1⟩
        · rw [ite_eq_right (by decide)] at y1
          obtain ⟨⟨b2, m2⟩, t2, g2, y2⟩ := AM.bind_ok y1
          obtain ⟨ht2, hb2, hm2⟩ := alpdGoSh_run_si' hok ps fuel m1 w W t2 b2 m2 hm1 hW g2
          rw [ht2] at y2
          dsimp only at y2
          cases b2
          · rw [ite_eq_left (by decide)] at y2
            refine fin _ (fun p s1 y3 => ?_) y2
            obtain ⟨rfl, rfl⟩ := AM.pure_ok y3
            exact ⟨rfl, by simp only [Expr.allLevelParamsDefined, ← hb1, ← hb2, Bool.false_and,
              Bool.true_and], hm2⟩
          · rw [ite_eq_right (by decide)] at y2
            refine fin _ (fun p s1 y3 => ?_) y2
            obtain ⟨ht3, hb3, hm3⟩ := alpdGoSh_run_si' hok ps fuel m2 b B s1 p.1 p.2 hm2 hB y3
            exact ⟨ht3, by simp only [Expr.allLevelParamsDefined, ← hb1, ← hb2, hb3,
              Bool.true_and], hm3⟩

/-- con-ron `allLevelParamsDefined_run`: one memoized walk at the parameters read back. -/
theorem allLevelParamsDefined_run_si' {s s' : σ} {lps : List Handle} {lpsP : List Name}
    {e : Handle} {eP : Expr} {b : Bool} (hok : StateOK s)
    (hl : denoteNList (IndCtx.store s) lps = some lpsP) (hd : (IndCtx.store s).decodeE e = some eP)
    (hrun : Ind.allLevelParamsDefined lps e s = .ok (b, s')) :
    s' = s ∧ b = eP.allLevelParamsDefined lpsP := by
  unfold Ind.allLevelParamsDefined at hrun
  obtain ⟨ks, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨hs1, rfl⟩ := readNames_run_si' lps lpsP s1 ks hl k1
  rw [hs1] at z1
  obtain ⟨⟨r0, m⟩, s2, k2, z2⟩ := AM.bind_ok z1
  obtain ⟨hs2, hr0, -⟩ := alpdGoSh_run_si' hok ks coreWalkFuel ∅ e eP s2 r0 m
    (MemoOK_si'.empty _ _) hd k2
  rw [hs2] at z2
  obtain ⟨hb, hs⟩ := AM.pure_ok z2
  exact ⟨hs, by rw [hb]; exact hr0⟩

/-! ### The environment view's lookups (con-ron `IFEnvOK.find_isSome`, `IFEnvOK.findTable_isSome`) -/

/-- A record the view finds decodes (M4a `NamesLink.findV_decCI_isSome`, not in this file's imports). -/
theorem findV_decCI_isSome_si' {st : Store} {V : EnvV} {env : Env} (hV : EnvOKV st V env)
    {h : Handle} {c : CInfoH} (hf : V.findV st h = some c) : (st.decCI c).isSome := by
  have hd := hV.decode
  simp only [EnvV.decode] at hd
  cases hb : V.base.decode st with
  | none => simp [hb] at hd
  | some benv =>
    cases ho : V.ovl.mapM st.decCI with
    | none => simp [hb, ho] at hd
    | some os =>
      unfold EnvV.findV at hf
      split at hf
      · rename_i c' hc'
        simp only [Option.some.injEq] at hf
        subst hf
        exact ConLecheX86.Link.EnvGrow.mapM_some_isSome ho (List.mem_of_find?_eq_some hc')
      · simp only [EnvT.decode] at hb
        cases hcs : V.base.consts.toList.mapM st.decCI with
        | none => simp [hcs] at hb
        | some cs =>
          unfold EnvT.findH at hf
          split at hf
          · exact ConLecheX86.Link.EnvGrow.mapM_some_isSome hcs
              (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hf))
          · simp at hf

/-- **The view's lookup is found exactly where con-leche's `find?` is** (M4a
`NamesLink.findV_isSome_iff`). -/
theorem findV_isSome_iff_si' {st : Store} {V : EnvV} {env : Env} (hV : EnvOKV st V env)
    {h : Handle} {N : Name} (hd : st.decodeN h = some N) :
    (V.findV st h).isSome = (env.find? N).isSome := by
  rw [← hV.find h N hd]
  cases hf : V.findV st h with
  | none => rfl
  | some c =>
    have hc := findV_decCI_isSome_si' hV hf
    simp only [Option.isSome_some, Option.bind_some]
    exact hc.symm

theorem mapM_all_false_si' {α β : Type} {f : α → Option β} {p : α → Bool} {q : β → Bool}
    (hpq : ∀ a b, f a = some b → p a = q b) :
    ∀ (l : List α) (l' : List β), l.mapM f = some l' →
      ((∀ x ∈ l, p x = false) ↔ (∀ y ∈ l', q y = false))
  | [], l', h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; simp
  | a :: l, l', h => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl] at h
      | some bs =>
        simp only [ha, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at h
        subst h
        have ih := mapM_all_false_si' hpq l bs hl
        simp only [List.mem_cons, forall_eq_or_imp, hpq a b ha, ih]

/-- **The view's table lookup is absent exactly where con-leche's `findTable?` is** (the scan's name
compare is the handle compare, M1's `beq_decodeN`). -/
theorem findTableV_isNone_si' {st : Store} (hwf : st.WF) {V : EnvV} {env : Env}
    (hV : EnvOKV st V env) {T : Handle} {TN : Name} (hT : st.decodeN T = some TN) :
    (V.findTableV st T).isNone = (env.findTable? TN).isNone := by
  unfold EnvV.findTableV Env.findTable?
  rw [findV_isSome_iff_si' hV hT]
  by_cases hf : (env.find? TN).isSome = true
  · rw [ite_eq_left hf, ite_eq_left hf]
    have hd := hV.decode
    simp only [EnvV.decode, EnvT.decode] at hd
    cases hcs : V.base.consts.toList.mapM st.decCI with
    | none => simp [hcs] at hd
    | some cs =>
    cases hts : V.base.tables.toList.mapM st.decPT with
    | none => simp [hcs, hts] at hd
    | some ts =>
    cases hos : V.ovl.mapM st.decCI with
    | none => simp [hcs, hts, hos] at hd
    | some os =>
    simp only [hcs, hts, hos, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Option.some.injEq] at hd
    subst hd
    have hpq : ∀ (a : ProjTableH) (b : ProjTable), st.decPT a = some b →
        (a.structName == T) = (b.structName == TN) := by
      intro a b hab
      obtain ⟨sn, lps, c, bs, rfl, hsn, -, -⟩ := denoteProjTable_inv hab
      exact (ConLecheX86.Link.beq_decodeN hwf hsn hT).symm
    have key := mapM_all_false_si' hpq _ _ hts
    rw [Bool.eq_iff_iff, Option.isNone_iff_eq_none, Option.isNone_iff_eq_none, List.find?_eq_none,
      List.find?_eq_none]
    simp only [List.mem_reverse, Bool.not_eq_true]
    exact key
  · rw [ite_eq_right hf, ite_eq_right hf]; rfl

/-- con-ron `IFEnv.find?` in run form: the view's lookup at the state's store. -/
theorem find_run_si' {st : Store} {s s' : σ} {fe : EnvV} {env : Env} {n : Handle} {N : Name}
    {x : Option CInfoH} (hV : EnvOKV st fe env) (hs : IndCtx.store s = st)
    (hn : st.decodeN n = some N)
    (hrun : (fe.find? n : AM σ (Option CInfoH)) s = .ok (x, s')) :
    s' = s ∧ x.isSome = (env.find? N).isSome := by
  unfold EnvV.find? at hrun
  rw [getStore_bind_si'] at hrun
  obtain ⟨hx, hs'⟩ := AM.pure_ok hrun
  refine ⟨hs', ?_⟩
  rw [hx, hs]
  exact findV_isSome_iff_si' hV hn

/-- con-ron `IFEnv.findTable?` in run form. -/
theorem findTable_run_si' {s s' : σ} {fe : EnvV} {T : Handle} {x : Option ProjTableH}
    (hrun : (fe.findTable? T : AM σ (Option ProjTableH)) s = .ok (x, s')) :
    s' = s ∧ x = fe.findTableV (IndCtx.store s) T := by
  unfold EnvV.findTable? at hrun
  rw [getStore_bind_si'] at hrun
  obtain ⟨hx, hs'⟩ := AM.pure_ok hrun
  exact ⟨hs', hx⟩

/-- A well-known name interned: it is already in the store (`EnvOKV.wk`), so the intern answers its
handle and the store stays. -/
theorem internWk_si' {st : Store} {s s' : σ} {fe : EnvV} {env : Env} (k : WkN) {r : Handle}
    (hwf : st.WF) (hctx : st.ctx = []) (hV : EnvOKV st fe env) (hs : IndCtx.store s = st)
    (hrun : Ind.internName k.name s = .ok (r, s')) :
    PStep s s' ∧ IndCtx.store s' = st ∧ st.decodeN r = some k.name := by
  have hok : StateOK s := ⟨hs ▸ hwf, hs ▸ hctx⟩
  have hk : (IndCtx.store s).decodeN (fe.wk.get k) = some k.name := hs ▸ hV.wk k
  obtain ⟨rfl, p, e⟩ := internName_found_si' k.name hok hk hrun
  exact ⟨p, e.trans hs, hV.wk k⟩

/-- The names a node over bytes asks are well-known names. -/
theorem bytesLitNames_wk (x : Handle) :
    ∀ n ∈ (if x < byteMark then strNamesSh else byteNamesSh), ∃ k : WkN, k.name = n := by
  have h1 : ∀ n ∈ byteNamesSh, ∃ k : WkN, k.name = n := by
    simp only [byteNamesSh, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨.natName, rfl⟩, ⟨.natZeroName, rfl⟩, ⟨.natSuccName, rfl⟩, ⟨.byteArrayName, rfl⟩,
      ⟨.byteArrayMkName, rfl⟩, ⟨.arrayName, rfl⟩, ⟨.arrayMkName, rfl⟩, ⟨.uint8Name, rfl⟩,
      ⟨.uint8OfNatName, rfl⟩, ⟨.listName, rfl⟩, ⟨.listNilName, rfl⟩, ⟨.listConsName, rfl⟩⟩
  have h2 : ∀ n ∈ [stringName, stringOfByteArrayName, charOfNatName], ∃ k : WkN, k.name = n := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨.stringName, rfl⟩, ⟨.stringOfByteArrayName, rfl⟩, ⟨.charOfNatName, rfl⟩⟩
  intro n hn
  split at hn
  · rcases List.mem_append.mp hn with h | h
    · exact h1 n h
    · exact h2 n h
  · exact h1 n hn

/-- The names a node over bytes asks are all stored exactly when the literal resolves. -/
theorem resolves_bytesLit {env : Env} {x : Handle} {l : Literal} (h : IsBytesLit x l) :
    (if x < byteMark then strNamesSh else byteNamesSh).all (fun n => (env.find? n).isSome) =
      resolves env (.lit l) := by
  rcases h with ⟨hx, s, rfl⟩ | ⟨hx, b, rfl⟩
  · rw [ite_eq_left hx]
    simp only [strNamesSh, byteNamesSh, List.all_append, List.all_cons, List.all_nil, Bool.and_true, resolves,
      strLitKept, strLitStored, byteLitStored, natLitStored, Bool.and_assoc]
  · rw [ite_eq_right hx]
    simp only [byteNamesSh, List.all_cons, List.all_nil, Bool.and_true, resolves, byteLitStored, natLitStored,
      Bool.and_assoc]

/-- Well-known names interned in turn: the store stays, and the handles decode to the names. -/
theorem internNames_run_si' {st : Store} {fe : EnvV} {env : Env} (hwf : st.WF) (hctx : st.ctx = []) (hV : EnvOKV st fe env) :
    ∀ (ns : List Name) {s s' : σ} {hs : List Handle}, (∀ n ∈ ns, ∃ k : WkN, k.name = n) →
      IndCtx.store s = st → (ns.mapM Ind.internName : AM σ (List Handle)) s = .ok (hs, s') →
      PStep s s' ∧ IndCtx.store s' = st ∧ hs.mapM st.decodeN = some ns
  | [], s, s', hs, _, he, hrun => by
    rw [List.mapM_nil] at hrun
    obtain ⟨rfl, hs'⟩ := AM.pure_ok hrun
    subst hs'
    exact ⟨PStep.refl ⟨he ▸ hwf, he ▸ hctx⟩, he, rfl⟩
  | n :: ns, s, s', hs, hk, he, hrun => by
    rw [List.mapM_cons] at hrun
    obtain ⟨h, s1, g1, y1⟩ := AM.bind_ok hrun
    obtain ⟨k, rfl⟩ := hk n (List.mem_cons_self ..)
    obtain ⟨p1, e1, d1⟩ := internWk_si' k hwf hctx hV he g1
    obtain ⟨hs1, s2, g2, y2⟩ := AM.bind_ok y1
    obtain ⟨p2, e2, d2⟩ :=
      internNames_run_si' hwf hctx hV ns (fun m hm => hk m (List.mem_cons_of_mem _ hm)) e1 g2
    obtain ⟨rfl, hs'⟩ := AM.pure_ok y2
    subst hs'
    exact ⟨p1.trans p2, e2, by rw [List.mapM_cons, d1, d2]; rfl⟩

/-- Names looked up in turn at the view: the state stays, and all are found exactly where con-leche finds them. -/
theorem finds_run_si' {st : Store} {fe : EnvV} {env : Env} (hV : EnvOKV st fe env) {s : σ}
    (he : IndCtx.store s = st) :
    ∀ (hs : List Handle) (ns : List Name) {s' : σ} {cs : List (Option CInfoH)}, hs.mapM st.decodeN = some ns →
      (hs.mapM fe.find? : AM σ (List (Option CInfoH))) s = .ok (cs, s') →
      s' = s ∧ cs.all Option.isSome = ns.all (fun n => (env.find? n).isSome)
  | [], ns, s', cs, hd, hrun => by
    rw [List.mapM_nil] at hrun
    obtain ⟨rfl, hs'⟩ := AM.pure_ok hrun
    obtain rfl : ns = [] := (Option.some.inj hd).symm
    exact ⟨hs', rfl⟩
  | h :: hs, ns, s', cs, hd, hrun => by
    rw [List.mapM_cons] at hrun
    obtain ⟨n, ns', rfl, hn, hns⟩ := mapM_option_cons_inv hd
    obtain ⟨c, s1, g1, y1⟩ := AM.bind_ok hrun
    obtain ⟨q1, f1⟩ := find_run_si' hV he hn g1
    rw [q1] at y1
    obtain ⟨cs1, s2, g2, y2⟩ := AM.bind_ok y1
    obtain ⟨q2, f2⟩ := finds_run_si' hV he hs ns' hns g2
    rw [q2] at y2
    obtain ⟨rfl, hs'⟩ := AM.pure_ok y2
    exact ⟨hs', by simp only [List.all_cons, f1, f2]⟩

/-- con-ron `constsResolve` (`constsResolveSh`, the pure walk), in run form at a view that denotes
`env`: the text's resolution `resolves`; it interns only well-known names, so the store stays. -/
theorem constsResolveSh_run_si' {st : Store} {fe : EnvV} {env : Env} (hwf : st.WF) (hctx : st.ctx = [])
    (hV : EnvOKV st fe env) :
    ∀ (fuel : Nat) (h : Handle) (e : Expr) (s s' : σ) (b : Bool),
      IndCtx.store s = st → st.decodeE h = some e →
      Ind.constsResolveSh fe fuel h s = .ok (b, s') →
      PStep s s' ∧ IndCtx.store s' = st ∧ b = resolves env e
  | 0, h, e, s, s', b, _, _, hrun => by
    simp only [Ind.constsResolveSh] at hrun; exact absurd hrun (fun h => AM.fail_ok h)
  | fuel + 1, h, e, s, s', b, hs, hd, hrun => by
    have hok : StateOK s := ⟨hs ▸ hwf, hs ▸ hctx⟩
    rw [Ind.constsResolveSh] at hrun
    obtain ⟨v, s0, kv, zv⟩ := AM.bind_ok hrun
    obtain ⟨hs0, hv⟩ := view_run_si' kv
    rw [hs0] at zv
    rw [hs] at hv
    have hsh := decodeE_view_si' hwf hv hd
    cases v <;> dsimp only at hsh zv
    case bvar i =>
      subst hsh; obtain ⟨rfl, rfl⟩ := AM.pure_ok zv
      exact ⟨PStep.refl hok, hs, rfl⟩
    case sort u =>
      obtain ⟨U, -, rfl⟩ := hsh; obtain ⟨rfl, rfl⟩ := AM.pure_ok zv
      exact ⟨PStep.refl hok, hs, rfl⟩
    case natLit n =>
      subst hsh
      obtain ⟨nt, t1, g1, y1⟩ := AM.bind_ok zv
      obtain ⟨p1, e1, d1⟩ := internWk_si' (k := .natName) hwf hctx hV hs g1
      obtain ⟨nz, t2, g2, y2⟩ := AM.bind_ok y1
      obtain ⟨p2, e2, d2⟩ := internWk_si' (k := .natZeroName) hwf hctx hV e1 g2
      obtain ⟨ns, t3, g3, y3⟩ := AM.bind_ok y2
      obtain ⟨p3, e3, d3⟩ := internWk_si' (k := .natSuccName) hwf hctx hV e2 g3
      obtain ⟨x1, t4, g4, y4⟩ := AM.bind_ok y3
      obtain ⟨q4, f1⟩ := find_run_si' hV e3 d1 g4
      rw [q4] at y4
      obtain ⟨x2, t5, g5, y5⟩ := AM.bind_ok y4
      obtain ⟨q5, f2⟩ := find_run_si' hV e3 d2 g5
      rw [q5] at y5
      obtain ⟨x3, t6, g6, y6⟩ := AM.bind_ok y5
      obtain ⟨q6, f3⟩ := find_run_si' hV e3 d3 g6
      rw [q6] at y6
      obtain ⟨hb, hs6⟩ := AM.pure_ok y6
      subst hs6
      refine ⟨p1.trans (p2.trans p3), e3, ?_⟩
      rw [hb, f1, f2, f3]; rfl
    case strLit x =>
      obtain ⟨l, hl, rfl⟩ := hsh
      obtain ⟨ns, t1, g1, y1⟩ := AM.bind_ok zv
      obtain ⟨p1, e1, d1⟩ := internNames_run_si' hwf hctx hV _ (bytesLitNames_wk x) hs g1
      obtain ⟨cs, t2, g2, y2⟩ := AM.bind_ok y1
      obtain ⟨q2, f2⟩ := finds_run_si' hV e1 _ _ d1 g2
      rw [q2] at y2
      obtain ⟨hb, hsz⟩ := AM.pure_ok y2
      subst hsz
      exact ⟨p1, e1, by rw [hb, f2, resolves_bytesLit hl]⟩
    case const n us =>
      obtain ⟨N, Us, hN, -, rfl⟩ := hsh
      obtain ⟨x1, u1, k1, z1⟩ := AM.bind_ok zv
      obtain ⟨q1, f1⟩ := find_run_si' hV hs hN k1
      rw [q1] at z1
      obtain ⟨hb, rfl⟩ := AM.pure_ok z1
      exact ⟨PStep.refl hok, hs, by rw [hb, f1]; rfl⟩
    case fvar idx ty =>
      obtain ⟨T, hT, rfl⟩ := hsh
      obtain ⟨p1, e1, hb⟩ := constsResolveSh_run_si' hwf hctx hV fuel ty T s s' b hs hT zv
      exact ⟨p1, e1, by rw [hb]; rfl⟩
    case proj sn i x =>
      obtain ⟨N, X, hN, hX, rfl⟩ := hsh
      obtain ⟨x1, u1, k1, z1⟩ := AM.bind_ok zv
      obtain ⟨q1, f1⟩ := find_run_si' hV hs hN k1
      rw [q1] at z1
      cases hc : x1.isSome
      · rw [hc, ite_eq_right (by decide)] at z1
        obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
        exact ⟨PStep.refl hok, hs, by simp only [resolves, ← f1, hc, Bool.false_and]⟩
      · rw [hc, ite_eq_left (by decide)] at z1
        obtain ⟨p1, e1, hb⟩ := constsResolveSh_run_si' hwf hctx hV fuel x X s s' b hs hX z1
        exact ⟨p1, e1, by simp only [resolves, ← f1, hc, Bool.true_and, hb]⟩
    case app f a =>
      obtain ⟨F, A, hF, hA, rfl⟩ := hsh
      obtain ⟨x1, t1, g1, y1⟩ := AM.bind_ok zv
      obtain ⟨p1, e1, hb1⟩ := constsResolveSh_run_si' hwf hctx hV fuel f F s t1 x1 hs hF g1
      cases x1
      · rw [ite_eq_right (by decide)] at y1
        obtain ⟨rfl, rfl⟩ := AM.pure_ok y1
        exact ⟨p1, e1, by simp only [resolves, ← hb1, Bool.false_and]⟩
      · rw [ite_eq_left (by decide)] at y1
        obtain ⟨p2, e2, hb2⟩ := constsResolveSh_run_si' hwf hctx hV fuel a A t1 s' b e1 hA y1
        exact ⟨p1.trans p2, e2, by simp only [resolves, ← hb1, hb2, Bool.true_and]⟩
    case lam ty bd =>
      obtain ⟨F, A, hF, hA, rfl⟩ := hsh
      obtain ⟨x1, t1, g1, y1⟩ := AM.bind_ok zv
      obtain ⟨p1, e1, hb1⟩ := constsResolveSh_run_si' hwf hctx hV fuel ty F s t1 x1 hs hF g1
      cases x1
      · rw [ite_eq_right (by decide)] at y1
        obtain ⟨rfl, rfl⟩ := AM.pure_ok y1
        exact ⟨p1, e1, by simp only [resolves, ← hb1, Bool.false_and]⟩
      · rw [ite_eq_left (by decide)] at y1
        obtain ⟨p2, e2, hb2⟩ := constsResolveSh_run_si' hwf hctx hV fuel bd A t1 s' b e1 hA y1
        exact ⟨p1.trans p2, e2, by simp only [resolves, ← hb1, hb2, Bool.true_and]⟩
    case forallE ty bd =>
      obtain ⟨F, A, hF, hA, rfl⟩ := hsh
      obtain ⟨x1, t1, g1, y1⟩ := AM.bind_ok zv
      obtain ⟨p1, e1, hb1⟩ := constsResolveSh_run_si' hwf hctx hV fuel ty F s t1 x1 hs hF g1
      cases x1
      · rw [ite_eq_right (by decide)] at y1
        obtain ⟨rfl, rfl⟩ := AM.pure_ok y1
        exact ⟨p1, e1, by simp only [resolves, ← hb1, Bool.false_and]⟩
      · rw [ite_eq_left (by decide)] at y1
        obtain ⟨p2, e2, hb2⟩ := constsResolveSh_run_si' hwf hctx hV fuel bd A t1 s' b e1 hA y1
        exact ⟨p1.trans p2, e2, by simp only [resolves, ← hb1, hb2, Bool.true_and]⟩
    case letE ty w bd =>
      obtain ⟨T, W, B, hT, hW, hB, rfl⟩ := hsh
      obtain ⟨x1, t1, g1, y1⟩ := AM.bind_ok zv
      obtain ⟨p1, e1, hb1⟩ := constsResolveSh_run_si' hwf hctx hV fuel ty T s t1 x1 hs hT g1
      cases x1
      · rw [ite_eq_left (by decide)] at y1
        obtain ⟨rfl, rfl⟩ := AM.pure_ok y1
        exact ⟨p1, e1, by simp only [resolves, ← hb1, Bool.false_and]⟩
      · rw [ite_eq_right (by decide)] at y1
        obtain ⟨x2, t2, g2, y2⟩ := AM.bind_ok y1
        obtain ⟨p2, e2, hb2⟩ := constsResolveSh_run_si' hwf hctx hV fuel w W t1 t2 x2 e1 hW g2
        cases x2
        · rw [ite_eq_right (by decide)] at y2
          obtain ⟨rfl, rfl⟩ := AM.pure_ok y2
          exact ⟨p1.trans p2, e2, by
            simp only [resolves, ← hb1, ← hb2, Bool.false_and, Bool.true_and]⟩
        · rw [ite_eq_left (by decide)] at y2
          obtain ⟨p3, e3, hb3⟩ := constsResolveSh_run_si' hwf hctx hV fuel bd B t2 s' b e2 hB y2
          exact ⟨p1.trans (p2.trans p3), e3, by
            simp only [resolves, ← hb1, ← hb2, hb3, Bool.true_and]⟩

theorem constsResolveFGoSh_run_si' {st : Store} {fe : EnvV} {env : Env} (hwf : st.WF) (hctx : st.ctx = [])
    (hV : EnvOKV st fe env) :
    ∀ (fuel : Nat) (memo : Std.HashMap Handle Bool) (h : Handle) (e : Expr) (s s' : σ) (b : Bool)
      (memo' : Std.HashMap Handle Bool),
      IndCtx.store s = st → MemoOK_si' (resolves env) st memo → st.decodeE h = some e →
      Ind.constsResolveFGoSh fe memo fuel h s = .ok ((b, memo'), s') →
      PStep s s' ∧ IndCtx.store s' = st ∧ b = resolves env e ∧
        MemoOK_si' (resolves env) st memo'
  | 0, memo, h, e, s, s', b, memo', _, _, _, hrun => by
    simp only [Ind.constsResolveFGoSh] at hrun; exact absurd hrun (fun h => AM.fail_ok h)
  | fuel + 1, memo, h, e, s, s', b, memo', hs, hm, hd, hrun => by
    have hok : StateOK s := ⟨hs ▸ hwf, hs ▸ hctx⟩
    rw [Ind.constsResolveFGoSh] at hrun
    obtain ⟨v, s0, kv, zv⟩ := AM.bind_ok hrun
    obtain ⟨hs0, hv⟩ := view_run_si' kv
    rw [hs0] at zv
    rw [hs] at hv
    have hsh := decodeE_view_si' hwf hv hd
    have leaf : (Ind.constsResolveSh fe Ind.coreWalkFuel h >>= fun x => pure (x, memo)) s =
        .ok ((b, memo'), s') →
        PStep s s' ∧ IndCtx.store s' = st ∧ b = resolves env e ∧
          MemoOK_si' (resolves env) st memo' := by
      intro z
      obtain ⟨x, t1, g1, y1⟩ := AM.bind_ok z
      obtain ⟨p1, e1, hx⟩ := constsResolveSh_run_si' hwf hctx hV _ h e s t1 x hs hd g1
      obtain ⟨hr, hs1⟩ := AM.pure_ok y1
      simp only [Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      subst hs1
      exact ⟨p1, e1, hx, hm⟩
    have mhit : ∀ r0, memo[h]? = some r0 →
        (pure (r0, memo) : AM σ (Bool × Std.HashMap Handle Bool)) s = .ok ((b, memo'), s') →
        PStep s s' ∧ IndCtx.store s' = st ∧ b = resolves env e ∧
          MemoOK_si' (resolves env) st memo' := by
      intro r0 hmh z
      obtain ⟨hr, hs1⟩ := AM.pure_ok z
      simp only [Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      subst hs1
      exact ⟨PStep.refl hok, hs, MemoOK_si'.hit hm hd hmh, hm⟩
    have fin : ∀ (t : σ) (X : AM σ (Bool × Std.HashMap Handle Bool)), PStep s t →
        IndCtx.store t = st →
        (∀ p t1, X t = .ok (p, t1) → PStep t t1 ∧ IndCtx.store t1 = st ∧
          p.1 = resolves env e ∧ MemoOK_si' (resolves env) st p.2) →
        (X >>= fun p => pure (p.1, p.2.insert h p.1)) t = .ok ((b, memo'), s') →
        PStep s s' ∧ IndCtx.store s' = st ∧ b = resolves env e ∧
          MemoOK_si' (resolves env) st memo' := by
      intro t X pt _ hX z
      obtain ⟨p, t1, k1, z1⟩ := AM.bind_ok z
      obtain ⟨p1, e1, hp1, hmp⟩ := hX p t1 k1
      obtain ⟨hr, hs1⟩ := AM.pure_ok z1
      simp only [Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      subst hs1
      exact ⟨pt.trans p1, e1, hp1, MemoOK_si'.insert hmp hd hp1⟩
    cases v <;> dsimp only at hsh zv
    case bvar i => exact leaf zv
    case sort u => exact leaf zv
    case natLit n => exact leaf zv
    case strLit x => exact leaf zv
    case const n us => exact leaf zv
    case fvar idx ty =>
      obtain ⟨T, hT, rfl⟩ := hsh
      cases hmh : memo[h]? with
      | some r0 => rw [hmh] at zv; exact mhit r0 hmh zv
      | none =>
        rw [hmh] at zv; dsimp only at zv
        refine fin s _ (PStep.refl hok) hs (fun p t1 k => ?_) zv
        obtain ⟨p1, e1, hb, hm1⟩ :=
          constsResolveFGoSh_run_si' hwf hctx hV fuel memo ty T s t1 p.1 p.2 hs hm hT k
        exact ⟨p1, e1, by rw [hb]; rfl, hm1⟩
    case app f a =>
      obtain ⟨F, A, hF, hA, rfl⟩ := hsh
      cases hmh : memo[h]? with
      | some r0 => rw [hmh] at zv; exact mhit r0 hmh zv
      | none =>
        rw [hmh] at zv; dsimp only at zv
        obtain ⟨⟨b1, m1⟩, t1, g1, y1⟩ := AM.bind_ok zv
        obtain ⟨p1, e1, hb1, hm1⟩ :=
          constsResolveFGoSh_run_si' hwf hctx hV fuel memo f F s t1 b1 m1 hs hm hF g1
        obtain ⟨⟨b2, m2⟩, t2, g2, y2⟩ := AM.bind_ok y1
        obtain ⟨p2, e2, hb2, hm2⟩ :=
          constsResolveFGoSh_run_si' hwf hctx hV fuel m1 a A t1 t2 b2 m2 e1 hm1 hA g2
        refine fin t2 _ (p1.trans p2) e2 (fun p t3 k => ?_) y2
        obtain ⟨rfl, rfl⟩ := AM.pure_ok k
        exact ⟨PStep.refl ⟨e2 ▸ hwf, e2 ▸ hctx⟩, e2, by simp only [resolves, hb1, hb2], hm2⟩
    case lam ty bd =>
      obtain ⟨F, A, hF, hA, rfl⟩ := hsh
      cases hmh : memo[h]? with
      | some r0 => rw [hmh] at zv; exact mhit r0 hmh zv
      | none =>
        rw [hmh] at zv; dsimp only at zv
        obtain ⟨⟨b1, m1⟩, t1, g1, y1⟩ := AM.bind_ok zv
        obtain ⟨p1, e1, hb1, hm1⟩ :=
          constsResolveFGoSh_run_si' hwf hctx hV fuel memo ty F s t1 b1 m1 hs hm hF g1
        obtain ⟨⟨b2, m2⟩, t2, g2, y2⟩ := AM.bind_ok y1
        obtain ⟨p2, e2, hb2, hm2⟩ :=
          constsResolveFGoSh_run_si' hwf hctx hV fuel m1 bd A t1 t2 b2 m2 e1 hm1 hA g2
        refine fin t2 _ (p1.trans p2) e2 (fun p t3 k => ?_) y2
        obtain ⟨rfl, rfl⟩ := AM.pure_ok k
        exact ⟨PStep.refl ⟨e2 ▸ hwf, e2 ▸ hctx⟩, e2, by simp only [resolves, hb1, hb2], hm2⟩
    case forallE ty bd =>
      obtain ⟨F, A, hF, hA, rfl⟩ := hsh
      cases hmh : memo[h]? with
      | some r0 => rw [hmh] at zv; exact mhit r0 hmh zv
      | none =>
        rw [hmh] at zv; dsimp only at zv
        obtain ⟨⟨b1, m1⟩, t1, g1, y1⟩ := AM.bind_ok zv
        obtain ⟨p1, e1, hb1, hm1⟩ :=
          constsResolveFGoSh_run_si' hwf hctx hV fuel memo ty F s t1 b1 m1 hs hm hF g1
        obtain ⟨⟨b2, m2⟩, t2, g2, y2⟩ := AM.bind_ok y1
        obtain ⟨p2, e2, hb2, hm2⟩ :=
          constsResolveFGoSh_run_si' hwf hctx hV fuel m1 bd A t1 t2 b2 m2 e1 hm1 hA g2
        refine fin t2 _ (p1.trans p2) e2 (fun p t3 k => ?_) y2
        obtain ⟨rfl, rfl⟩ := AM.pure_ok k
        exact ⟨PStep.refl ⟨e2 ▸ hwf, e2 ▸ hctx⟩, e2, by simp only [resolves, hb1, hb2], hm2⟩
    case letE ty w bd =>
      obtain ⟨T, W, B, hT, hW, hB, rfl⟩ := hsh
      cases hmh : memo[h]? with
      | some r0 => rw [hmh] at zv; exact mhit r0 hmh zv
      | none =>
        rw [hmh] at zv; dsimp only at zv
        obtain ⟨⟨b1, m1⟩, t1, g1, y1⟩ := AM.bind_ok zv
        obtain ⟨p1, e1, hb1, hm1⟩ :=
          constsResolveFGoSh_run_si' hwf hctx hV fuel memo ty T s t1 b1 m1 hs hm hT g1
        obtain ⟨⟨b2, m2⟩, t2, g2, y2⟩ := AM.bind_ok y1
        obtain ⟨p2, e2, hb2, hm2⟩ :=
          constsResolveFGoSh_run_si' hwf hctx hV fuel m1 w W t1 t2 b2 m2 e1 hm1 hW g2
        obtain ⟨⟨b3, m3⟩, t3, g3, y3⟩ := AM.bind_ok y2
        obtain ⟨p3, e3, hb3, hm3⟩ :=
          constsResolveFGoSh_run_si' hwf hctx hV fuel m2 bd B t2 t3 b3 m3 e2 hm2 hB g3
        refine fin t3 _ (p1.trans (p2.trans p3)) e3 (fun p t4 k => ?_) y3
        obtain ⟨rfl, rfl⟩ := AM.pure_ok k
        exact ⟨PStep.refl ⟨e3 ▸ hwf, e3 ▸ hctx⟩, e3, by simp only [resolves, hb1, hb2, hb3], hm3⟩
    case proj sn i x =>
      obtain ⟨N, X, hN, hX, rfl⟩ := hsh
      cases hmh : memo[h]? with
      | some r0 => rw [hmh] at zv; exact mhit r0 hmh zv
      | none =>
        rw [hmh] at zv; dsimp only at zv
        obtain ⟨⟨b1, m1⟩, t1, g1, y1⟩ := AM.bind_ok zv
        obtain ⟨p1, e1, hb1, hm1⟩ :=
          constsResolveFGoSh_run_si' hwf hctx hV fuel memo x X s t1 b1 m1 hs hm hX g1
        obtain ⟨o, t2, g2, y2⟩ := AM.bind_ok y1
        obtain ⟨q2, f2⟩ := find_run_si' hV e1 hN g2
        rw [q2] at y2
        refine fin t1 _ p1 e1 (fun p t3 k => ?_) y2
        obtain ⟨rfl, rfl⟩ := AM.pure_ok k
        exact ⟨PStep.refl ⟨e1 ▸ hwf, e1 ▸ hctx⟩, e1, by simp only [resolves, f2, hb1], hm1⟩

theorem constsResolveFFast_run_si' {fe : EnvV} {env : Env} {s s' : σ} {e : Handle} {eP : Expr}
    {b : Bool} (hok : StateOK s) (hV : EnvOKV (IndCtx.store s) fe env)
    (hd : (IndCtx.store s).decodeE e = some eP)
    (hrun : Ind.constsResolveFFast fe e s = .ok (b, s')) :
    PStep s s' ∧ IndCtx.store s' = IndCtx.store s ∧ b = resolves env eP := by
  unfold Ind.constsResolveFFast at hrun
  obtain ⟨⟨r0, m⟩, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, e1, hr0, -⟩ := constsResolveFGoSh_run_si' hok.wf hok.ctx hV _ ∅ e eP s s1 r0 m rfl
    (MemoOK_si'.empty _ _) hd k1
  obtain ⟨hb, hs⟩ := AM.pure_ok z1
  subst hs
  exact ⟨p1, e1, by rw [hb]; exact hr0⟩

/-- con-ron `allM_E_ckQ`, on our model: a body that keeps the
store, run over a list that denotes. -/
theorem allM_E_si' {st : Store} (hwf : st.WF) (hctx : st.ctx = []) {f : Handle → AM σ Bool} {F : Expr → Bool}
    (hf : ∀ (e : Handle) (eP : Expr) (s₀ s' : σ) (x : Bool), IndCtx.store s₀ = st →
      st.decodeE e = some eP → f e s₀ = .ok (x, s') →
      PStep s₀ s' ∧ IndCtx.store s' = st ∧ x = F eP) :
    ∀ (es : List Handle) (esP : List Expr) (s₀ s' : σ) (x : Bool),
      IndCtx.store s₀ = st → denoteEList st es = some esP →
      es.allM f s₀ = .ok (x, s') → PStep s₀ s' ∧ IndCtx.store s' = st ∧ x = esP.all F
  | [], esP, s₀, s', x, hs, h, hrun => by
    simp only [denoteEList, Option.some.injEq] at h
    subst h
    rw [List.allM_nil] at hrun
    obtain ⟨rfl, hs'⟩ := AM.pure_ok hrun
    subst hs'
    exact ⟨PStep.refl ⟨hs ▸ hwf, hs ▸ hctx⟩, hs, rfl⟩
  | e :: es, esP, s₀, s', x, hs, h, hrun => by
    simp only [denoteEList] at h
    cases he : Store.decodeE st e with
    | none => rw [he] at h; exact nomatch h
    | some eP =>
    cases hr : denoteEList st es with
    | none => rw [he, hr] at h; exact nomatch h
    | some rest =>
    rw [he, hr] at h
    obtain rfl := (Option.some.inj h).symm
    rw [List.allM_cons] at hrun
    obtain ⟨c, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, e1, hc⟩ := hf e eP s₀ s1 c hs he k1
    cases c with
    | false =>
      rw [ite_eq_right (by decide)] at z1
      obtain ⟨rfl, hs'⟩ := AM.pure_ok z1
      subst hs'
      exact ⟨p1, e1, by simp only [List.all_cons, ← hc, Bool.false_and]⟩
    | true =>
      rw [ite_eq_left (by decide)] at z1
      obtain ⟨p2, e2, hx⟩ := allM_E_si' hwf hctx hf es rest s1 s' x e1 hr z1
      exact ⟨p1.trans p2, e2, by simp only [List.all_cons, ← hc, Bool.true_and, hx]⟩

theorem checkStructProjTable_run_store {fe : EnvV} {env : Env}
    {t : ProjTableH} {tP : ProjTable} {s₀ s' : σ} {r : Unit} (hok : StateOK s₀)
    (ht : Store.decPT (IndCtx.store s₀) t = some tP) (hienvS : EnvOKV (IndCtx.store s₀) fe env)
    (hrun : Ind.checkStructProjTable t fe s₀ = .ok (r, s')) :
    PStep s₀ s' ∧ IndCtx.store s' = IndCtx.store s₀ ∧
      @ConLeche.checkStructProjTable CheckM _ _ tP env = .ok () := by
  obtain ⟨TP, lpsP, cP, bodiesP, rfl, hT, hlps, hbodies⟩ := denoteProjTable_inv ht
  have hV : EnvOKV (IndCtx.store s₀) fe env := hienvS
  have hnever : ∀ {α β : Type} {e : Ind.CheckError} {g : α → AM σ β},
      AM.Never ((Ind.fail e : AM σ α) >>= g) := fun {_ _ _ _} => AM.Never.fail_any
  simp only [Ind.checkStructProjTable] at hrun
  have hbl : denoteEList (IndCtx.store s₀) t.bodies.toList = some bodiesP.toList := by
    have h' : denoteEArray (IndCtx.store s₀) t.bodies = some bodiesP := hbodies
    simp only [denoteEArray] at h'
    split at h'
    · rename_i xs hxs
      obtain rfl := (Option.some.inj h').symm
      simpa using hxs
    · exact nomatch h'
  obtain ⟨sc, s₃, k3, z3⟩ := AM.bind_ok hrun
  obtain ⟨p3, e3, hsc⟩ := allM_E_si' (st := IndCtx.store s₀) hok.wf hok.ctx
    (F := fun b => !b.hasFvar && b.allLevelParamsDefined lpsP && resolves env b &&
      b.looseBVarsBounded (t.numParams + 1))
    (fun e eP u0 u x hu he hrun => by
      have hok0 : StateOK u0 := ⟨hu ▸ hok.wf, hu ▸ hok.ctx⟩
      have he0 : (IndCtx.store u0).decodeE e = some eP := hu ▸ he
      obtain ⟨b1, t1, g1, y1⟩ := AM.bind_ok hrun
      obtain ⟨h11, hb1⟩ := hasFvarFast_run_si' hok0 he0 g1
      rw [h11] at y1
      obtain ⟨b2, t2, g2, y2⟩ := AM.bind_ok y1
      obtain ⟨h21, hb2⟩ := allLevelParamsDefined_run_si' hok0 (hu ▸ hlps) he0 g2
      rw [h21] at y2
      obtain ⟨b3, t3, g3, y3⟩ := AM.bind_ok y2
      obtain ⟨p3, e3, hb3⟩ := constsResolveFFast_run_si' (env := env) hok0 (hu ▸ hV) he0 g3
      have he3 : (IndCtx.store t3).decodeE e = some eP := by rw [e3]; exact he0
      obtain ⟨b4, t4, g4, y4⟩ := AM.bind_ok y3
      obtain ⟨h41, hb4⟩ := looseBVarsBoundedFast_run_si' p3.ok he3 g4
      rw [h41] at y4
      obtain ⟨hx, hs4⟩ := AM.pure_ok y4
      subst hs4
      refine ⟨p3, e3.trans hu, ?_⟩
      rw [hx, hb1, hb2, hb3, hb4])
    t.bodies.toList bodiesP.toList s₀ s₃ sc rfl hbl k3
  obtain ⟨hg1, z4⟩ := AM.dunless_ok hnever z3
  obtain ⟨o1, s4, k4, z5⟩ := AM.bind_ok z4
  obtain ⟨hs4, ho1⟩ := find_run_si' hV e3 hT k4
  rw [hs4] at z5
  obtain ⟨hg2, z6⟩ := AM.dunless_ok hnever z5
  obtain ⟨o2, s5, k5, z7⟩ := AM.bind_ok z6
  obtain ⟨hs5, ho2⟩ := findTable_run_si' k5
  rw [hs5] at z7
  obtain ⟨hg3, z8⟩ := AM.dunless_ok (AM.Never.fail _) z7
  obtain ⟨-, hs'⟩ := AM.pure_ok z8
  subst hs'
  have hg2' : (env.find? TP).isSome = true := by rw [← ho1]; exact hg2
  have hg3' : (env.findTable? TP).isNone = true := by
    rw [← findTableV_isNone_si' hok.wf hV hT, ← e3, ← ho2]; exact hg3
  have hsize : t.bodies.size = t.numFields := hg1.1
  have hall : (bodiesP.toList.all fun b => !b.hasFvar && b.allLevelParamsDefined lpsP &&
      b.constsResolve env && b.looseBVarsBounded (t.numParams + 1)) = true := by
    have h0 := hg1.2
    rw [hsc, List.all_eq_true] at h0
    rw [List.all_eq_true]
    intro b hb
    have h1 := h0 b hb
    simp only [Bool.and_eq_true] at h1 ⊢
    exact ⟨⟨h1.1.1, constsResolve_of_resolves h1.1.2⟩, h1.2⟩
  have hsizeP : bodiesP.size = t.numFields := by
    rw [← hsize]
    have := denoteEList_length_si' _ _ hbl
    simpa using this
  refine ⟨p3, e3, ?_⟩
  simp only [ConLeche.checkStructProjTable]
  rw [ite_eq_left ⟨hsizeP, by rw [← Array.all_toList]; exact hall⟩,
    ite_eq_left hg2', ite_eq_left hg3']
  rfl

/-- `checkStructProjTable_run_store` in the tier's form. -/
theorem checkStructProjTable_run (fe : EnvV) (env : Env)
    (t : ProjTableH) (tP : ProjTable) :
    PSpecP σ
      (fun st => Store.decPT st t = some tP ∧ IFEnvOKS env fe st)
      (Ind.checkStructProjTable t fe)
      (fun _ _ => @ConLeche.checkStructProjTable CheckM _ _ tP env = .ok ()) := by
  intro s₀ s' r hok hpre hrun
  obtain ⟨p, -, h⟩ := checkStructProjTable_run_store hok hpre.1 hpre.2 hrun
  exact ⟨p, h⟩

theorem checkStructProjTable_runF (fe : EnvV) (env : Env)
    (t : ProjTableH) (tP : ProjTable) :
    PSpecP σ
      (fun st => Store.decPT st t = some tP ∧ IFEnvOKS env fe st)
      (Ind.checkStructProjTable t fe)
      (fun _ _ => FOk (ConLeche.checkStructProjTable tP env : CheckM Unit) ()) := by
  intro s₀ s' r hok hpre hrun
  obtain ⟨hstep, hP⟩ := checkStructProjTable_run fe env t tP s₀ s' r hok hpre hrun
  exact ⟨hstep, hP⟩

end ConLecheX86.Link.Ind
