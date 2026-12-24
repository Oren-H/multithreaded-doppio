-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module
public import ConLecheX86.M4b.Proof.BlockTail
public import ConLecheX86.M4b.Proof.Install
public import ConLeche.Kernel.Inductives.IotaRead
public import ConLecheX86.M4b.Proof.Frame
public import ConLecheX86.M4b.Proof.Compat
public import ConLecheX86.M4b.Proof.Sk.Need
public import Std.WP
public import ConLecheX86.M3a.LiftLink
public import ConLecheX86.M3a.Inst1Link
public import ConLecheX86.M3k.EnvGrow
public import ConLecheX86.M4b.Proof.NewText

@[expose] public section

namespace ConLecheX86.Link.Ind

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option experimental.vcgen true
set_option maxHeartbeats 1000000

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Ind Std.WP

variable {σ : Type} [IndCtx σ] [IndLaw σ] {Pf : Env}
open scoped Lean.Order

private structure GS_ir' (s s' : σ) : Prop where
  ok : StateOK s'
  ext : (IndCtx.store s).Ext (IndCtx.store s')
  kok : ∀ (P env : Env) (V : EnvV), KOK P env V s → KOK P env V s'

private theorem GS_ir'.refl {s : σ} (h : StateOK s) : GS_ir' s s :=
  ⟨h, Store.Ext.refl _, fun _ _ _ hk => hk⟩

private theorem GS_ir'.trans {a b c : σ} (h₁ : GS_ir' a b) (h₂ : GS_ir' b c) : GS_ir' a c :=
  ⟨h₂.ok, h₁.ext.trans h₂.ext, fun P env V hk => h₂.kok P env V (h₁.kok P env V hk)⟩

/-- The frame's `PStep` is a `GS_ir'` step. -/
private theorem GS_ir'.ofP {s s' : σ} (p : PStep s s') : GS_ir' s s' :=
  ⟨p.ok, p.ext, p.kok⟩

private theorem GS_ir'.toCore {P env : Env} {fe : EnvV} {s s' : σ} (g : GS_ir' s s')
    (hc : CheckOK P env fe s) : CoreStep P env fe s s' :=
  ⟨⟨g.ok, g.kok P env fe hc.kok, hc.ext⟩, g.ext⟩

private theorem GS_ir'.check {P env : Env} {fe : EnvV} {s s' : σ} (g : GS_ir' s s')
    (hc : CheckOK P env fe s) : CheckOK P env fe s' := (g.toCore hc).ok

private theorem GS_ir'.of_grows {s : σ} {st' : Store} (hok : StateOK s) (hwf' : st'.WF)
    (hg : Kept.Grows (IndCtx.store s) st') : GS_ir' s (IndCtx.setStore s st') := by
  have e := (hI (σ := σ)).store_set s st'
  refine ⟨⟨?_, ?_⟩, ?_, fun P env V hk => (hI (σ := σ)).grow hk hg hwf'⟩
  · rw [e]; exact hwf'
  · rw [e]; exact hg.ext.ctx.trans hok.ctx
  · rw [e]; exact hg.ext

private theorem mapM_option_cons_inv_ir' {α β : Type} {f : α → Option β} {x : α} {xs : List α}
    {ys : List β} (h : (x :: xs).mapM f = some ys) :
    ∃ y ys', ys = y :: ys' ∧ f x = some y ∧ xs.mapM f = some ys' := by
  simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨y, hy, ys', hys, rfl⟩ := h
  exact ⟨y, ys', rfl, hy, hys⟩

private theorem ovl_find_bind_ir' {st : Store} (hwf : st.WF) {n : Handle} {N : ConLeche.Name}
    (hN : st.decodeN n = some N) : ∀ {cs : List CInfoH} {os : List ConstantInfo},
    cs.mapM st.decCI = some os →
    (cs.find? (fun c => c.cv.name == n)).bind st.decCI = os.find? (·.name == N)
  | [], os, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; rw [List.find?_nil, List.find?_nil]; rfl
  | c :: cs, os, h => by
    obtain ⟨ci, os', rfl, hc, hcs⟩ := mapM_option_cons_inv_ir' h
    have hb : (c.cv.name == n) = (ci.name == N) := (beq_decodeN hwf (EnvGrow.decCI_name hc) hN).symm
    simp only [List.find?_cons, hb]
    cases ci.name == N with
    | true => simp [hc]
    | false => exact ovl_find_bind_ir' hwf hN hcs

/-- BlockTail's `EnvOKV.of_base_bt'`: **a view's invariant from its table's**: at a well-formed store,
a view whose table satisfies `EnvOK` and which decodes to `env` (with good well-known handles)
satisfies `EnvOKV`. -/
private theorem EnvOKV.of_base_ir' {st : Store} {V : EnvV} {P env : Env} (hwf : st.WF)
    (hb : EnvOK st V.base P) (hd : V.decode st = some env) (hwk : WkOK st V.wk) :
    EnvOKV st V env where
  decode := hd
  wk := hwk
  find := by
    intro n N hN
    have hd' := hd
    simp only [EnvV.decode, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hd'
    obtain ⟨envb, henvb, os, hos, rfl⟩ := hd'
    rw [hb.decode] at henvb
    cases henvb
    have hov := ovl_find_bind_ir' hwf hN hos
    unfold EnvV.findV
    simp only [Env.find?, List.find?_append]
    cases hf : V.ovl.find? (fun c => c.cv.name == n) with
    | some c =>
      rw [hf] at hov
      simp only at hov ⊢
      rw [← hov]
      have hsome := EnvGrow.mapM_some_isSome hos (List.mem_of_find?_eq_some hf)
      cases hci : st.decCI c with
      | none => rw [hci] at hsome; exact absurd hsome (by simp)
      | some ci => simp [hci]
    | none =>
      rw [hf] at hov
      simp only [Option.bind_none] at hov
      rw [← hov]
      have := hb.find n N hN
      simp only [Env.find?] at this
      simpa using this

/-- BlockTail's `EnvOKV.mono_kok_bt'`: **`EnvOKV` along a store's growth**, given the core's invariant
at the new state at a view of the same table (the model's name words may move; the table's `EnvOK`
pins its lookups). -/
private theorem EnvOKV.mono_kok_ir' {st : Store} {s' : σ} {fe : EnvV} {env : Env}
    (h : EnvOKV st fe env) (hok : StateOK s') (hx : Store.Ext st (IndCtx.store s'))
    {P env₀ : Env} {fe₀ : EnvV} (hk : KOK P env₀ fe₀ s') (hb : fe₀.base = fe.base) :
    EnvOKV (IndCtx.store s') fe env :=
  EnvOKV.of_base_ir' hok.wf (hb ▸ (hI (σ := σ)).base hk) (EnvV.decode_ext hx h.decode)
    (fun k => decodeN_ext hx (h.wk k))

private theorem IFEnvOK.mono_ir' {E : Env} {feR : EnvV} {s s' : σ} (hE : IFEnvOK E feR s)
    (g : GS_ir' s s') : IFEnvOK E feR s' := by
  obtain ⟨P, env₀, fe₀, hk, hb⟩ := hE.kok
  have hk' := g.kok P env₀ fe₀ hk
  exact ⟨EnvOKV.mono_kok_ir' hE.view g.ok g.ext hk' hb, ⟨P, env₀, fe₀, hk', hb⟩⟩

/-- con-ron `AM.triple_of_run`: a triple from every successful run. -/
private theorem triple_of_run_ir' {α : Type} {prog : AM σ α} {P : σ → Prop}
    {Q : α → σ → Prop}
    (h : ∀ (s : σ) (a : α) (s' : σ), P s → prog s = .ok (a, s') → Q a s') :
    ⦃fun s => P s⦄ prog ⦃fun r s'' => Q r s''; ⊤⦄ := by
  refine ⟨fun s hp => ?_⟩
  rw [StateT.wp_apply_eq, StateT.run, Except.wp_apply_eq]
  cases hr : prog s with
  | error e =>
    rw [Lean.Order.pushExcept_error, Lean.Order.top_apply, Lean.Order.top_prop_eq]; trivial

  | ok p => exact h s p.1 p.2 hp hr

/-! ### The store reads -/

private theorem getStore_bind_ir' {α : Type} (f : Store → AM σ α) (s : σ) :
    ((Ind.getStore : AM σ Store) >>= f) s = f (IndCtx.store s) s := rfl

/-- an `if` of `AM` programs, applied to a state. -/
private theorem ite_apply_ir' {α : Type} {c : Prop} [Decidable c] (X Y : AM σ α) (s : σ) :
    (if c then X else Y) s = if c then X s else Y s := by
  split <;> rfl

private theorem getStore_run_ir' {s s' : σ} {st : Store}
    (h : (Ind.getStore : AM σ Store) s = .ok (st, s')) : st = IndCtx.store s ∧ s' = s := by
  have he : ((IndCtx.store s, s) : Store × σ) = (st, s') := Except.ok.inj h
  exact ⟨(congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩

private def nodeTag_ir' : NodeE → ETag
  | .bvar _ => .bvar
  | .fvar _ _ => .fvar
  | .sort _ => .sort
  | .const _ _ => .const
  | .app _ _ => .app
  | .lam _ _ => .lam
  | .forallE _ _ => .forallE
  | .letE _ _ _ => .letE
  | .natLit _ | .strLit _ => .lit
  | .proj _ _ _ => .proj

private theorem tagOf_run_ir' {s s' : σ} {h : Handle} {t : ETag}
    (hrun : tagOf h s = .ok (t, s')) :
    s' = s ∧ ∃ v, (IndCtx.store s).viewE? h = some v ∧ t = nodeTag_ir' v := by
  unfold tagOf at hrun
  rw [getStore_bind_ir'] at hrun
  cases hv : (IndCtx.store s).viewE? h with
  | none => rw [hv] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | some v =>
    rw [hv] at hrun
    cases v <;> (obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun; exact ⟨rfl, _, rfl, rfl⟩)

private theorem nodeTag_of_decode_ir' {st : Store} (hwf : st.WF) {h : Handle} {v : NodeE} {e : Expr}
    (hv : st.viewE? h = some v) (hd : st.decodeE h = some e) : nodeTag_ir' v = exprTag e := by
  have hb : ∀ w, v = .strLit w → nodeTag_ir' v = exprTag e := by
    rintro w rfl
    obtain ⟨l, -, rfl⟩ := decodeE_bytesLit hv hd
    rfl
  rw [decodeE_of_view hwf hv] at hd
  cases v
  case strLit w => exact hb w rfl
  all_goals simp only [opt2, opt3, Option.map_eq_some_iff] at hd
  all_goals first
    | (cases hd; rfl)
    | (obtain ⟨_, -, rfl⟩ := hd; rfl)
    | (split at hd <;> first | (cases hd; rfl) | cases hd)

/-- `tagOf` at a decoding handle: it moves nothing and answers the decode's tag. -/
private theorem tagOf_dec_ir' {s s' : σ} {h : Handle} {t : ETag} {e : Expr}
    (hwf : (IndCtx.store s).WF) (hd : (IndCtx.store s).decodeE h = some e)
    (hrun : tagOf h s = .ok (t, s')) : s' = s ∧ t = exprTag e := by
  obtain ⟨rfl, v, hv, rfl⟩ := tagOf_run_ir' hrun
  exact ⟨rfl, nodeTag_of_decode_ir' hwf hv hd⟩

private theorem viewApp_dec_ir' {s s' : σ} {h : Handle} {fP aP : Expr} {r : Option (Handle × Handle)}
    (hd : (IndCtx.store s).decodeE h = some (.app fP aP)) (hrun : viewApp h s = .ok (r, s')) :
    s' = s ∧ ∃ f a, r = some (f, a) ∧ (IndCtx.store s).decodeE f = some fP ∧
      (IndCtx.store s).decodeE a = some aP := by
  obtain ⟨f, a, hv, -, -, hf, ha⟩ := decodeE_app_inv hd
  unfold viewApp at hrun
  rw [getStore_bind_ir', hv] at hrun
  obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
  exact ⟨rfl, f, a, rfl, hf, ha⟩

private theorem viewBind_lam_ir' {s s' : σ} {h : Handle} {tP bP : Expr} {r : Option (Handle × Handle)}
    (hd : (IndCtx.store s).decodeE h = some (.lam tP bP)) (hrun : viewBind h s = .ok (r, s')) :
    s' = s ∧ ∃ t b, r = some (t, b) ∧ (IndCtx.store s).decodeE t = some tP ∧
      (IndCtx.store s).decodeE b = some bP := by
  obtain ⟨t, b, hv, -, -, ht, hb⟩ := decodeE_lam_inv hd
  unfold viewBind at hrun
  rw [getStore_bind_ir', hv] at hrun
  obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
  exact ⟨rfl, t, b, rfl, ht, hb⟩

private theorem viewBind_pi_ir' {s s' : σ} {h : Handle} {tP bP : Expr} {r : Option (Handle × Handle)}
    (hd : (IndCtx.store s).decodeE h = some (.forallE tP bP)) (hrun : viewBind h s = .ok (r, s')) :
    s' = s ∧ ∃ t b, r = some (t, b) ∧ (IndCtx.store s).decodeE t = some tP ∧
      (IndCtx.store s).decodeE b = some bP := by
  obtain ⟨t, b, hv, -, -, ht, hb⟩ := decodeE_forallE_inv hd
  unfold viewBind at hrun
  rw [getStore_bind_ir', hv] at hrun
  obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
  exact ⟨rfl, t, b, rfl, ht, hb⟩

private theorem viewLet_dec_ir' {s s' : σ} {h : Handle} {tP vP bP : Expr}
    {r : Option (Handle × Handle × Handle)}
    (hd : (IndCtx.store s).decodeE h = some (.letE tP vP bP)) (hrun : viewLet h s = .ok (r, s')) :
    s' = s ∧ ∃ t v b, r = some (t, v, b) ∧ (IndCtx.store s).decodeE t = some tP ∧
      (IndCtx.store s).decodeE v = some vP ∧ (IndCtx.store s).decodeE b = some bP := by
  obtain ⟨t, v, b, hv, -, -, -, ht, hv', hb⟩ := decodeE_letE_inv hd
  unfold viewLet at hrun
  rw [getStore_bind_ir', hv] at hrun
  obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
  exact ⟨rfl, t, v, b, rfl, ht, hv', hb⟩

private theorem viewProj_dec_ir' {s s' : σ} {h : Handle} {nP : ConLeche.Name} {i : Nat} {eP : Expr}
    {r : Option (Handle × Nat × Handle)}
    (hd : (IndCtx.store s).decodeE h = some (.proj nP i eP)) (hrun : viewProj h s = .ok (r, s')) :
    s' = s ∧ ∃ n e, r = some (n, i, e) ∧ (IndCtx.store s).decodeN n = some nP ∧
      (IndCtx.store s).decodeE e = some eP := by
  obtain ⟨n, e, hv, -, -, hn, he⟩ := decodeE_proj_inv hd
  unfold viewProj at hrun
  rw [getStore_bind_ir', hv] at hrun
  obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
  exact ⟨rfl, n, e, rfl, hn, he⟩

private theorem viewConst_dec_ir' {s s' : σ} {h : Handle} {nP : ConLeche.Name} {usP : List Level}
    {r : Option (Handle × Handle)}
    (hd : (IndCtx.store s).decodeE h = some (.const nP usP)) (hrun : viewConst h s = .ok (r, s')) :
    s' = s ∧ ∃ n us, r = some (n, us) ∧ (IndCtx.store s).decodeN n = some nP ∧
      (IndCtx.store s).decodeLs us = some usP := by
  obtain ⟨n, us, hv, -, -, hn, hus⟩ := decodeE_const_inv hd
  unfold viewConst at hrun
  rw [getStore_bind_ir', hv] at hrun
  obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
  exact ⟨rfl, n, us, rfl, hn, hus⟩

private theorem viewSort_dec_ir' {s s' : σ} {h : Handle} {uP : Level} {r : Option Handle}
    (hd : (IndCtx.store s).decodeE h = some (.sort uP)) (hrun : viewSort h s = .ok (r, s')) :
    s' = s ∧ ∃ u, r = some u ∧ (IndCtx.store s).decodeL u = some uP := by
  obtain ⟨u, hv, -, hu⟩ := decodeE_sort_inv hd
  unfold viewSort at hrun
  rw [getStore_bind_ir', hv] at hrun
  obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
  exact ⟨rfl, u, rfl, hu⟩

private theorem viewBVar_dec_ir' {s s' : σ} {h : Handle} {i : Nat} {r : Option Nat}
    (hd : (IndCtx.store s).decodeE h = some (.bvar i)) (hrun : viewBVar h s = .ok (r, s')) :
    s' = s ∧ r = some i := by
  have hv := decodeE_bvar_inv hd
  unfold viewBVar at hrun
  rw [getStore_bind_ir', hv] at hrun
  obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
  exact ⟨rfl, rfl⟩

private theorem readLevelM_run_ir' {s s' : σ} {h : Handle} {u : Level}
    (hrun : readLevelM h s = .ok (u, s')) : s' = s ∧ (IndCtx.store s).decodeL h = some u := by
  unfold readLevelM at hrun
  rw [getStore_bind_ir'] at hrun
  cases hv : (IndCtx.store s).decodeL h with
  | none => rw [hv] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | some w =>
    rw [hv] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, rfl⟩

private theorem readLevelsM_run_ir' {s s' : σ} {h : Handle} {us : List Level}
    (hrun : readLevelsM h s = .ok (us, s')) : s' = s ∧ (IndCtx.store s).decodeLs h = some us := by
  unfold readLevelsM at hrun
  rw [getStore_bind_ir'] at hrun
  cases hv : (IndCtx.store s).decodeLs h with
  | none => rw [hv] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | some w =>
    rw [hv] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, rfl⟩

private theorem readNameM_run_ir' {s s' : σ} {h : Handle} {n : ConLeche.Name}
    (hrun : readNameM h s = .ok (n, s')) : s' = s ∧ (IndCtx.store s).decodeN h = some n := by
  unfold readNameM at hrun
  rw [getStore_bind_ir'] at hrun
  cases hv : (IndCtx.store s).decodeN h with
  | none => rw [hv] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | some w =>
    rw [hv] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, rfl⟩

private theorem readExprM_run_ir' {s s' : σ} {h : Handle} {e : Expr}
    (hrun : readExprM h s = .ok (e, s')) : s' = s ∧ (IndCtx.store s).decodeE h = some e := by
  unfold readExprM at hrun
  rw [getStore_bind_ir'] at hrun
  cases hv : (IndCtx.store s).decodeE h with
  | none => rw [hv] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | some w =>
    rw [hv] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, rfl⟩

private theorem readNames_run_ir' : ∀ (ks : List Handle) {s s' : σ} {KS : List ConLeche.Name},
    (ks.mapM readNameM : AM σ (List ConLeche.Name)) s = .ok (KS, s') →
    s' = s ∧ denoteNList (IndCtx.store s) ks = some KS
  | [], s, s', KS, hrun => by
    simp only [List.mapM_nil] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, rfl⟩
  | k :: ks, s, s', KS, hrun => by
    simp only [List.mapM_cons] at hrun
    obtain ⟨n, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨rfl, hn⟩ := readNameM_run_ir' h1
    obtain ⟨ns, s₂, h3, h4⟩ := AM.bind_ok h2
    obtain ⟨rfl, hns⟩ := readNames_run_ir' ks h3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    refine ⟨rfl, ?_⟩
    simp only [denoteNList, hn, hns]

private theorem find?_run_ir' {fe : EnvV} {s s' : σ} {n : Handle} {r : Option CInfoH}
    (hrun : (fe.find? n : AM σ (Option CInfoH)) s = .ok (r, s')) :
    s' = s ∧ r = EnvV.findV (IndCtx.store s) fe n := by
  have e : (fe.find? n : AM σ (Option CInfoH)) s = .ok (EnvV.findV (IndCtx.store s) fe n, s) := rfl
  rw [e] at hrun
  have he := Except.ok.inj hrun
  exact ⟨(congrArg Prod.snd he).symm, (congrArg Prod.fst he).symm⟩

private theorem viewLsLen_run_ir' {s s' : σ} {h : Handle} {r : Option Nat}
    (hrun : (viewLsLen h : AM σ (Option Nat)) s = .ok (r, s')) :
    s' = s ∧ r = (IndCtx.store s).lsLen? h := by
  have e : (viewLsLen h : AM σ (Option Nat)) s = .ok ((IndCtx.store s).lsLen? h, s) := rfl
  rw [e] at hrun
  have he := Except.ok.inj hrun
  exact ⟨(congrArg Prod.snd he).symm, (congrArg Prod.fst he).symm⟩

private theorem viewL_run_ir' {s s' : σ} {h : Handle} {r : NodeL}
    (hrun : (viewL h : AM σ NodeL) s = .ok (r, s')) :
    s' = s ∧ (IndCtx.store s).viewL? h = some r := by
  unfold viewL at hrun
  rw [getStore_bind_ir'] at hrun
  cases hv : (IndCtx.store s).viewL? h with
  | none => rw [hv] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | some w =>
    rw [hv] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, rfl⟩

/-! ### The interns (a `GS_ir'` step: M2's `intern_grows`; the answer's decode: M1's `mk*_spec`) -/

private theorem intern_run_ir' {s s' : σ} {v : Node} {h : Handle} (hok : StateOK s)
    (hk : (IndCtx.store s).KidsOK v) (hrun : (Ind.intern v : AM σ Handle) s = .ok (h, s')) :
    GS_ir' s s' ∧ (IndCtx.store s).intern v = some (h, IndCtx.store s') := by
  unfold Ind.intern at hrun
  rw [getStore_bind_ir'] at hrun
  cases hi : (IndCtx.store s).intern v with
  | none => rw [hi] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | some p =>
    obtain ⟨h', st'⟩ := p
    rw [hi] at hrun
    obtain ⟨u, s₂, hset, hp⟩ := AM.bind_ok hrun
    have hs₂ : s₂ = IndCtx.setStore s st' := AM.modify_ok hset
    subst hs₂
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hp
    have hst := (hI (σ := σ)).store_set s st'
    refine ⟨GS_ir'.of_grows hok (intern_spec hok.wf hk hi).1 (Kept.intern_grows hok.wf hk hi), ?_⟩
    rw [hst]

private theorem internBVarE_run_ir' {s s' : σ} {i : Nat} {h : Handle} (hok : StateOK s)
    (hrun : (internBVarE i : AM σ Handle) s = .ok (h, s')) :
    GS_ir' s s' ∧ (IndCtx.store s').decodeE h = some (.bvar i) := by
  obtain ⟨p, hi⟩ := intern_run_ir' (v := .e (.bvar i)) hok trivial hrun
  exact ⟨p, (mkBVar_spec hok.wf hi).2.2⟩

private theorem internAppE_run_ir' {s s' : σ} {f a : Handle} {fP aP : Expr} {h : Handle}
    (hok : StateOK s) (hf : (IndCtx.store s).decodeE f = some fP)
    (ha : (IndCtx.store s).decodeE a = some aP)
    (hrun : (Ind.internAppE f a : AM σ Handle) s = .ok (h, s')) :
    GS_ir' s s' ∧ (IndCtx.store s').decodeE h = some (.app fP aP) := by
  obtain ⟨hs, hi⟩ := intern_run_ir' hok
    (by simp only [Store.KidsOK, hf, ha, Option.isSome_some, and_self]) hrun
  exact ⟨hs, (mkApp_spec hok.wf hf ha hi).2.2⟩

private theorem internLamE_run_ir' {s s' : σ} {ty b : Handle} {tyP bP : Expr} {h : Handle}
    (hok : StateOK s) (ht : (IndCtx.store s).decodeE ty = some tyP)
    (hb : (IndCtx.store s).decodeE b = some bP)
    (hrun : (Ind.internLamE ty b : AM σ Handle) s = .ok (h, s')) :
    GS_ir' s s' ∧ (IndCtx.store s').decodeE h = some (.lam tyP bP) := by
  obtain ⟨hs, hi⟩ := intern_run_ir' hok
    (by simp only [Store.KidsOK, ht, hb, Option.isSome_some, and_self]) hrun
  exact ⟨hs, (mkLam_spec hok.wf ht hb hi).2.2⟩

private theorem internForallEE_run_ir' {s s' : σ} {ty b : Handle} {tyP bP : Expr} {h : Handle}
    (hok : StateOK s) (ht : (IndCtx.store s).decodeE ty = some tyP)
    (hb : (IndCtx.store s).decodeE b = some bP)
    (hrun : (Ind.internForallEE ty b : AM σ Handle) s = .ok (h, s')) :
    GS_ir' s s' ∧ (IndCtx.store s').decodeE h = some (.forallE tyP bP) := by
  obtain ⟨hs, hi⟩ := intern_run_ir' hok
    (by simp only [Store.KidsOK, ht, hb, Option.isSome_some, and_self]) hrun
  exact ⟨hs, (mkForallE_spec hok.wf ht hb hi).2.2⟩

private theorem internLetEE_run_ir' {s s' : σ} {ty v b : Handle} {tyP vP bP : Expr} {h : Handle}
    (hok : StateOK s) (ht : (IndCtx.store s).decodeE ty = some tyP)
    (hv : (IndCtx.store s).decodeE v = some vP) (hb : (IndCtx.store s).decodeE b = some bP)
    (hrun : (Ind.internLetEE ty v b : AM σ Handle) s = .ok (h, s')) :
    GS_ir' s s' ∧ (IndCtx.store s').decodeE h = some (.letE tyP vP bP) := by
  obtain ⟨hs, hi⟩ := intern_run_ir' hok
    (by simp only [Store.KidsOK, ht, hv, hb, Option.isSome_some, and_self]) hrun
  exact ⟨hs, (mkLetE_spec hok.wf ht hv hb hi).2.2⟩

private theorem internProjE_run_ir' {s s' : σ} {n : Handle} {nm : ConLeche.Name} {i : Nat}
    {e : Handle} {eP : Expr} {h : Handle} (hok : StateOK s)
    (hn : (IndCtx.store s).decodeN n = some nm) (he : (IndCtx.store s).decodeE e = some eP)
    (hrun : (Ind.internProjE n i e : AM σ Handle) s = .ok (h, s')) :
    GS_ir' s s' ∧ (IndCtx.store s').decodeE h = some (.proj nm i eP) := by
  obtain ⟨hs, hi⟩ := intern_run_ir' hok
    (by simp only [Store.KidsOK, hn, he, Option.isSome_some, and_self]) hrun
  exact ⟨hs, (mkProj_spec hok.wf hn he hi).2.2⟩

private theorem internConstE_run_ir' {s s' : σ} {n : Handle} {nm : ConLeche.Name} {us : Handle}
    {usP : List Level} {h : Handle} (hok : StateOK s) (hn : (IndCtx.store s).decodeN n = some nm)
    (hus : (IndCtx.store s).decodeLs us = some usP)
    (hrun : (Ind.internConstE n us : AM σ Handle) s = .ok (h, s')) :
    GS_ir' s s' ∧ (IndCtx.store s').decodeE h = some (.const nm usP) := by
  obtain ⟨hs, hi⟩ := intern_run_ir' hok
    (by simp only [Store.KidsOK, hn, hus, Option.isSome_some, and_self]) hrun
  exact ⟨hs, (mkConst_spec hok.wf hn hus hi).2.2⟩

private theorem internSortE_run_ir' {s s' : σ} {u : Handle} {uP : Level} {h : Handle}
    (hok : StateOK s) (hu : (IndCtx.store s).decodeL u = some uP)
    (hrun : (Ind.internSortE u : AM σ Handle) s = .ok (h, s')) :
    GS_ir' s s' ∧ (IndCtx.store s').decodeE h = some (.sort uP) := by
  obtain ⟨hs, hi⟩ := intern_run_ir' hok (by simp only [Store.KidsOK, hu, Option.isSome_some]) hrun
  exact ⟨hs, (mkSort_spec hok.wf hu hi).2.2⟩

private theorem internFVarE_run_ir' {s s' : σ} {k : Nat} {ty : Handle} {tyP : Expr} {h : Handle}
    (hok : StateOK s) (ht : (IndCtx.store s).decodeE ty = some tyP)
    (hrun : (Ind.internFVarE k ty : AM σ Handle) s = .ok (h, s')) :
    GS_ir' s s' ∧ (IndCtx.store s').decodeE h = some (.fvar k tyP) := by
  obtain ⟨hs, hi⟩ := intern_run_ir' hok (by simp only [Store.KidsOK, ht, Option.isSome_some]) (internFVarE_inv hrun).2
  exact ⟨hs, (mkFVar_spec hok.ctx hok.wf ht ((mkFVar_eq (internFVarE_inv hrun).1).trans hi)).2.2⟩

private theorem zeroLevel_run_ir' {s s' : σ} {u : Handle} (hok : StateOK s)
    (hrun : (Ind.zeroLevel : AM σ Handle) s = .ok (u, s')) :
    GS_ir' s s' ∧ (IndCtx.store s').decodeL u = some .zero := by
  obtain ⟨hs, hi⟩ := intern_run_ir' hok (by simp only [Store.KidsOK]) hrun
  exact ⟨hs, (mkLZero_spec hok.wf hi).2.2⟩

private theorem internS_run_ir' {s s' : σ} {x : String} {h : Handle} (hok : StateOK s)
    (hrun : (Ind.internS x : AM σ Handle) s = .ok (h, s')) :
    GS_ir' s s' ∧ Store.decodeS (IndCtx.store s') h = some x := by
  obtain ⟨p, hi⟩ := intern_run_ir' (v := .s x) hok trivial hrun
  exact ⟨p, (internS_spec hok.wf hi).2.2⟩

private theorem internNAnon_run_ir' {s s' : σ} {h : Handle} (hok : StateOK s)
    (hrun : (Ind.internNNode NodeN.anonymous : AM σ Handle) s = .ok (h, s')) :
    GS_ir' s s' ∧ Store.decodeN (IndCtx.store s') h = some .anonymous := by
  obtain ⟨p, hi⟩ := intern_run_ir' (v := .n .anonymous) hok trivial hrun
  exact ⟨p, (mkNAnon_spec hok.wf hi).2.2⟩

private theorem internNStr_run_ir' {s s' : σ} {p x h : Handle} {np : ConLeche.Name} {sx : String}
    (hok : StateOK s) (hp : Store.decodeN (IndCtx.store s) p = some np)
    (hx : Store.decodeS (IndCtx.store s) x = some sx)
    (hrun : (Ind.internNNode (.str p x) : AM σ Handle) s = .ok (h, s')) :
    GS_ir' s s' ∧ Store.decodeN (IndCtx.store s') h = some (.str np sx) := by
  have hk : (IndCtx.store s).KidsOK (.n (.str p x)) := by
    simp only [Store.KidsOK, hp, hx, Option.isSome_some, and_self]
  obtain ⟨q, hi⟩ := intern_run_ir' hok hk hrun
  exact ⟨q, (mkNStr_spec hok.wf hp hx hi).2.2⟩

private theorem internNNum_run_ir' {s s' : σ} {p h : Handle} {k : Nat} {np : ConLeche.Name}
    (hok : StateOK s) (hp : Store.decodeN (IndCtx.store s) p = some np)
    (hrun : (Ind.internNNode (.num p k) : AM σ Handle) s = .ok (h, s')) :
    GS_ir' s s' ∧ Store.decodeN (IndCtx.store s') h = some (.num np k) := by
  have hk : (IndCtx.store s).KidsOK (.n (.num p k)) := by
    simp only [Store.KidsOK, hp, Option.isSome_some]
  obtain ⟨q, hi⟩ := intern_run_ir' hok hk hrun
  exact ⟨q, (mkNNum_spec hok.wf hp hi).2.2⟩

private theorem internName_run_ir' : ∀ (n : ConLeche.Name) {s s' : σ} {h : Handle}, StateOK s →
    (Ind.internName n : AM σ Handle) s = .ok (h, s') →
    GS_ir' s s' ∧ Store.decodeN (IndCtx.store s') h = some n
  | .anonymous, s, s', h, hok, hrun => by
    simp only [Ind.internName] at hrun
    exact internNAnon_run_ir' hok hrun
  | .str pre x, s, s', h, hok, hrun => by
    simp only [Ind.internName] at hrun
    obtain ⟨p, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨p1, hp⟩ := internName_run_ir' pre hok h1
    obtain ⟨sh, s₂, h3, h4⟩ := AM.bind_ok h2
    obtain ⟨p2, hs⟩ := internS_run_ir' p1.ok h3
    obtain ⟨p3, hd⟩ := internNStr_run_ir' p2.ok (decodeN_ext p2.ext hp) hs h4
    exact ⟨(p1.trans p2).trans p3, hd⟩
  | .num pre k, s, s', h, hok, hrun => by
    simp only [Ind.internName] at hrun
    obtain ⟨p, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨p1, hp⟩ := internName_run_ir' pre hok h1
    obtain ⟨p2, hd⟩ := internNNum_run_ir' p1.ok hp h2
    exact ⟨p1.trans p2, hd⟩

private theorem internLevel_run_ir' : ∀ (u : Level) {s s' : σ} {h : Handle}, StateOK s →
    (Ind.internLevel u : AM σ Handle) s = .ok (h, s') →
    GS_ir' s s' ∧ Store.decodeL (IndCtx.store s') h = some u
  | .zero, s, s', h, hok, hrun => by
    simp only [Ind.internLevel] at hrun
    obtain ⟨p, hi⟩ := intern_run_ir' (v := .l .zero) hok trivial hrun
    exact ⟨p, (mkLZero_spec hok.wf hi).2.2⟩
  | .succ u, s, s', h, hok, hrun => by
    simp only [Ind.internLevel] at hrun
    obtain ⟨a, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨p1, ha⟩ := internLevel_run_ir' u hok h1
    have hk : (IndCtx.store s₁).KidsOK (.l (.succ a)) := by
      simp only [Store.KidsOK, ha, Option.isSome_some]
    obtain ⟨p2, hi⟩ := intern_run_ir' p1.ok hk h2
    exact ⟨p1.trans p2, (mkLSucc_spec p1.ok.wf ha hi).2.2⟩
  | .max u v, s, s', h, hok, hrun => by
    simp only [Ind.internLevel] at hrun
    obtain ⟨a, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨p1, ha⟩ := internLevel_run_ir' u hok h1
    obtain ⟨b, s₂, h3, h4⟩ := AM.bind_ok h2
    obtain ⟨p2, hb⟩ := internLevel_run_ir' v p1.ok h3
    have ha' := decodeL_ext p2.ext ha
    have hk : (IndCtx.store s₂).KidsOK (.l (.max a b)) := by
      simp only [Store.KidsOK, ha', hb, Option.isSome_some, and_self]
    obtain ⟨p3, hi⟩ := intern_run_ir' p2.ok hk h4
    exact ⟨(p1.trans p2).trans p3, (mkLMax_spec p2.ok.wf ha' hb hi).2.2⟩
  | .imax u v, s, s', h, hok, hrun => by
    simp only [Ind.internLevel] at hrun
    obtain ⟨a, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨p1, ha⟩ := internLevel_run_ir' u hok h1
    obtain ⟨b, s₂, h3, h4⟩ := AM.bind_ok h2
    obtain ⟨p2, hb⟩ := internLevel_run_ir' v p1.ok h3
    have ha' := decodeL_ext p2.ext ha
    have hk : (IndCtx.store s₂).KidsOK (.l (.imax a b)) := by
      simp only [Store.KidsOK, ha', hb, Option.isSome_some, and_self]
    obtain ⟨p3, hi⟩ := intern_run_ir' p2.ok hk h4
    exact ⟨(p1.trans p2).trans p3, (mkLIMax_spec p2.ok.wf ha' hb hi).2.2⟩
  | .param n, s, s', h, hok, hrun => by
    simp only [Ind.internLevel] at hrun
    obtain ⟨a, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨p1, ha⟩ := internName_run_ir' n hok h1
    have hk : (IndCtx.store s₁).KidsOK (.l (.param a)) := by
      simp only [Store.KidsOK, ha, Option.isSome_some]
    obtain ⟨p2, hi⟩ := intern_run_ir' p1.ok hk h2
    exact ⟨p1.trans p2, (mkLParam_spec p1.ok.wf ha hi).2.2⟩

private theorem internLevelList_run_ir' : ∀ (us : List Level) {s s' : σ} {hs : List Handle},
    StateOK s → (us.mapM Ind.internLevel : AM σ (List Handle)) s = .ok (hs, s') →
    GS_ir' s s' ∧ (IndCtx.store s').decodeLList hs = some us
  | [], s, s', hs, hok, hrun => by
    simp only [List.mapM_nil] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨GS_ir'.refl hok, rfl⟩
  | u :: us, s, s', hs, hok, hrun => by
    simp only [List.mapM_cons] at hrun
    obtain ⟨h, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨p1, hd⟩ := internLevel_run_ir' u hok h1
    obtain ⟨t, s₂, h3, h4⟩ := AM.bind_ok h2
    obtain ⟨p2, ht⟩ := internLevelList_run_ir' us p1.ok h3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    refine ⟨p1.trans p2, ?_⟩
    simp only [Store.decodeLList, decodeL_ext p2.ext hd, ht, opt2]

private theorem internLsNode_run_ir' {s s' : σ} {hs : List Handle} {us : List Level} {h : Handle}
    (hok : StateOK s) (hd : (IndCtx.store s).decodeLList hs = some us)
    (hrun : (Ind.internLsNode hs : AM σ Handle) s = .ok (h, s')) :
    GS_ir' s s' ∧ Store.decodeLs (IndCtx.store s') h = some us := by
  have hk : (IndCtx.store s).KidsOK (.ls hs) := by
    have h0 := decodeLList_isSome (IndCtx.store s) hs
    rw [hd] at h0
    exact List.all_eq_true.mp h0.symm
  obtain ⟨p2, hi⟩ := intern_run_ir' (v := .ls hs) hok hk hrun
  exact ⟨p2, (internLs_spec hok.wf hd hi).2.2⟩

private theorem internLevels_run_ir' {s s' : σ} {us : List Level} {h : Handle} (hok : StateOK s)
    (hrun : (Ind.internLevels us : AM σ Handle) s = .ok (h, s')) :
    GS_ir' s s' ∧ Store.decodeLs (IndCtx.store s') h = some us := by
  unfold Ind.internLevels at hrun
  obtain ⟨hs, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨p1, hd⟩ := internLevelList_run_ir' us hok h1
  obtain ⟨p2, hd2⟩ := internLsNode_run_ir' p1.ok hd h2
  exact ⟨p1.trans p2, hd2⟩

/-- con-ron `instLPFast_cstep`, at the pure frame: `viewLs`, then M3a's walk `instLPW`, whose answer
decodes to con-leche's `instantiateLevelParams` of the decodes (NewText's `instLPFast_run_nt`). -/
private theorem instLPFast_run_ir' {fuel : Nat} {s s' : σ} {ks : List Handle} {us e r : Handle}
    {KS : List ConLeche.Name} {US : List Level} {E : Expr} (hok : StateOK s)
    (hks : denoteNList (IndCtx.store s) ks = some KS)
    (hus : Store.decodeLs (IndCtx.store s) us = some US)
    (he : Store.decodeE (IndCtx.store s) e = some E)
    (hrun : (Ind.instLPFast fuel ks us e : AM σ Handle) s = .ok (r, s')) :
    GS_ir' s s' ∧ Store.decodeE (IndCtx.store s') r = some (E.instantiateLevelParams KS US) := by
  obtain ⟨p, h⟩ := instLPFast_run_nt hok hks hus he hrun
  exact ⟨GS_ir'.ofP p, h⟩

/-! ### The walks (M3a's `liftLBW`, `inst1W`, `instLiftW`: a store that grew) -/

private theorem runStoreW_run_ir' {α : Type} {f : Store → Option (α × Store)} {s s' : σ} {a : α}
    (hrun : (runStoreW f : AM σ α) s = .ok (a, s')) :
    ∃ st', f (IndCtx.store s) = some (a, st') ∧ s' = IndCtx.setStore s st' := by
  unfold runStoreW at hrun
  rw [getStore_bind_ir'] at hrun
  cases hf : f (IndCtx.store s) with
  | none => rw [hf] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | some p =>
    obtain ⟨a', st'⟩ := p
    rw [hf] at hrun
    obtain ⟨u, s₂, h3, h4⟩ := AM.bind_ok hrun
    have e3 := AM.modify_ok h3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    exact ⟨st', rfl, e3⟩

private theorem liftFast_run_ir' {fuel n c : Nat} {s s' : σ} {e r : Handle} {E : Expr}
    (hok : StateOK s) (he : (IndCtx.store s).decodeE e = some E)
    (hrun : liftLooseBVarsFast fuel n c e s = .ok (r, s')) :
    GS_ir' s s' ∧ (IndCtx.store s').decodeE r = some (Expr.liftLooseBVars n c E) := by
  unfold liftLooseBVarsFast at hrun
  obtain ⟨st', hf, rfl⟩ := runStoreW_run_ir' hrun
  obtain ⟨hwf', hg, hr⟩ := liftLBW_spec hok.wf he hf
  refine ⟨GS_ir'.of_grows hok hwf' hg, ?_⟩
  rw [(hI (σ := σ)).store_set]; exact hr

private theorem instantiate1Fast_run_ir' {fuel : Nat} {s s' : σ} {e v r : Handle} {E V : Expr}
    {d : Nat} (hok : StateOK s) (he : (IndCtx.store s).decodeE e = some E)
    (hv : (IndCtx.store s).decodeE v = some V)
    (hrun : instantiate1Fast fuel e v d s = .ok (r, s')) :
    GS_ir' s s' ∧ (IndCtx.store s').decodeE r = some (E.instantiate1 V d) := by
  unfold instantiate1Fast at hrun
  obtain ⟨st', hf, rfl⟩ := runStoreW_run_ir' hrun
  obtain ⟨hwf', hg, hr⟩ := inst1W_spec hok.wf he hv hf
  refine ⟨GS_ir'.of_grows hok hwf' hg, ?_⟩
  rw [(hI (σ := σ)).store_set]; exact hr

private theorem instantiateLiftFast_run_ir' {fuel : Nat} {s s' : σ} {e r : Handle}
    {vs : Array Handle} {Vs : List Expr} {E : Expr} {d : Nat} (hok : StateOK s)
    (hvs : ValsDec (IndCtx.store s) vs.reverse Vs) (he : (IndCtx.store s).decodeE e = some E)
    (hrun : Ind.instantiateLiftFast fuel e vs d s = .ok (r, s')) :
    GS_ir' s s' ∧ (IndCtx.store s').decodeE r = some (E.instantiateLift Vs d) := by
  unfold Ind.instantiateLiftFast at hrun
  obtain ⟨st', hf, rfl⟩ := runStoreW_run_ir' hrun
  obtain ⟨hwf', hg, hr⟩ := instLiftW_spec hok.wf he hvs hf
  refine ⟨GS_ir'.of_grows hok hwf' hg, ?_⟩
  rw [(hI (σ := σ)).store_set]; exact hr

/-! ### Lists of handles -/

private theorem denoteEList_ext_ir' {st st' : Store} (hx : Store.Ext st st') :
    ∀ {bs : List Handle} {xs : List Expr}, denoteEList st bs = some xs → denoteEList st' bs = some xs
  | [], _, h => h
  | b :: bs, xs, h => by
    simp only [denoteEList] at h ⊢
    cases hb : st.decodeE b with
    | none => rw [hb] at h; simp at h
    | some x =>
      cases hr : denoteEList st bs with
      | none => rw [hb, hr] at h; simp at h
      | some ys =>
        rw [hb, hr] at h
        rw [decodeE_ext hx hb, denoteEList_ext_ir' hx hr]
        exact h

private theorem denoteNList_ext_ir' {st st' : Store} (hx : Store.Ext st st') :
    ∀ {bs : List Handle} {xs : List ConLeche.Name}, denoteNList st bs = some xs →
      denoteNList st' bs = some xs
  | [], _, h => h
  | b :: bs, xs, h => by
    simp only [denoteNList] at h ⊢
    cases hb : st.decodeN b with
    | none => rw [hb] at h; simp at h
    | some x =>
      cases hr : denoteNList st bs with
      | none => rw [hb, hr] at h; simp at h
      | some ys =>
        rw [hb, hr] at h
        rw [decodeN_ext hx hb, denoteNList_ext_ir' hx hr]
        exact h

private theorem denoteRules_ext_ir' {st st' : Store} (hx : Store.Ext st st') :
    ∀ {bs : List RecRuleH} {xs : List RecRule}, denoteRules st bs = some xs →
      denoteRules st' bs = some xs
  | [], _, h => h
  | b :: bs, xs, h => by
    simp only [denoteRules] at h ⊢
    cases hb : st.decRule b with
    | none => rw [hb] at h; simp at h
    | some x =>
      cases hr : denoteRules st bs with
      | none => rw [hb, hr] at h; simp at h
      | some ys =>
        rw [hb, hr] at h
        rw [decRule_ext hx hb, denoteRules_ext_ir' hx hr]
        exact h

private theorem denoteCIList_ext_ir' {st st' : Store} (hx : Store.Ext st st') :
    ∀ {bs : List CInfoH} {xs : List ConstantInfo}, denoteCIList st bs = some xs →
      denoteCIList st' bs = some xs
  | [], _, h => h
  | b :: bs, xs, h => by
    simp only [denoteCIList] at h ⊢
    cases hb : st.decCI b with
    | none => rw [hb] at h; simp at h
    | some x =>
      cases hr : denoteCIList st bs with
      | none => rw [hb, hr] at h; simp at h
      | some ys =>
        rw [hb, hr] at h
        rw [decCI_ext hx hb, denoteCIList_ext_ir' hx hr]
        exact h

private theorem denoteEList_cons_ir' {st : Store} {h : Handle} {hs : List Handle} {x : Expr}
    {xs : List Expr} (h1 : st.decodeE h = some x) (h2 : denoteEList st hs = some xs) :
    denoteEList st (h :: hs) = some (x :: xs) := by
  simp only [denoteEList, h1, h2]

private theorem denoteEList_inv_ir' {st : Store} {h : Handle} {hs : List Handle} {L : List Expr}
    (hd : denoteEList st (h :: hs) = some L) :
    ∃ x xs, L = x :: xs ∧ st.decodeE h = some x ∧ denoteEList st hs = some xs := by
  simp only [denoteEList] at hd
  cases h1 : st.decodeE h with
  | none => rw [h1] at hd; simp at hd
  | some x =>
    cases h2 : denoteEList st hs with
    | none => rw [h1, h2] at hd; simp at hd
    | some xs =>
      rw [h1, h2] at hd
      exact ⟨x, xs, (Option.some.inj hd).symm, rfl, rfl⟩

private theorem denoteEList_append_ir' {st : Store} :
    ∀ {a : List Handle} {as : List Expr} {b : List Handle} {bs : List Expr},
      denoteEList st a = some as → denoteEList st b = some bs →
      denoteEList st (a ++ b) = some (as ++ bs)
  | [], as, b, bs, ha, hb => by
    simp only [denoteEList, Option.some.injEq] at ha; subst ha; simpa using hb
  | x :: a, as, b, bs, ha, hb => by
    obtain ⟨y, ys, rfl, hx, hr⟩ := denoteEList_inv_ir' ha
    simp only [List.cons_append, denoteEList, hx, denoteEList_append_ir' hr hb]

private theorem denoteEList_take_ir' {st : Store} :
    ∀ (n : Nat) {hs : List Handle} {xs : List Expr}, denoteEList st hs = some xs →
      denoteEList st (hs.take n) = some (xs.take n)
  | 0, hs, xs, _ => by simp [denoteEList]
  | n + 1, [], xs, h => by
    simp only [denoteEList, Option.some.injEq] at h
    subst h; simp [denoteEList]
  | n + 1, h :: hs, xs, hd => by
    obtain ⟨x, xs', rfl, h1, h2⟩ := denoteEList_inv_ir' hd
    simp only [List.take_succ_cons]
    exact denoteEList_cons_ir' h1 (denoteEList_take_ir' n h2)

private theorem denoteEList_drop_ir' {st : Store} :
    ∀ (n : Nat) {hs : List Handle} {xs : List Expr}, denoteEList st hs = some xs →
      denoteEList st (hs.drop n) = some (xs.drop n)
  | 0, hs, xs, h => by simpa using h
  | n + 1, [], xs, h => by
    simp only [denoteEList, Option.some.injEq] at h
    subst h; simp [denoteEList]
  | n + 1, h :: hs, xs, hd => by
    obtain ⟨x, xs', rfl, h1, h2⟩ := denoteEList_inv_ir' hd
    simp only [List.drop_succ_cons]
    exact denoteEList_drop_ir' n h2

private theorem denoteEList_length_ir' {st : Store} :
    ∀ {hs : List Handle} {xs : List Expr}, denoteEList st hs = some xs → hs.length = xs.length
  | [], xs, h => by
    simp only [denoteEList, Option.some.injEq] at h; subst h; rfl
  | h :: hs, xs, hd => by
    obtain ⟨x, xs', rfl, -, h2⟩ := denoteEList_inv_ir' hd
    simp only [List.length_cons, denoteEList_length_ir' h2]

private theorem denoteEList_getElem_ir' {st : Store} :
    ∀ {hs : List Handle} {xs : List Expr}, denoteEList st hs = some xs →
      ∀ (i : Nat) (h₁ : i < hs.length) (h₂ : i < xs.length), st.decodeE hs[i] = some xs[i]
  | [], xs, _, i, h₁, _ => absurd h₁ (Nat.not_lt_zero _)
  | h :: hs, xs, hd, i, h₁, h₂ => by
    obtain ⟨x, xs', rfl, e1, e2⟩ := denoteEList_inv_ir' hd
    cases i with
    | zero => exact e1
    | succ i =>
      exact denoteEList_getElem_ir' e2 i (Nat.lt_of_succ_lt_succ h₁) (Nat.lt_of_succ_lt_succ h₂)

private theorem denoteEList_reverse_ir' {st : Store} :
    ∀ {hs : List Handle} {xs : List Expr}, denoteEList st hs = some xs →
      denoteEList st hs.reverse = some xs.reverse
  | [], xs, h => by
    simp only [denoteEList, Option.some.injEq] at h; subst h; rfl
  | h :: hs, xs, hd => by
    obtain ⟨x, xs', rfl, e1, e2⟩ := denoteEList_inv_ir' hd
    simp only [List.reverse_cons]
    exact denoteEList_append_ir' (denoteEList_reverse_ir' e2) (denoteEList_cons_ir' e1 rfl)

private theorem valsDec_of_denote_ir' {st : Store} {hs : List Handle} {xs : List Expr}
    (h : denoteEList st hs = some xs) : ValsDec st hs.toArray xs := by
  refine ⟨?_, fun i h₁ h₂ => ?_⟩
  · simp only [List.size_toArray]; exact denoteEList_length_ir' h
  · simp only [List.getElem_toArray]
    exact denoteEList_getElem_ir' h i (by simpa using h₁) h₂

/-! ### The spine and telescope readers, in run form (read-only) -/

private theorem getAppFn_run_ir' : ∀ (fuel : Nat) {s₀ s' : σ} {h r : Handle} {hP : Expr},
    StateOK s₀ → (IndCtx.store s₀).decodeE h = some hP →
    getAppFn fuel h s₀ = .ok (r, s') → s' = s₀ ∧ (IndCtx.store s₀).decodeE r = some hP.getAppFn
  | 0, _, _, _, _, _, _, _, hrun => by
    simp only [getAppFn] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | fuel + 1, s₀, s', h, r, hP, hok, hd, hrun => by
    simp only [getAppFn] at hrun
    obtain ⟨t, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨rfl, rfl⟩ := tagOf_dec_ir' hok.wf hd k1
    cases hP
    case app fP aP =>
      simp only [exprTag, beq_self_eq_true, ↓reduceIte] at z1
      obtain ⟨o, s2, k2, z2⟩ := AM.bind_ok z1
      obtain ⟨rfl, f, a, rfl, hf, -⟩ := viewApp_dec_ir' hd k2
      obtain ⟨rfl, hr⟩ := getAppFn_run_ir' fuel hok hf z2
      exact ⟨rfl, by simpa only [Expr.getAppFn] using hr⟩
    all_goals
      simp only [exprTag] at z1
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
      exact ⟨rfl, by simpa only [Expr.getAppFn] using hd⟩

private theorem getAppArgs_run_ir' : ∀ (fuel : Nat) {s₀ s' : σ} {h : Handle} {rs : List Handle}
    {hP : Expr}, StateOK s₀ → (IndCtx.store s₀).decodeE h = some hP →
    getAppArgs fuel h s₀ = .ok (rs, s') →
    s' = s₀ ∧ denoteEList (IndCtx.store s₀) rs = some hP.getAppArgs
  | 0, _, _, _, _, _, _, _, hrun => by
    simp only [getAppArgs] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | fuel + 1, s₀, s', h, rs, hP, hok, hd, hrun => by
    simp only [getAppArgs] at hrun
    obtain ⟨t, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨rfl, rfl⟩ := tagOf_dec_ir' hok.wf hd k1
    cases hP
    case app fP aP =>
      simp only [exprTag, beq_self_eq_true, ↓reduceIte] at z1
      obtain ⟨o, s2, k2, z2⟩ := AM.bind_ok z1
      obtain ⟨rfl, f, a, rfl, hf, ha⟩ := viewApp_dec_ir' hd k2
      obtain ⟨as, s3, k3, z3⟩ := AM.bind_ok z2
      obtain ⟨rfl, has⟩ := getAppArgs_run_ir' fuel hok hf k3
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z3
      refine ⟨rfl, ?_⟩
      simp only [Expr.getAppArgs]
      exact denoteEList_append_ir' has (by simp [denoteEList, ha])
    all_goals
      simp only [exprTag] at z1
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
      exact ⟨rfl, by simp only [Expr.getAppArgs]; rfl⟩

private theorem stripPis_run_ir' : ∀ (k : Nat) {s₀ s' : σ} {c : Handle} {cP : Expr}
    {r : Option (List Handle × Handle)}, StateOK s₀ → (IndCtx.store s₀).decodeE c = some cP →
    stripPis k c s₀ = .ok (r, s') →
    s' = s₀ ∧ denoteOpen (IndCtx.store s₀) r = some (Expr.stripPis k cP)
  | 0, s₀, s', c, cP, r, hok, hd, hrun => by
    simp only [stripPis] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, by simp [denoteOpen, denoteEList, hd, Expr.stripPis]⟩
  | k + 1, s₀, s', c, cP, r, hok, hd, hrun => by
    simp only [stripPis] at hrun
    obtain ⟨t, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨rfl, rfl⟩ := tagOf_dec_ir' hok.wf hd k1
    cases cP
    case forallE dP bP =>
      simp only [exprTag, beq_self_eq_true, ↓reduceIte] at z1
      obtain ⟨o, s2, k2, z2⟩ := AM.bind_ok z1
      obtain ⟨rfl, ty, b, rfl, hty, hb⟩ := viewBind_pi_ir' hd k2
      obtain ⟨o2, s3, k3, z3⟩ := AM.bind_ok z2
      obtain ⟨rfl, ho2⟩ := stripPis_run_ir' k hok hb k3
      simp only [Expr.stripPis]
      cases o2 with
      | none =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok z3
        have : Expr.stripPis k bP = none := (Option.some.inj ho2).symm
        exact ⟨rfl, by simp [denoteOpen, this]⟩
      | some q =>
        obtain ⟨bs, e⟩ := q
        simp only [denoteOpen, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ho2
        obtain ⟨xs, h1, x, h2, hx⟩ := ho2
        obtain ⟨rfl, rfl⟩ := AM.pure_ok z3
        refine ⟨rfl, ?_⟩
        rw [← hx]
        simp [denoteOpen, denoteEList, hty, h1, h2]
    all_goals
      simp only [exprTag] at z1
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
      exact ⟨rfl, rfl⟩

/-- the `some` case of `denoteOpen`, in parts. -/
private theorem denoteOpen_some_ir' {st : Store} {fvs : List Handle} {e : Handle}
    {o : Option (List Expr × Expr)} (h : denoteOpen st (some (fvs, e)) = some o) :
    ∃ xs x, o = some (xs, x) ∧ denoteEList st fvs = some xs ∧ st.decodeE e = some x := by
  simp only [denoteOpen, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨xs, h1, x, h2, rfl⟩ := h
  exact ⟨xs, x, rfl, h1, h2⟩

/-! ### Records, field by field -/

private theorem decCV_parts_ir' {st : Store} {cv : CValH} {v : ConstantVal}
    (h : st.decCV cv = some v) :
    st.decodeN cv.name = some v.name ∧ denoteNList st cv.lps = some v.levelParams ∧
      st.decodeE cv.type = some v.type := by
  unfold Store.decCV Store.decNs at h
  cases hc : st.decodeN cv.name <;> cases hl : cv.lps.mapM st.decodeN <;>
    cases hr : st.decodeE cv.type <;> simp [hc, hl, hr, bind, pure] at h
  subst h
  refine ⟨rfl, ?_, rfl⟩
  rw [denoteNList_eq_mapM]; exact hl

private theorem decRule_parts_ir' {st : Store} {rl : RecRuleH} {R : RecRule}
    (h : st.decRule rl = some R) :
    st.decodeN rl.ctor = some R.ctor ∧ st.decFire rl.fire = some R.fire ∧
      st.decodeE rl.rhs = some R.rhs ∧ rl.nfields = R.nfields := by
  unfold Store.decRule at h
  cases hc : st.decodeN rl.ctor <;> cases hf : st.decFire rl.fire <;>
    cases hr : st.decodeE rl.rhs <;> simp [hc, hf, hr, bind, pure] at h
  subst h
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## `piTele` -/

theorem piTele_eq (x : Expr) : x.piTele =
    if exprTag x = ETag.forallE then ((exprBody x).piTele.1 + 1, (exprBody x).piTele.2)
    else (0, x) := by
  cases x <;> simp [Expr.piTele, exprTag, exprBody]

/-- `piTele`, as a run: it moves nothing, and answers con-leche's count and body. -/
private theorem piTele_run_ir' : ∀ (fuel : Nat) {s s' : σ} {h : Handle} {hP : Expr}
    {r : Nat × Handle}, (IndCtx.store s).WF → (IndCtx.store s).decodeE h = some hP →
    Ind.piTele fuel h s = .ok (r, s') →
    s' = s ∧ r.1 = hP.piTele.1 ∧ (IndCtx.store s).decodeE r.2 = some hP.piTele.2
  | 0, s, s', h, hP, r, _, _, hrun => by
    simp only [Ind.piTele] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | fuel + 1, s, s', h, hP, r, hwf, hd, hrun => by
    simp only [Ind.piTele] at hrun
    obtain ⟨t, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨rfl, rfl⟩ := tagOf_dec_ir' hwf hd k1
    cases hP
    case forallE dP bP =>
      simp only [exprTag, beq_self_eq_true, ↓reduceIte] at z1
      obtain ⟨o, s2, k2, z2⟩ := AM.bind_ok z1
      obtain ⟨rfl, ty, b, rfl, -, hb⟩ := viewBind_pi_ir' hd k2
      obtain ⟨r', s3, k3, z3⟩ := AM.bind_ok z2
      obtain ⟨rfl, h1, h2⟩ := piTele_run_ir' fuel hwf hb k3
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z3
      exact ⟨rfl, by simp [Expr.piTele, h1], by simpa [Expr.piTele] using h2⟩
    all_goals
      simp only [exprTag] at z1
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
      exact ⟨rfl, by simp [Expr.piTele], by simpa [Expr.piTele] using hd⟩

theorem piTele_spec : ∀ (fuel : Nat) (s₀ : σ) (h : Handle),
    StateOK s₀ → (Store.decodeE (IndCtx.store s₀) h).isSome = true →
    ⦃fun s => s = s₀⦄ piTele fuel h
    ⦃fun r s' => s' = s₀ ∧ RelV (fun e => e.piTele.1) (IndCtx.store s₀) h r.1 ∧
        RelE (fun e => e.piTele.2) (IndCtx.store s₀) h (IndCtx.store s₀) r.2; ⊤⦄ := by
  intro fuel s₀ h hok hden
  apply triple_of_run_ir'
  intro s r s' hs hrun
  subst hs
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hden
  obtain ⟨rfl, h1, h2⟩ := piTele_run_ir' fuel hok.wf he hrun
  refine ⟨rfl, fun e' he' => ?_, fun e' he' => ?_⟩
  · rw [he] at he'; cases he'; exact h1
  · rw [he] at he'; cases he'; exact h2

variable {eager : Bool} {env : Env} {fe : EnvV}

/-! ## `lvlEq` -/

@[expose] def LvlEqA (x y : Expr) (r : Bool) : Prop := r = x.lvlEq y

theorem lvlEq_eq (x y : Expr) : x.lvlEq y =
    if x = y then true
    else if exprTag x ≠ exprTag y then false
    else if exprTag x = ETag.sort then Level.isEquiv (exprSort x) (exprSort y)
    else if exprTag x = ETag.const then
      (exprConstName x == exprConstName y &&
        Level.isEquivList (exprConstLevels x) (exprConstLevels y))
    else if exprTag x = ETag.app then
      ((exprFn x).lvlEq (exprFn y) && (exprArg x).lvlEq (exprArg y))
    else if exprTag x = ETag.lam ∨ exprTag x = ETag.forallE then
      ((exprBinderType x).lvlEq (exprBinderType y) && (exprBody x).lvlEq (exprBody y))
    else if exprTag x = ETag.letE then
      ((exprBinderType x).lvlEq (exprBinderType y) &&
        (exprLetVal x).lvlEq (exprLetVal y) && (exprBody x).lvlEq (exprBody y))
    else if exprTag x = ETag.proj then
      (exprProjName x == exprProjName y && exprProjIdx x == exprProjIdx y &&
        (exprProjStruct x).lvlEq (exprProjStruct y))
    else false := by
  by_cases hxy : x = y
  · subst hxy; simp only [↓reduceIte]; rw [Expr.lvlEq.eq_def]; simp
  · rw [ite_eq_right hxy]
    have hb : (x == y) = false := by simpa using hxy
    rw [Expr.lvlEq.eq_def, hb, Bool.false_or]
    cases x <;> cases y <;> simp [exprTag, exprSort, exprConstName, exprConstLevels, exprFn,
      exprArg, exprBinderType, exprBody, exprLetVal, exprProjName, exprProjIdx,
      exprProjStruct] at hxy ⊢

/-- `tagOf` at a decoding handle, in a bind: the decode's tag, the state unchanged. -/
private theorem tagOf_bind_ir' {α : Type} {s : σ} {h : Handle} {e : Expr}
    (hwf : (IndCtx.store s).WF) (hd : (IndCtx.store s).decodeE h = some e) (f : ETag → AM σ α) :
    (tagOf h >>= f) s = f (exprTag e) s := by
  have ht : tagOf h s = .ok (exprTag e, s) := by
    unfold tagOf
    rw [getStore_bind_ir']
    cases hv : (IndCtx.store s).viewE? h with
    | none => rw [Store.decodeE.eq_def, hv] at hd; exact nomatch hd
    | some v =>
      have hn := nodeTag_of_decode_ir' hwf hv hd
      rw [← hn]
      cases v <;> rfl
  rw [AM.bind_apply, ht]; rfl

/-- `lvlEq`, as a run: a pure step (the sort and constant arms call the core's level compare,
`lvlEq?` / `lvlsEq?`, which may grow the store and keep `KOK`), and it answers con-leche's
`Expr.lvlEq`. -/
private theorem lvlEq_run_ir' : ∀ (fuel : Nat) {P env : Env} {V : EnvV} {s s' : σ} {a b : Handle}
    {aP bP : Expr} {r : Bool},
    KOK P env V s → (IndCtx.store s).decodeE a = some aP →
    (IndCtx.store s).decodeE b = some bP →
    lvlEq fuel a b s = .ok (r, s') → GS_ir' s s' ∧ r = aP.lvlEq bP
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, hrun => by
    simp only [lvlEq] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | fuel + 1, P, env, V, s, s', a, b, aP, bP, r, hk, ha, hb, hrun => by
    have hwf := (hI (σ := σ)).wf hk
    have hok : StateOK s := ⟨hwf, (hI (σ := σ)).ctx hk⟩
    rw [lvlEq_eq]
    simp only [lvlEq] at hrun
    have hbe := beq_decodeE hwf ha hb
    by_cases hab : (a == b) = true
    · rw [ite_eq_left hab] at hrun
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
      have e : aP = bP := by rw [hab] at hbe; exact eq_of_beq hbe
      exact ⟨GS_ir'.refl hok, by rw [ite_eq_left e]⟩
    · rw [ite_eq_right hab] at hrun
      have e : aP ≠ bP := by
        intro he; subst he; apply hab; rw [← hbe]; exact beq_self_eq_true _
      rw [ite_eq_right e]
      simp only [tagOf_bind_ir' hwf ha, tagOf_bind_ir' hwf hb, ite_apply_ir'] at hrun
      cases aP <;> cases bP
      case sort.sort u v =>
        simp only [exprTag, beq_self_eq_true, ↓reduceIte, ne_eq, not_true_eq_false,
          exprSort] at hrun ⊢
        obtain ⟨o1, s1, k1, z1⟩ := AM.bind_ok hrun
        obtain ⟨rfl, uh, rfl, hu⟩ := viewSort_dec_ir' ha k1
        obtain ⟨o2, s2, k2, z2⟩ := AM.bind_ok z1
        obtain ⟨rfl, vh, rfl, hv⟩ := viewSort_dec_ir' hb k2
        obtain ⟨o3, s3, k3, z3⟩ := AM.bind_ok z2
        obtain ⟨p3, rfl⟩ := lvlEq?_pstep_nt hk hu hv k3
        obtain ⟨rfl, rfl⟩ := AM.pure_ok z3
        exact ⟨GS_ir'.ofP p3, by simp⟩
      case const.const n us m vs =>
        simp only [exprTag, beq_self_eq_true, ↓reduceIte, ne_eq, not_true_eq_false,
          reduceCtorEq, exprConstName, exprConstLevels] at hrun ⊢
        obtain ⟨o1, s1, k1, z1⟩ := AM.bind_ok hrun
        obtain ⟨rfl, nh, ush, rfl, hn, hus⟩ := viewConst_dec_ir' ha k1
        obtain ⟨o2, s2, k2, z2⟩ := AM.bind_ok z1
        obtain ⟨rfl, mh, vsh, rfl, hm, hvs⟩ := viewConst_dec_ir' hb k2
        have hnm := beq_decodeN hwf hn hm
        simp only at z2
        by_cases hc : (nh == mh) = true
        · rw [ite_eq_left hc] at z2
          obtain ⟨o3, s3, k3, z3⟩ := AM.bind_ok z2
          obtain ⟨p3, -, rfl⟩ := lvlsEq?_pstep_nt hk hus hvs k3
          obtain ⟨rfl, rfl⟩ := AM.pure_ok z3
          rw [hnm, hc, Bool.true_and]
          exact ⟨GS_ir'.ofP p3, by simp⟩
        · rw [ite_eq_right hc] at z2
          obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
          rw [hnm]; simp only [Bool.not_eq_true] at hc; rw [hc, Bool.false_and]
          exact ⟨GS_ir'.refl hok, rfl⟩
      case app.app f x g y =>
        simp only [exprTag, beq_self_eq_true, ↓reduceIte, ne_eq, not_true_eq_false,
          reduceCtorEq, exprFn, exprArg] at hrun ⊢
        obtain ⟨o1, s1, k1, z1⟩ := AM.bind_ok hrun
        obtain ⟨rfl, fh, xh, rfl, hf, hx⟩ := viewApp_dec_ir' ha k1
        obtain ⟨o2, s2, k2, z2⟩ := AM.bind_ok z1
        obtain ⟨rfl, gh, yh, rfl, hg, hy⟩ := viewApp_dec_ir' hb k2
        obtain ⟨c1, s3, k3, z3⟩ := AM.bind_ok z2
        obtain ⟨g3, rfl⟩ := lvlEq_run_ir' fuel hk hf hg k3
        cases hc : f.lvlEq g
        · rw [hc] at z3
          obtain ⟨rfl, rfl⟩ := AM.pure_ok z3
          exact ⟨g3, rfl⟩
        · rw [hc] at z3
          obtain ⟨g4, rfl⟩ := lvlEq_run_ir' fuel (g3.kok _ _ _ hk) (decodeE_ext g3.ext hx)
            (decodeE_ext g3.ext hy) z3
          exact ⟨g3.trans g4, by simp⟩
      case lam.lam t x t' y =>
        simp only [exprTag, beq_self_eq_true, ↓reduceIte, ne_eq, not_true_eq_false,
          reduceCtorEq, Bool.true_or, exprBinderType, exprBody] at hrun ⊢
        obtain ⟨o1, s1, k1, z1⟩ := AM.bind_ok hrun
        obtain ⟨rfl, th, xh, rfl, ht, hx⟩ := viewBind_lam_ir' ha k1
        obtain ⟨o2, s2, k2, z2⟩ := AM.bind_ok z1
        obtain ⟨rfl, th', yh, rfl, ht', hy⟩ := viewBind_lam_ir' hb k2
        obtain ⟨c1, s3, k3, z3⟩ := AM.bind_ok z2
        obtain ⟨g3, rfl⟩ := lvlEq_run_ir' fuel hk ht ht' k3
        cases hc : t.lvlEq t'
        · rw [hc] at z3
          obtain ⟨rfl, rfl⟩ := AM.pure_ok z3
          exact ⟨g3, rfl⟩
        · rw [hc] at z3
          obtain ⟨g4, rfl⟩ := lvlEq_run_ir' fuel (g3.kok _ _ _ hk) (decodeE_ext g3.ext hx)
            (decodeE_ext g3.ext hy) z3
          exact ⟨g3.trans g4, by simp⟩
      case forallE.forallE t x t' y =>
        simp only [exprTag, beq_self_eq_true, ↓reduceIte, ne_eq, not_true_eq_false,
          reduceCtorEq, Bool.or_true, exprBinderType, exprBody] at hrun ⊢
        obtain ⟨o1, s1, k1, z1⟩ := AM.bind_ok hrun
        obtain ⟨rfl, th, xh, rfl, ht, hx⟩ := viewBind_pi_ir' ha k1
        obtain ⟨o2, s2, k2, z2⟩ := AM.bind_ok z1
        obtain ⟨rfl, th', yh, rfl, ht', hy⟩ := viewBind_pi_ir' hb k2
        obtain ⟨c1, s3, k3, z3⟩ := AM.bind_ok z2
        obtain ⟨g3, rfl⟩ := lvlEq_run_ir' fuel hk ht ht' k3
        cases hc : t.lvlEq t'
        · rw [hc] at z3
          obtain ⟨rfl, rfl⟩ := AM.pure_ok z3
          exact ⟨g3, rfl⟩
        · rw [hc] at z3
          obtain ⟨g4, rfl⟩ := lvlEq_run_ir' fuel (g3.kok _ _ _ hk) (decodeE_ext g3.ext hx)
            (decodeE_ext g3.ext hy) z3
          exact ⟨g3.trans g4, by simp⟩
      case letE.letE t v x t' v' y =>
        simp only [exprTag, beq_self_eq_true, ↓reduceIte, ne_eq, not_true_eq_false,
          reduceCtorEq, exprBinderType, exprBody, exprLetVal] at hrun ⊢
        obtain ⟨o1, s1, k1, z1⟩ := AM.bind_ok hrun
        obtain ⟨rfl, th, vh, xh, rfl, ht, hv, hx⟩ := viewLet_dec_ir' ha k1
        obtain ⟨o2, s2, k2, z2⟩ := AM.bind_ok z1
        obtain ⟨rfl, th', vh', yh, rfl, ht', hv', hy⟩ := viewLet_dec_ir' hb k2
        obtain ⟨c1, s3, k3, z3⟩ := AM.bind_ok z2
        obtain ⟨g3, rfl⟩ := lvlEq_run_ir' fuel hk ht ht' k3
        cases hc : t.lvlEq t'
        · rw [hc] at z3
          obtain ⟨rfl, rfl⟩ := AM.pure_ok z3
          exact ⟨g3, rfl⟩
        · rw [hc] at z3
          simp only [↓reduceIte] at z3
          obtain ⟨c2, s4, k4, z4⟩ := AM.bind_ok z3
          obtain ⟨g4, rfl⟩ := lvlEq_run_ir' fuel (g3.kok _ _ _ hk) (decodeE_ext g3.ext hv)
            (decodeE_ext g3.ext hv') k4
          have g34 := g3.trans g4
          cases hc2 : v.lvlEq v'
          · rw [hc2] at z4
            obtain ⟨rfl, rfl⟩ := AM.pure_ok z4
            exact ⟨g34, rfl⟩
          · rw [hc2] at z4
            obtain ⟨g5, rfl⟩ := lvlEq_run_ir' fuel (g34.kok _ _ _ hk) (decodeE_ext g34.ext hx)
              (decodeE_ext g34.ext hy) z4
            exact ⟨g34.trans g5, by simp⟩
      case proj.proj n i x n' i' y =>
        simp only [exprTag, beq_self_eq_true, ↓reduceIte, ne_eq, not_true_eq_false,
          reduceCtorEq, exprProjName, exprProjIdx, exprProjStruct] at hrun ⊢
        obtain ⟨o1, s1, k1, z1⟩ := AM.bind_ok hrun
        obtain ⟨rfl, nh, xh, rfl, hn, hx⟩ := viewProj_dec_ir' ha k1
        obtain ⟨o2, s2, k2, z2⟩ := AM.bind_ok z1
        obtain ⟨rfl, nh', yh, rfl, hn', hy⟩ := viewProj_dec_ir' hb k2
        have hnm := beq_decodeN hwf hn hn'
        simp only at z2
        by_cases hc : (nh == nh') = true
        · rw [ite_eq_left hc] at z2
          rw [hnm, hc, Bool.true_and]
          by_cases hi : (i == i') = true
          · rw [ite_eq_left hi] at z2
            obtain ⟨g3, rfl⟩ := lvlEq_run_ir' fuel hk hx hy z2
            rw [hi, Bool.true_and]
            exact ⟨g3, rfl⟩
          · rw [ite_eq_right hi] at z2
            obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
            simp only [Bool.not_eq_true] at hi; rw [hi, Bool.false_and]
            exact ⟨GS_ir'.refl hok, rfl⟩
        · rw [ite_eq_right hc] at z2
          obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
          rw [hnm]; simp only [Bool.not_eq_true] at hc; rw [hc, Bool.false_and, Bool.false_and]
          exact ⟨GS_ir'.refl hok, rfl⟩
      all_goals
        simp only [exprTag, beq_self_eq_true, ↓reduceIte, ne_eq, not_true_eq_false,
          reduceCtorEq, not_false_eq_true, beq_iff_eq] at hrun ⊢
        obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
        exact ⟨GS_ir'.refl hok, rfl⟩

theorem lvlEq_spec : ∀ (fuel : Nat) (s₀ : σ) (a b : Handle),
    CheckOK Pf env fe s₀ → (Store.decodeE (IndCtx.store s₀) a).isSome = true →
    (Store.decodeE (IndCtx.store s₀) b).isSome = true →
    ⦃fun s => s = s₀⦄ lvlEq fuel a b
    ⦃fun r s' => CheckOK Pf env fe s' ∧ Store.Ext (IndCtx.store s₀) (IndCtx.store s') ∧
        PairAns LvlEqA (Store.decodeE (IndCtx.store s₀) a) (Store.decodeE (IndCtx.store s₀) b) r; ⊤⦄ := by
  intro fuel s₀ a b hok ha hb
  apply triple_of_run_ir'
  intro s r s' hs hrun
  subst hs
  obtain ⟨aP, haP⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨bP, hbP⟩ := Option.isSome_iff_exists.mp hb
  obtain ⟨g, rfl⟩ := lvlEq_run_ir' fuel hok.kok haP hbP hrun
  refine ⟨g.check hok, g.ext, ?_⟩
  rw [haP, hbP]
  exact rfl

@[expose] def minorP (pre : List Expr) (mot q : Nat) : Bool :=
  match ((pre.getD q default).piTele.2).getAppFn with
  | .bvar m => decide (mot < q) && m == (pre.getD q default).piTele.1 + (q - 1 - mot)
  | _ => false

theorem minorsOf_eq (pre : List Expr) (mot : Nat) :
    ConLeche.minorsOf pre mot = (List.range pre.length).filter (minorP pre mot) := by
  unfold ConLeche.minorsOf minorP; rfl

structure IotaRecP where
  pre : List Expr
  minors : List Nat
  us : List Level
  params : List Expr

@[expose] def iotaRecMajorP (pre doms : List Expr) (nIdx rP k : Nat) : Option IotaRecP :=
  match (doms.getD nIdx default).getAppFn with
  | .const _ us =>
    some ⟨pre, ConLeche.minorsOf pre (rP + nIdx - k), us,
      ((doms.getD nIdx default).getAppArgs.take
        ((doms.getD nIdx default).getAppArgs.length - nIdx)).map (ConLeche.Expr.dropVars nIdx)⟩
  | _ => none

@[expose] def iotaRecP (cv : ConstantVal) (mI rP : Nat) : Option IotaRecP :=
  match ConLeche.iotaFrame cv mI rP with
  | some (pre, doms, body) =>
    match body.getAppFn with
    | .bvar k => iotaRecMajorP pre doms (mI - rP) rP k
    | _ => none
  | none => none

@[expose] def iotaPartsOfAtP (r : IotaRecP) (rP nIdx i nF : Nat) : Option IotaParts :=
  match r.minors[i]? with
  | none => none
  | some q =>
    match (r.pre.getD q default).stripPis nF with
    | none => none
    | some (fd, inner) => some ⟨fd.mapIdx (fun j d => d.liftLooseBVars (rP - q) j),
        (inner.piTele.2.getAppArgs.take nIdx).map
          (fun a => (a.dropVars inner.piTele.1).liftLooseBVars (rP - q) nF),
        r.us, r.params⟩

theorem iotaPartsOf_eq (cv : ConstantVal) (mI rP i : Nat) (rl : RecRule) :
    ConLeche.iotaPartsOf cv mI rP i rl =
      (iotaRecP cv mI rP).bind (fun r => iotaPartsOfAtP r rP (mI - rP) i rl.nfields) := by
  unfold ConLeche.iotaPartsOf iotaRecP
  cases ConLeche.iotaFrame cv mI rP with
  | none => rfl
  | some f =>
    obtain ⟨pre, doms, body⟩ := f
    simp only [Option.bind_eq_bind, Option.bind_some, iotaRecMajorP, iotaPartsOfAtP,
      List.getD_eq_getElem?_getD]
    cases hb : body.getAppFn with
    | bvar k =>
      simp only
      cases hq : (ConLeche.minorsOf pre (rP + (mI - rP) - k))[i]? with
      | none =>
        cases hd : (doms[mI - rP]?.getD default).getAppFn <;> simp [hq]
      | some q =>
        cases hs : Expr.stripPis rl.nfields (pre[q]?.getD default) with
        | none => cases hd : (doms[mI - rP]?.getD default).getAppFn <;> simp [hq, hs]
        | some p =>
          obtain ⟨fd, inner⟩ := p
          cases hd : (doms[mI - rP]?.getD default).getAppFn <;> simp [hq, hs]
    | _ => rfl

@[expose] def RecRel (st : Store) (r : IotaRec) (x : IotaRecP) : Prop :=
  denoteEList st r.pre = some x.pre ∧ r.minors = x.minors ∧
    Store.decodeLs st r.us = some x.us ∧ denoteEList st r.params = some x.params

theorem RecRel.mono {st st' : Store} (hx : Store.Ext st st') {r : IotaRec} {x : IotaRecP}
    (h : RecRel st r x) : RecRel st' r x :=
  ⟨denoteEList_ext_ir' hx h.1, h.2.1, decodeLs_ext hx h.2.2.1, denoteEList_ext_ir' hx h.2.2.2⟩

@[expose] def PartsRel (st : Store) (p : IIotaParts) (x : IotaParts) : Prop :=
  denoteEList st p.fieldDoms = some x.fieldDoms ∧
    denoteEList st p.idx = some x.idx ∧
    Store.decodeLs st p.us = some x.us ∧ denoteEList st p.params = some x.params

theorem PartsRel.mono {st st' : Store} (hx : Store.Ext st st') {p : IIotaParts} {x : IotaParts}
    (h : PartsRel st p x) : PartsRel st' p x :=
  ⟨denoteEList_ext_ir' hx h.1, denoteEList_ext_ir' hx h.2.1, decodeLs_ext hx h.2.2.1,
    denoteEList_ext_ir' hx h.2.2.2⟩

/-! ## The primitives, in run form at the core frame -/

private theorem default_expr_ir' : (default : Expr) = .bvar 0 := rfl

/-- `exprGetD`, as a run: the element, or a fresh `.bvar 0` past the end (con-leche's `default`). -/
private theorem exprGetD_run_ir' {s s' : σ} {xs : List Handle} {xsP : List Expr} {i : Nat}
    {r : Handle} (hok : StateOK s) (hxs : denoteEList (IndCtx.store s) xs = some xsP)
    (hrun : Ind.exprGetD xs i s = .ok (r, s')) :
    GS_ir' s s' ∧ Store.decodeE (IndCtx.store s') r = some (xsP.getD i default) := by
  unfold Ind.exprGetD at hrun
  have hl := denoteEList_length_ir' hxs
  cases hx : xs[i]? with
  | some x =>
    rw [hx] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    obtain ⟨hlt, hxi⟩ := List.getElem?_eq_some_iff.mp hx
    refine ⟨GS_ir'.refl hok, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hl ▸ hlt), Option.getD_some, ← hxi]
    exact denoteEList_getElem_ir' hxs i hlt (hl ▸ hlt)
  | none =>
    rw [hx] at hrun
    obtain ⟨g, hd⟩ := internBVarE_run_ir' hok hrun
    refine ⟨g, ?_⟩
    have hge : xsP.length ≤ i := by
      have := List.getElem?_eq_none_iff.mp hx; rw [← hl]; exact this
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr hge, Option.getD_none,
      default_expr_ir']; exact hd

/-- `exprDropVars`, as a run: con-leche's `dropVars`. -/
private theorem exprDropVars_run_ir' : ∀ (n : Nat) {s s' : σ} {e r : Handle} {eP : Expr},
    StateOK s → (IndCtx.store s).decodeE e = some eP → Ind.exprDropVars n e s = .ok (r, s') →
    GS_ir' s s' ∧ (IndCtx.store s').decodeE r = some (eP.dropVars n)
  | 0, s, s', e, r, eP, hok, he, hrun => by
    simp only [Ind.exprDropVars] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨GS_ir'.refl hok, by simpa [Expr.dropVars] using he⟩
  | n + 1, s, s', e, r, eP, hok, he, hrun => by
    simp only [Ind.exprDropVars] at hrun
    obtain ⟨z, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨g1, hz⟩ := zeroLevel_run_ir' hok k1
    obtain ⟨s0, s2, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨g2, hs0⟩ := internSortE_run_ir' g1.ok hz k2
    obtain ⟨e', s3, k3, z3⟩ := AM.bind_ok z2
    obtain ⟨g3, he'⟩ := instantiate1Fast_run_ir' g2.ok (decodeE_ext (g1.ext.trans g2.ext) he) hs0 k3
    obtain ⟨g4, hr⟩ := exprDropVars_run_ir' n g3.ok he' z3
    exact ⟨((g1.trans g2).trans g3).trans g4, by simpa [Expr.dropVars] using hr⟩

theorem getD_runC {s s' : σ} {xs : List Handle} {xsP : List Expr} {i : Nat} {r : Handle}
    (hok : CheckOK Pf env fe s) (hxs : denoteEList (IndCtx.store s) xs = some xsP)
    (hrun : Ind.exprGetD xs i s = .ok (r, s')) :
    CoreStep Pf env fe s s' ∧ Store.decodeE (IndCtx.store s') r = some (xsP.getD i default) := by
  obtain ⟨g, hr⟩ := exprGetD_run_ir' hok.state hxs hrun
  exact ⟨g.toCore hok, hr⟩

theorem piTele_run {s s' : σ} {h : Handle} {hP : Expr} {r : Nat × Handle}
    (hok : CheckOK Pf env fe s) (hd : Store.decodeE (IndCtx.store s) h = some hP)
    (hrun : Ind.piTele coreWalkFuel h s = .ok (r, s')) :
    s' = s ∧ r.1 = hP.piTele.1 ∧ Store.decodeE (IndCtx.store s) r.2 = some hP.piTele.2 :=
  piTele_run_ir' coreWalkFuel hok.state.wf hd hrun

theorem liftFast_run {s s' : σ} {amt c : Nat} {e r : Handle} {eP : Expr}
    (hok : CheckOK Pf env fe s) (he : Store.decodeE (IndCtx.store s) e = some eP)
    (hrun : liftLooseBVarsFast coreWalkFuel amt c e s = .ok (r, s')) :
    CoreStep Pf env fe s s' ∧ Store.decodeE (IndCtx.store s') r = some (eP.liftLooseBVars amt c) := by
  obtain ⟨g, hr⟩ := liftFast_run_ir' hok.state he hrun
  exact ⟨g.toCore hok, hr⟩

theorem dropVars_runC {n : Nat} {s s' : σ} {e r : Handle} {eP : Expr}
    (hok : CheckOK Pf env fe s) (he : Store.decodeE (IndCtx.store s) e = some eP)
    (hrun : Ind.exprDropVars n e s = .ok (r, s')) :
    CoreStep Pf env fe s s' ∧ Store.decodeE (IndCtx.store s') r = some (eP.dropVars n) := by
  obtain ⟨g, hr⟩ := exprDropVars_run_ir' n hok.state he hrun
  exact ⟨g.toCore hok, hr⟩

theorem viewBVar_run {s s' : σ} {h : Handle} {r : Option Nat}
    (hrun : viewBVar h s = .ok (r, s')) :
    s' = s ∧ r = (match (IndCtx.store s).viewE? h with | some (.bvar i) => some i | _ => none) := by
  unfold viewBVar at hrun
  rw [getStore_bind_ir'] at hrun
  revert hrun
  cases (IndCtx.store s).viewE? h with
  | none => intro hrun; obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun; exact ⟨rfl, rfl⟩
  | some v => cases v <;> (intro hrun; obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun; exact ⟨rfl, rfl⟩)

theorem viewSort_run {s s' : σ} {h : Handle} {r : Option Handle}
    (hrun : viewSort h s = .ok (r, s')) :
    s' = s ∧ r = (match (IndCtx.store s).viewE? h with | some (.sort u) => some u | _ => none) := by
  unfold viewSort at hrun
  rw [getStore_bind_ir'] at hrun
  revert hrun
  cases (IndCtx.store s).viewE? h with
  | none => intro hrun; obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun; exact ⟨rfl, rfl⟩
  | some v => cases v <;> (intro hrun; obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun; exact ⟨rfl, rfl⟩)

theorem exprTag_ne {s s' : σ} (hwf : Store.WF (IndCtx.store s)) {h : Handle} {e : Expr}
    {t t' : ETag} (hd : Store.decodeE (IndCtx.store s) h = some e) (hr : tagOf h s = .ok (t', s'))
    (htg : ¬ (t' == t) = true) : exprTag e ≠ t := by
  obtain ⟨-, rfl⟩ := tagOf_dec_ir' hwf hd hr
  intro hc; apply htg; rw [hc]; exact beq_self_eq_true _

/-! ## The recursor's frame (`iotaRecOf`) -/

private theorem addWord_run_ir' {a b n : Nat} {s s' : σ}
    (hrun : (Ind.addWord a b : AM σ Nat) s = .ok (n, s')) : n = a + b ∧ s' = s := by
  unfold Ind.addWord at hrun
  split at hrun
  · exact absurd hrun (fun hc => AM.fail_ok hc)
  · obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun; exact ⟨rfl, rfl⟩

/-- `iotaFrame`, as a run: it moves nothing; an accepting reading is con-leche's. -/
private theorem iotaFrame_run_ir' {s s' : σ} {cv : CValH} {cvP : ConstantVal} {mI rP : Nat}
    {r : Option (List Handle × List Handle × Handle)} (hok : StateOK s)
    (hcv : Store.decCV (IndCtx.store s) cv = some cvP)
    (hrun : Ind.iotaFrame cv mI rP s = .ok (r, s')) :
    s' = s ∧ ∀ pre doms body, r = some (pre, doms, body) →
      ∃ preP domsP bodyP, ConLeche.iotaFrame cvP mI rP = some (preP, domsP, bodyP) ∧
        denoteEList (IndCtx.store s) pre = some preP ∧
        denoteEList (IndCtx.store s) doms = some domsP ∧
        Store.decodeE (IndCtx.store s) body = some bodyP := by
  simp only [Ind.iotaFrame] at hrun
  obtain ⟨o1, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hb1⟩ := stripPis_run_ir' rP hok (decCV_parts_ir' hcv).2.2 h1
  cases o1 with
  | none =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
    exact ⟨rfl, by simp⟩
  | some q1 =>
  obtain ⟨pre, rest⟩ := q1
  obtain ⟨preP, restP, hx, hpre, hrest⟩ := denoteOpen_some_ir' hb1
  dsimp only at h2
  obtain ⟨n1, s₁', hn1, h2b⟩ := AM.bind_ok h2
  obtain ⟨rfl, rfl⟩ := addWord_run_ir' hn1
  obtain ⟨o2, s₂, h3, h4⟩ := AM.bind_ok h2b
  obtain ⟨rfl, hb2⟩ := stripPis_run_ir' _ hok hrest h3
  cases o2 with
  | none =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    exact ⟨rfl, by simp⟩
  | some q2 =>
  obtain ⟨doms, body⟩ := q2
  obtain ⟨domsP, bodyP, hy, hdoms, hbody⟩ := denoteOpen_some_ir' hb2
  dsimp only at h4
  obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
  refine ⟨rfl, ?_⟩
  intro pre' doms' body' he
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  refine ⟨preP, domsP, bodyP, ?_, hpre, hdoms, hbody⟩
  simp [ConLeche.iotaFrame, hx, hy]

theorem iotaFrame_run {s s' : σ} {cv : CValH} {cvP : ConstantVal} {mI rP : Nat}
    {r : Option (List Handle × List Handle × Handle)} (hok : CheckOK Pf env fe s)
    (hcv : Store.decCV (IndCtx.store s) cv = some cvP)
    (hrun : Ind.iotaFrame cv mI rP s = .ok (r, s')) :
    CoreStep Pf env fe s s' ∧ ∀ pre doms body, r = some (pre, doms, body) →
      ∃ preP domsP bodyP, ConLeche.iotaFrame cvP mI rP = some (preP, domsP, bodyP) ∧
        denoteEList (IndCtx.store s') pre = some preP ∧
        denoteEList (IndCtx.store s') doms = some domsP ∧ Store.decodeE (IndCtx.store s') body = some bodyP := by
  obtain ⟨rfl, h⟩ := iotaFrame_run_ir' hok.state hcv hrun
  exact ⟨CoreStep.refl hok, h⟩

private theorem isMinorAt_run_ir' {s s' : σ} {pre : List Handle} {preP : List Expr} {mot q : Nat}
    {r : Bool} (hok : StateOK s) (hpre : denoteEList (IndCtx.store s) pre = some preP)
    (hrun : Ind.isMinorAt pre mot q s = .ok (r, s')) :
    GS_ir' s s' ∧ r = minorP preP mot q := by
  simp only [Ind.isMinorAt] at hrun
  obtain ⟨d, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨g1, hd⟩ := exprGetD_run_ir' hok hpre h1
  obtain ⟨t, s₂, h3, h4⟩ := AM.bind_ok h2
  obtain ⟨rfl, ht1, ht2⟩ := piTele_run_ir' coreWalkFuel g1.ok.wf hd h3
  obtain ⟨hh, s₃, h5, h6⟩ := AM.bind_ok h4
  obtain ⟨rfl, hhd⟩ := getAppFn_run_ir' coreWalkFuel g1.ok ht2 h5
  obtain ⟨tg, s₄, h7, h8⟩ := AM.bind_ok h6
  obtain ⟨rfl, rfl⟩ := tagOf_dec_ir' g1.ok.wf hhd h7
  unfold minorP
  generalize ((preP.getD q default).piTele.2).getAppFn = X at hhd h8 ⊢
  cases X
  case bvar m =>
    simp only [exprTag, beq_self_eq_true, ↓reduceIte] at h8
    obtain ⟨o, s₅, h9, h10⟩ := AM.bind_ok h8
    obtain ⟨rfl, rfl⟩ := viewBVar_dec_ir' hhd h9
    simp only at h10
    by_cases hq : mot < q
    · rw [ite_eq_left hq] at h10
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h10
      exact ⟨g1, by simp [hq, ht1]⟩
    · rw [ite_eq_right hq] at h10
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h10
      exact ⟨g1, by simp [hq]⟩
  all_goals
    simp only [exprTag] at h8
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h8
    exact ⟨g1, rfl⟩

theorem isMinorAt_run {s s' : σ} {pre : List Handle} {preP : List Expr} {mot q : Nat}
    {r : Bool} (hok : CheckOK Pf env fe s)
    (hpre : denoteEList (IndCtx.store s) pre = some preP)
    (hrun : Ind.isMinorAt pre mot q s = .ok (r, s')) :
    CoreStep Pf env fe s s' ∧ r = minorP preP mot q := by
  obtain ⟨g, h⟩ := isMinorAt_run_ir' hok.state hpre hrun
  exact ⟨g.toCore hok, h⟩

private theorem minorsFrom_run_ir' (pre : List Handle) (preP : List Expr) (mot : Nat) :
    ∀ (n q : Nat), pre.length - q = n → ∀ {s s' : σ} {r : List Nat},
      StateOK s → denoteEList (IndCtx.store s) pre = some preP →
      Ind.minorsFrom pre mot q s = .ok (r, s') →
      GS_ir' s s' ∧ r = (List.range' q (pre.length - q)).filter (minorP preP mot) := by
  intro n
  induction n with
  | zero =>
    intro q hn s s' r hok hpre hrun
    rw [Ind.minorsFrom] at hrun
    have hq : ¬ q < pre.length := by omega
    rw [ite_eq_right hq] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨GS_ir'.refl hok, by rw [hn]; rfl⟩
  | succ n ih =>
    intro q hn s s' r hok hpre hrun
    rw [Ind.minorsFrom] at hrun
    have hq : q < pre.length := by omega
    rw [ite_eq_left hq] at hrun
    obtain ⟨b, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨g1, hb⟩ := isMinorAt_run_ir' hok hpre h1
    obtain ⟨rest, s₂, h3, h4⟩ := AM.bind_ok h2
    obtain ⟨g2, hrest⟩ := ih (q + 1) (by omega) g1.ok (denoteEList_ext_ir' g1.ext hpre) h3
    have e1 : pre.length - (q + 1) = n := by omega
    rw [e1] at hrest
    rw [hn, List.range'_succ, List.filter_cons, ← hb]
    cases b
    · obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
      exact ⟨g1.trans g2, by simp [hrest]⟩
    · obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
      exact ⟨g1.trans g2, by simp [hrest]⟩

theorem minorsFrom_run (pre : List Handle) (preP : List Expr) (mot : Nat) :
    ∀ (n q : Nat), pre.length - q = n → ∀ {s s' : σ} {r : List Nat},
      CheckOK Pf env fe s → denoteEList (IndCtx.store s) pre = some preP →
      Ind.minorsFrom pre mot q s = .ok (r, s') →
      CoreStep Pf env fe s s' ∧ r = (List.range' q (pre.length - q)).filter (minorP preP mot) := by
  intro n q hn s s' r hok hpre hrun
  obtain ⟨g, h⟩ := minorsFrom_run_ir' pre preP mot n q hn hok.state hpre hrun
  exact ⟨g.toCore hok, h⟩

private theorem dropVarsList_run_ir' (n : Nat) : ∀ (as : List Handle) {asP : List Expr} {s s' : σ}
    {r : List Handle}, StateOK s → denoteEList (IndCtx.store s) as = some asP →
    (as.mapM (Ind.exprDropVars n) : AM σ (List Handle)) s = .ok (r, s') →
    GS_ir' s s' ∧ denoteEList (IndCtx.store s') r = some (asP.map (Expr.dropVars n))
  | [], asP, s, s', r, hok, has, hrun => by
    simp only [List.mapM_nil] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    simp only [denoteEList, Option.some.injEq] at has
    subst has
    exact ⟨GS_ir'.refl hok, rfl⟩
  | a :: as, asP, s, s', r, hok, has, hrun => by
    obtain ⟨x, xs, rfl, hx, hxs⟩ := denoteEList_inv_ir' has
    simp only [List.mapM_cons] at hrun
    obtain ⟨b, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨g1, hb⟩ := exprDropVars_run_ir' n hok hx h1
    obtain ⟨bs, s₂, h3, h4⟩ := AM.bind_ok h2
    obtain ⟨g2, hbs⟩ := dropVarsList_run_ir' n as g1.ok (denoteEList_ext_ir' g1.ext hxs) h3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    exact ⟨g1.trans g2, by simp only [List.map_cons]; exact denoteEList_cons_ir' (decodeE_ext g2.ext hb) hbs⟩

private theorem iotaRecMajor_run_ir' {s s' : σ} {pre doms : List Handle} {preP domsP : List Expr}
    {nIdx rP k : Nat} {r : Option IotaRec} (hok : StateOK s)
    (hpre : denoteEList (IndCtx.store s) pre = some preP)
    (hdoms : denoteEList (IndCtx.store s) doms = some domsP)
    (hrun : Ind.iotaRecMajor pre doms nIdx rP k s = .ok (r, s')) :
    GS_ir' s s' ∧ ∀ rr, r = some rr →
      ∃ x, iotaRecMajorP preP domsP nIdx rP k = some x ∧ RecRel (IndCtx.store s') rr x := by
  simp only [Ind.iotaRecMajor] at hrun
  obtain ⟨minors, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨g1, hmin⟩ := minorsFrom_run_ir' pre preP (rP + nIdx - k) _ 0 rfl hok hpre h1
  obtain ⟨dom, s₂, h3, h4⟩ := AM.bind_ok h2
  obtain ⟨g2, hdom⟩ := exprGetD_run_ir' g1.ok (denoteEList_ext_ir' g1.ext hdoms) h3
  obtain ⟨dh, s₃, h5, h6⟩ := AM.bind_ok h4
  obtain ⟨rfl, hdh⟩ := getAppFn_run_ir' coreWalkFuel g2.ok hdom h5
  obtain ⟨tg, s₄, h7, h8⟩ := AM.bind_ok h6
  obtain ⟨rfl, rfl⟩ := tagOf_dec_ir' g2.ok.wf hdh h7
  have hl : pre.length = preP.length := denoteEList_length_ir' hpre
  unfold iotaRecMajorP
  generalize hX : (domsP.getD nIdx default).getAppFn = X at hdh h8 ⊢
  cases X
  case const cn cus =>
    simp only [exprTag, beq_self_eq_true, ↓reduceIte] at h8
    obtain ⟨o, s₅, h9, h10⟩ := AM.bind_ok h8
    obtain ⟨rfl, nh, us, rfl, -, hus⟩ := viewConst_dec_ir' hdh h9
    dsimp only at h10
    obtain ⟨args, s₆, h11, h12⟩ := AM.bind_ok h10
    obtain ⟨rfl, hargs⟩ := getAppArgs_run_ir' coreWalkFuel g2.ok hdom h11
    obtain ⟨ps, s₇, h13, h14⟩ := AM.bind_ok h12
    have hlen := denoteEList_length_ir' hargs
    obtain ⟨g3, hps⟩ := dropVarsList_run_ir' nIdx _ g2.ok (denoteEList_take_ir' _ hargs) h13
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h14
    refine ⟨(g1.trans g2).trans g3, fun rr hrr => ?_⟩
    cases hrr
    refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
    · exact denoteEList_ext_ir' ((g1.trans g2).trans g3).ext hpre
    · simp only [hmin, minorsOf_eq, List.range_eq_range', Nat.sub_zero, hl]
    · exact decodeLs_ext g3.ext hus
    · simpa only [hlen] using hps
  all_goals
    simp only [exprTag] at h8
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h8
    exact ⟨g1.trans g2, fun rr hrr => nomatch hrr⟩

theorem iotaRecMajor_run {s s' : σ} {pre doms : List Handle} {preP domsP : List Expr}
    {nIdx rP k : Nat} {r : Option IotaRec} (hok : CheckOK Pf env fe s)
    (hpre : denoteEList (IndCtx.store s) pre = some preP)
    (hdoms : denoteEList (IndCtx.store s) doms = some domsP)
    (hrun : Ind.iotaRecMajor pre doms nIdx rP k s = .ok (r, s')) :
    CoreStep Pf env fe s s' ∧ ∀ rr, r = some rr →
      ∃ x, iotaRecMajorP preP domsP nIdx rP k = some x ∧ RecRel (IndCtx.store s') rr x := by
  obtain ⟨g, h⟩ := iotaRecMajor_run_ir' hok.state hpre hdoms hrun
  exact ⟨g.toCore hok, h⟩

private theorem iotaRecOf_run_ir' {s s' : σ} {cv : CValH} {cvP : ConstantVal} {mI rP : Nat}
    {r : Option IotaRec} (hok : StateOK s)
    (hcv : Store.decCV (IndCtx.store s) cv = some cvP)
    (hrun : Ind.iotaRecOf cv mI rP s = .ok (r, s')) :
    GS_ir' s s' ∧ ∀ rr, r = some rr →
      ∃ x, iotaRecP cvP mI rP = some x ∧ RecRel (IndCtx.store s') rr x := by
  simp only [Ind.iotaRecOf] at hrun
  obtain ⟨o, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hfr⟩ := iotaFrame_run_ir' hok hcv h1
  unfold iotaRecP
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
    exact ⟨GS_ir'.refl hok, fun rr hrr => nomatch hrr⟩
  | some q =>
  obtain ⟨pre, doms, body⟩ := q
  obtain ⟨preP, domsP, bodyP, hfP, hpre, hdoms, hbody⟩ := hfr pre doms body rfl
  rw [hfP]
  dsimp only at h2 ⊢
  obtain ⟨hd, s₂, h3, h4⟩ := AM.bind_ok h2
  obtain ⟨rfl, hhd⟩ := getAppFn_run_ir' coreWalkFuel hok hbody h3
  obtain ⟨tg, s₃, h5, h6⟩ := AM.bind_ok h4
  obtain ⟨rfl, rfl⟩ := tagOf_dec_ir' hok.wf hhd h5
  generalize bodyP.getAppFn = X at hhd h6 ⊢
  cases X
  case bvar k =>
    simp only [exprTag, beq_self_eq_true, ↓reduceIte] at h6
    obtain ⟨o2, s₄, h7, h8⟩ := AM.bind_ok h6
    obtain ⟨rfl, rfl⟩ := viewBVar_dec_ir' hhd h7
    exact iotaRecMajor_run_ir' hok hpre hdoms h8
  all_goals
    simp only [exprTag] at h6
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h6
    exact ⟨GS_ir'.refl hok, fun rr hrr => nomatch hrr⟩

theorem iotaRecOf_run {s s' : σ} {cv : CValH} {cvP : ConstantVal} {mI rP : Nat}
    {r : Option IotaRec} (hok : CheckOK Pf env fe s)
    (hcv : Store.decCV (IndCtx.store s) cv = some cvP)
    (hrun : Ind.iotaRecOf cv mI rP s = .ok (r, s')) :
    CoreStep Pf env fe s s' ∧ ∀ rr, r = some rr →
      ∃ x, iotaRecP cvP mI rP = some x ∧ RecRel (IndCtx.store s') rr x := by
  obtain ⟨g, h⟩ := iotaRecOf_run_ir' hok.state hcv hrun
  exact ⟨g.toCore hok, h⟩

/-! ## A rule's parts off the recursor's type (`iotaPartsOfAt`) -/

private theorem mapIdx_shift_ir' (F : Nat → Expr → Expr) (j : Nat) (x : Expr) (xs : List Expr) :
    (x :: xs).mapIdx (fun k d => F (j + k) d) = F j x :: xs.mapIdx (fun k d => F (j + 1 + k) d) := by
  rw [List.mapIdx_cons]
  simp only [Nat.add_zero]
  congr 1
  congr 1
  funext i d
  exact congrArg (fun n => F n d) (by omega)

private theorem liftFieldDoms_run_ir' (amt : Nat) : ∀ (ds : List Handle) (dsP : List Expr) (j : Nat)
    {s s' : σ} {r : List Handle},
    StateOK s → denoteEList (IndCtx.store s) ds = some dsP →
    Ind.liftFieldDoms amt ds j s = .ok (r, s') →
    GS_ir' s s' ∧
      denoteEList (IndCtx.store s') r = some (dsP.mapIdx (fun k d => d.liftLooseBVars amt (j + k)))
  | [], dsP, j, s, s', r, hok, hds, hrun => by
    simp only [Ind.liftFieldDoms] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    simp only [denoteEList, Option.some.injEq] at hds
    subst hds
    exact ⟨GS_ir'.refl hok, rfl⟩
  | d :: ds, dsP, j, s, s', r, hok, hds, hrun => by
    obtain ⟨x, xs, rfl, hx, hxs⟩ := denoteEList_inv_ir' hds
    simp only [Ind.liftFieldDoms] at hrun
    obtain ⟨d', s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨g1, hd'⟩ := liftFast_run_ir' hok hx h1
    obtain ⟨rest, s₂, h3, h4⟩ := AM.bind_ok h2
    obtain ⟨g2, hrest⟩ :=
      liftFieldDoms_run_ir' amt ds xs (j + 1) g1.ok (denoteEList_ext_ir' g1.ext hxs) h3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    refine ⟨g1.trans g2, ?_⟩
    rw [mapIdx_shift_ir' (fun n d => Expr.liftLooseBVars amt n d)]
    exact denoteEList_cons_ir' (decodeE_ext g2.ext hd') hrest

theorem liftFieldDoms_run (amt : Nat) : ∀ (ds : List Handle) (dsP : List Expr) (j : Nat)
    {s s' : σ} {r : List Handle},
    CheckOK Pf env fe s → denoteEList (IndCtx.store s) ds = some dsP →
    Ind.liftFieldDoms amt ds j s = .ok (r, s') →
    CoreStep Pf env fe s s' ∧
      denoteEList (IndCtx.store s') r = some (dsP.mapIdx (fun k d => d.liftLooseBVars amt (j + k))) := by
  intro ds dsP j s s' r hok hds hrun
  obtain ⟨g, h⟩ := liftFieldDoms_run_ir' amt ds dsP j hok.state hds hrun
  exact ⟨g.toCore hok, h⟩

private theorem liftIdxArgs_run_ir' (amt nT nF : Nat) : ∀ (as : List Handle) (asP : List Expr)
    {s s' : σ} {r : List Handle},
    StateOK s → denoteEList (IndCtx.store s) as = some asP →
    Ind.liftIdxArgs amt nT nF as s = .ok (r, s') →
    GS_ir' s s' ∧
      denoteEList (IndCtx.store s') r =
        some (asP.map (fun a => (a.dropVars nT).liftLooseBVars amt nF))
  | [], asP, s, s', r, hok, has, hrun => by
    simp only [Ind.liftIdxArgs] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    simp only [denoteEList, Option.some.injEq] at has
    subst has
    exact ⟨GS_ir'.refl hok, rfl⟩
  | a :: as, asP, s, s', r, hok, has, hrun => by
    obtain ⟨x, xs, rfl, hx, hxs⟩ := denoteEList_inv_ir' has
    simp only [Ind.liftIdxArgs] at hrun
    obtain ⟨b, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨g1, hb⟩ := exprDropVars_run_ir' nT hok hx h1
    obtain ⟨c, s₂, h3, h4⟩ := AM.bind_ok h2
    obtain ⟨g2, hc⟩ := liftFast_run_ir' g1.ok hb h3
    obtain ⟨rest, s₃, h5, h6⟩ := AM.bind_ok h4
    obtain ⟨g3, hrest⟩ :=
      liftIdxArgs_run_ir' amt nT nF as xs (g1.trans g2).ok
        (denoteEList_ext_ir' (g1.trans g2).ext hxs) h5
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h6
    refine ⟨(g1.trans g2).trans g3, ?_⟩
    simp only [List.map_cons]
    exact denoteEList_cons_ir' (decodeE_ext g3.ext hc) hrest

theorem liftIdxArgs_run (amt nT nF : Nat) : ∀ (as : List Handle) (asP : List Expr)
    {s s' : σ} {r : List Handle},
    CheckOK Pf env fe s → denoteEList (IndCtx.store s) as = some asP →
    Ind.liftIdxArgs amt nT nF as s = .ok (r, s') →
    CoreStep Pf env fe s s' ∧
      denoteEList (IndCtx.store s') r =
        some (asP.map (fun a => (a.dropVars nT).liftLooseBVars amt nF)) := by
  intro as asP s s' r hok has hrun
  obtain ⟨g, h⟩ := liftIdxArgs_run_ir' amt nT nF as asP hok.state has hrun
  exact ⟨g.toCore hok, h⟩

private theorem iotaPartsOfAt_run_ir' {s s' : σ} {rr : IotaRec} {x : IotaRecP} {rP nIdx i : Nat}
    {rl : RecRuleH} {r : Option IIotaParts} (hok : StateOK s)
    (hrr : RecRel (IndCtx.store s) rr x)
    (hrun : Ind.iotaPartsOfAt rr rP nIdx i rl s = .ok (r, s')) :
    GS_ir' s s' ∧ ∀ p, r = some p →
      ∃ pP, iotaPartsOfAtP x rP nIdx i rl.nfields = some pP ∧ PartsRel (IndCtx.store s') p pP := by
  obtain ⟨hpre, hmin, hus, hpar⟩ := hrr
  simp only [Ind.iotaPartsOfAt] at hrun
  by_cases hi : i < rr.minors.length
  · rw [ite_eq_left hi] at hrun
    obtain ⟨d, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨g1, hd⟩ := exprGetD_run_ir' hok hpre h1
    obtain ⟨o, s₂, h3, h4⟩ := AM.bind_ok h2
    obtain ⟨rfl, ho⟩ := stripPis_run_ir' rl.nfields g1.ok hd h3
    unfold iotaPartsOfAtP
    have hq : x.minors[i]? = some (rr.minors.getD i 0) := by
      rw [← hmin, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    rw [hq]
    simp only
    cases o with
    | none =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
      exact ⟨g1, fun p hp => nomatch hp⟩
    | some q =>
      obtain ⟨fd, inner⟩ := q
      obtain ⟨fdP, innerP, hx, hfd, hinner⟩ := denoteOpen_some_ir' ho
      rw [hx]
      dsimp only at h4 ⊢
      obtain ⟨fds, s₃, h5, h6⟩ := AM.bind_ok h4
      obtain ⟨g2, hfds⟩ := liftFieldDoms_run_ir' _ fd fdP 0 g1.ok hfd h5
      obtain ⟨t, s₄, h7, h8⟩ := AM.bind_ok h6
      obtain ⟨rfl, ht1, ht2⟩ := piTele_run_ir' coreWalkFuel g2.ok.wf (decodeE_ext g2.ext hinner) h7
      obtain ⟨args, s₅, h9, h10⟩ := AM.bind_ok h8
      obtain ⟨rfl, hargs⟩ := getAppArgs_run_ir' coreWalkFuel g2.ok ht2 h9
      obtain ⟨idx, s₆, h11, h12⟩ := AM.bind_ok h10
      obtain ⟨g3, hidx⟩ :=
        liftIdxArgs_run_ir' _ t.1 rl.nfields _ _ g2.ok (denoteEList_take_ir' nIdx hargs) h11
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h12
      refine ⟨(g1.trans g2).trans g3, fun p hp => ?_⟩
      cases hp
      refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
      · simpa using denoteEList_ext_ir' g3.ext hfds
      · rw [ht1] at hidx; exact hidx
      · exact decodeLs_ext ((g1.trans g2).trans g3).ext hus
      · exact denoteEList_ext_ir' ((g1.trans g2).trans g3).ext hpar
  · rw [ite_eq_right hi] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨GS_ir'.refl hok, fun p hp => nomatch hp⟩

theorem iotaPartsOfAt_run {s s' : σ} {rr : IotaRec} {x : IotaRecP} {rP nIdx i : Nat}
    {rl : RecRuleH} {r : Option IIotaParts} (hok : CheckOK Pf env fe s)
    (hrr : RecRel (IndCtx.store s) rr x)
    (hrun : Ind.iotaPartsOfAt rr rP nIdx i rl s = .ok (r, s')) :
    CoreStep Pf env fe s s' ∧ ∀ p, r = some p →
      ∃ pP, iotaPartsOfAtP x rP nIdx i rl.nfields = some pP ∧ PartsRel (IndCtx.store s') p pP := by
  obtain ⟨g, h⟩ := iotaPartsOfAt_run_ir' hok.state hrr hrun
  exact ⟨g.toCore hok, h⟩

/-! ## A rule's parts through its constructor (`iotaPartsAt`) -/

private theorem decodeLList_eq_mapM_ir' (st : Store) :
    ∀ hs : List Handle, st.decodeLList hs = hs.mapM st.decodeL
  | [] => rfl
  | h :: hs => by
    simp only [Store.decodeLList, List.mapM_cons, decodeLList_eq_mapM_ir' st hs]
    cases st.decodeL h <;> cases hs.mapM st.decodeL <;> rfl

private theorem paramLevels_go_run_ir' : ∀ (lps : List Handle) {lpsP : List ConLeche.Name}
    {s s' : σ} {r : List Handle},
    StateOK s → denoteNList (IndCtx.store s) lps = some lpsP →
    (Ind.paramLevels.go lps : AM σ (List Handle)) s = .ok (r, s') →
    GS_ir' s s' ∧ (IndCtx.store s').decodeLList r = some (lpsP.map Level.param)
  | [], lpsP, s, s', r, hok, hl, hrun => by
    simp only [Ind.paramLevels.go] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    simp only [denoteNList, Option.some.injEq] at hl; subst hl
    exact ⟨GS_ir'.refl hok, rfl⟩
  | n :: ns, lpsP, s, s', r, hok, hl, hrun => by
    simp only [denoteNList] at hl
    cases hn : (IndCtx.store s).decodeN n with
    | none => rw [hn] at hl; simp at hl
    | some N =>
      cases hns : denoteNList (IndCtx.store s) ns with
      | none => rw [hn, hns] at hl; simp at hl
      | some Ns =>
        rw [hn, hns] at hl
        obtain rfl := (Option.some.inj hl).symm
        simp only [Ind.paramLevels.go] at hrun
        obtain ⟨u, s₁, h1, h2⟩ := AM.bind_ok hrun
        have hk : (IndCtx.store s).KidsOK (.l (.param n)) := by
          simp only [Store.KidsOK, hn, Option.isSome_some]
        obtain ⟨g1, hi⟩ := intern_run_ir' hok hk h1
        have hu := (mkLParam_spec hok.wf hn hi).2.2
        obtain ⟨rest, s₂, h3, h4⟩ := AM.bind_ok h2
        obtain ⟨g2, hrest⟩ := paramLevels_go_run_ir' ns g1.ok (denoteNList_ext_ir' g1.ext hns) h3
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
        refine ⟨g1.trans g2, ?_⟩
        simp only [List.map_cons, Store.decodeLList, decodeL_ext g2.ext hu, hrest, opt2]

private theorem paramLevels_run_ir' {lps : List Handle} {lpsP : List ConLeche.Name} {s s' : σ}
    {r : Handle} (hok : StateOK s) (hl : denoteNList (IndCtx.store s) lps = some lpsP)
    (hrun : (Ind.paramLevels lps : AM σ Handle) s = .ok (r, s')) :
    GS_ir' s s' ∧ (IndCtx.store s').decodeLs r = some (lpsP.map Level.param) := by
  unfold Ind.paramLevels at hrun
  obtain ⟨hs, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨g1, hd⟩ := paramLevels_go_run_ir' lps hok hl h1
  obtain ⟨g2, hd2⟩ := internLsNode_run_ir' g1.ok hd h2
  exact ⟨g1.trans g2, hd2⟩

private theorem ctorLevelsAt_run_ir' {s s' : σ} {rl : RecRuleH} {rlP : RecRule} {lps : List Handle}
    {lpsP : List ConLeche.Name} {r : Handle} (hok : StateOK s)
    (hf : Store.decFire (IndCtx.store s) rl.fire = some rlP.fire)
    (hlps : denoteNList (IndCtx.store s) lps = some lpsP)
    (hrun : Ind.ctorLevelsAt rl lps s = .ok (r, s')) :
    GS_ir' s s' ∧ Store.decodeLs (IndCtx.store s') r = some (rlP.ctorLevels lpsP) := by
  unfold Ind.ctorLevelsAt at hrun
  unfold RecRule.ctorLevels
  generalize rlP.fire = F at hf ⊢
  cases hfire : rl.fire with
  | plain =>
    rw [hfire] at hf hrun
    simp only [Store.decFire, Option.some.injEq] at hf
    subst hf
    exact paramLevels_run_ir' hok hlps hrun
  | nested lv ps =>
    rw [hfire] at hf hrun
    cases h1 : (IndCtx.store s).decLs lv <;> cases h2 : (IndCtx.store s).decEs ps <;>
      simp [Store.decFire, h1, h2, bind, pure] at hf
    subst hf
    rw [Store.decLs] at h1
    exact internLsNode_run_ir' hok (by rw [decodeLList_eq_mapM_ir']; exact h1) hrun
  | levels lv =>
    rw [hfire] at hf hrun
    cases h1 : (IndCtx.store s).decLs lv <;> simp [Store.decFire, h1, bind, pure] at hf
    subst hf
    rw [Store.decLs] at h1
    exact internLsNode_run_ir' hok (by rw [decodeLList_eq_mapM_ir']; exact h1) hrun

theorem ctorLevelsAt_run {s s' : σ} {rl : RecRuleH} {rlP : RecRule} {lps : List Handle}
    {lpsP : List ConLeche.Name} {r : Handle} (hok : CheckOK Pf env fe s)
    (hf : Store.decFire (IndCtx.store s) rl.fire = some rlP.fire)
    (hlps : denoteNList (IndCtx.store s) lps = some lpsP)
    (hrun : Ind.ctorLevelsAt rl lps s = .ok (r, s')) :
    CoreStep Pf env fe s s' ∧ Store.decodeLs (IndCtx.store s') r = some (rlP.ctorLevels lpsP) := by
  obtain ⟨g, h⟩ := ctorLevelsAt_run_ir' hok.state hf hlps hrun
  exact ⟨g.toCore hok, h⟩

private theorem iotaBVars_run_ir' (rP n : Nat) : ∀ (m i : Nat), n - i = m → ∀ {s s' : σ}
    {r : List Handle}, StateOK s → Ind.iotaBVars rP n i s = .ok (r, s') →
    GS_ir' s s' ∧ denoteEList (IndCtx.store s') r =
      some ((List.range' i (n - i)).map fun j => Expr.bvar (rP - 1 - j)) := by
  intro m
  induction m with
  | zero =>
    intro i hm s s' r hok hrun
    rw [Ind.iotaBVars] at hrun
    have hi : ¬ i < n := by omega
    rw [ite_eq_right hi] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨GS_ir'.refl hok, by rw [hm]; rfl⟩
  | succ m ih =>
    intro i hm s s' r hok hrun
    rw [Ind.iotaBVars] at hrun
    have hi : i < n := by omega
    rw [ite_eq_left hi] at hrun
    obtain ⟨b, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨g1, hb⟩ := internBVarE_run_ir' hok h1
    obtain ⟨rest, s₂, h3, h4⟩ := AM.bind_ok h2
    obtain ⟨g2, hrest⟩ := ih (i + 1) (by omega) g1.ok h3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    refine ⟨g1.trans g2, ?_⟩
    have e1 : n - (i + 1) = m := by omega
    rw [e1] at hrest
    rw [hm, List.range'_succ, List.map_cons]
    exact denoteEList_cons_ir' (decodeE_ext g2.ext hb) hrest

theorem iotaBVars_run (rP n : Nat) : ∀ (m i : Nat), n - i = m → ∀ {s s' : σ}
    {r : List Handle}, CheckOK Pf env fe s → Ind.iotaBVars rP n i s = .ok (r, s') →
    CoreStep Pf env fe s s' ∧ denoteEList (IndCtx.store s') r =
      some ((List.range' i (n - i)).map fun j => Expr.bvar (rP - 1 - j)) := by
  intro m i hm s s' r hok hrun
  obtain ⟨g, h⟩ := iotaBVars_run_ir' rP n m i hm hok.state hrun
  exact ⟨g.toCore hok, h⟩

private theorem iotaParamsAt_run_ir' {s s' : σ} {rl : RecRuleH} {rlP : RecRule} {rP cnP : Nat}
    {r : List Handle} (hok : StateOK s)
    (hf : Store.decFire (IndCtx.store s) rl.fire = some rlP.fire)
    (hrun : Ind.iotaParamsAt rl rP cnP s = .ok (r, s')) :
    GS_ir' s s' ∧ denoteEList (IndCtx.store s') r = some (rlP.iotaParams rP cnP) := by
  unfold Ind.iotaParamsAt at hrun
  unfold RecRule.iotaParams
  have hbv : ∀ {r : List Handle} {s' : σ}, Ind.iotaBVars rP (min cnP rP) 0 s = .ok (r, s') →
      GS_ir' s s' ∧ denoteEList (IndCtx.store s') r =
        some ((List.range (min cnP rP)).map fun i => Expr.bvar (rP - 1 - i)) := by
    intro r s' h
    obtain ⟨g, hd⟩ := iotaBVars_run_ir' rP (min cnP rP) _ 0 rfl hok h
    refine ⟨g, ?_⟩
    rw [List.range_eq_range']; simpa using hd
  generalize rlP.fire = F at hf ⊢
  cases hfire : rl.fire with
  | plain =>
    rw [hfire] at hf hrun
    simp only [Store.decFire, Option.some.injEq] at hf
    subst hf
    exact hbv hrun
  | nested lv ps =>
    rw [hfire] at hf hrun
    cases h1 : (IndCtx.store s).decLs lv <;> cases h2 : (IndCtx.store s).decEs ps <;>
      simp [Store.decFire, h1, h2, bind, pure] at hf
    subst hf
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    rw [Store.decEs] at h2
    exact ⟨GS_ir'.refl hok, by rw [denoteEList_eq_mapM]; exact h2⟩
  | levels lv =>
    rw [hfire] at hf hrun
    cases h1 : (IndCtx.store s).decLs lv <;> simp [Store.decFire, h1, bind, pure] at hf
    subst hf
    exact hbv hrun

theorem iotaParamsAt_run {s s' : σ} {rl : RecRuleH} {rlP : RecRule} {rP cnP : Nat}
    {r : List Handle} (hok : CheckOK Pf env fe s)
    (hf : Store.decFire (IndCtx.store s) rl.fire = some rlP.fire)
    (hrun : Ind.iotaParamsAt rl rP cnP s = .ok (r, s')) :
    CoreStep Pf env fe s s' ∧ denoteEList (IndCtx.store s') r = some (rlP.iotaParams rP cnP) := by
  obtain ⟨g, h⟩ := iotaParamsAt_run_ir' hok.state hf hrun
  exact ⟨g.toCore hok, h⟩

private theorem iotaPartsAt_run_ir' {s s' : σ} {cvj : CValH} {cvjP : ConstantVal}
    {cnP mI rP : Nat} {rl : RecRuleH} {rlP : RecRule} {r : Option (IIotaParts × List Handle)}
    (hok : StateOK s) (hcv : Store.decCV (IndCtx.store s) cvj = some cvjP)
    (hrl : Store.decRule (IndCtx.store s) rl = some rlP)
    (hrun : Ind.iotaPartsAt cvj cnP mI rP rl s = .ok (r, s')) :
    GS_ir' s s' ∧ ∀ p pd, r = some (p, pd) → ∃ pP pdP rest,
      ConLeche.iotaPartsAt cvjP cnP mI rP rlP = some pP ∧ PartsRel (IndCtx.store s') p pP ∧
      (cvjP.type.instantiateLevelParams cvjP.levelParams
        (rlP.ctorLevels cvjP.levelParams)).stripPis cnP = some (pdP, rest) ∧
      denoteEList (IndCtx.store s') pd = some pdP := by
  obtain ⟨-, hlps, hty⟩ := decCV_parts_ir' hcv
  obtain ⟨-, hf, -, hnf⟩ := decRule_parts_ir' hrl
  unfold Ind.iotaPartsAt at hrun
  obtain ⟨lv, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨g1, hlv⟩ := ctorLevelsAt_run_ir' hok hf hlps h1
  obtain ⟨par, s₂, h3, h4⟩ := AM.bind_ok h2
  obtain ⟨g2, hpar⟩ := iotaParamsAt_run_ir' g1.ok (decFire_ext g1.ext hf) h3
  obtain ⟨ty, s₃, h5, h6⟩ := AM.bind_ok h4
  have g12 := g1.trans g2
  obtain ⟨g3, hty'⟩ := instLPFast_run_ir' g12.ok (denoteNList_ext_ir' g12.ext hlps)
    (decodeLs_ext g2.ext hlv) (decodeE_ext g12.ext hty) h5
  obtain ⟨o, s₄, h7, h8⟩ := AM.bind_ok h6
  obtain ⟨rfl, ho⟩ := stripPis_run_ir' cnP g3.ok hty' h7
  have g123 := g12.trans g3
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h8
    exact ⟨g123, fun p pd hp => nomatch hp⟩
  | some q =>
    obtain ⟨pd, cb⟩ := q
    obtain ⟨pdP0, cbP0, hx, hpd, hcb⟩ := denoteOpen_some_ir' ho
    dsimp only at h8
    unfold Ind.iotaPartsAtBody at h8
    obtain ⟨body, s₅, h9, h10⟩ := AM.bind_ok h8
    have hvs := valsDec_of_denote_ir' (denoteEList_reverse_ir' (denoteEList_ext_ir' g3.ext hpar))
    rw [← List.reverse_toArray] at hvs
    obtain ⟨g4, hbody⟩ := instantiateLiftFast_run_ir' g123.ok hvs hcb h9
    obtain ⟨o2, s₆, h11, h12⟩ := AM.bind_ok h10
    obtain ⟨rfl, ho2⟩ := stripPis_run_ir' rl.nfields g4.ok hbody h11
    cases o2 with
    | none =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h12
      exact ⟨g123.trans g4, fun p pd hp => nomatch hp⟩
    | some q2 =>
      obtain ⟨fd, concl⟩ := q2
      obtain ⟨fdP, conclP, hx2, hfd, hconcl⟩ := denoteOpen_some_ir' ho2
      dsimp only at h12
      obtain ⟨args, s₇, h13, h14⟩ := AM.bind_ok h12
      obtain ⟨rfl, hargs⟩ := getAppArgs_run_ir' coreWalkFuel g4.ok hconcl h13
      have g := g123.trans g4
      have hlen : par.length = (rlP.iotaParams rP cnP).length := denoteEList_length_ir' hpar
      have hidx := denoteEList_drop_ir' cnP hargs
      have hilen := denoteEList_length_ir' hidx
      rw [hnf] at hx2
      by_cases c1 : par.length = cnP
      · rw [ite_eq_left c1] at h14
        by_cases c2 : rP ≤ mI
        · rw [ite_eq_left c2] at h14
          by_cases c3 : (args.drop cnP).length = mI - rP
          · rw [ite_eq_left c3] at h14
            obtain ⟨rfl, rfl⟩ := AM.pure_ok h14
            refine ⟨g, fun p pd' hp => ?_⟩
            cases hp
            refine ⟨⟨fdP, conclP.getAppArgs.drop cnP, rlP.ctorLevels cvjP.levelParams,
              rlP.iotaParams rP cnP⟩, pdP0, cbP0, ?_, ⟨hfd, hidx, ?_, ?_⟩, hx, ?_⟩
            · have e1 : (rlP.iotaParams rP cnP).length = cnP := by omega
              have e3 : conclP.getAppArgs.length - cnP = mI - rP := by
                rw [← List.length_drop]; omega
              simp [ConLeche.iotaPartsAt, hx, hx2, e1, c2, e3, guard]
            · exact decodeLs_ext (g2.trans g3 |>.trans g4).ext hlv
            · exact denoteEList_ext_ir' (g3.trans g4).ext hpar
            · exact denoteEList_ext_ir' g4.ext hpd
          · rw [ite_eq_right c3] at h14
            obtain ⟨rfl, rfl⟩ := AM.pure_ok h14
            exact ⟨g, fun p pd hp => nomatch hp⟩
        · rw [ite_eq_right c2] at h14
          obtain ⟨rfl, rfl⟩ := AM.pure_ok h14
          exact ⟨g, fun p pd hp => nomatch hp⟩
      · rw [ite_eq_right c1] at h14
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h14
        exact ⟨g, fun p pd hp => nomatch hp⟩

theorem iotaPartsAt_run {s s' : σ} {cvj : CValH} {cvjP : ConstantVal}
    {cnP mI rP : Nat} {rl : RecRuleH} {rlP : RecRule} {r : Option (IIotaParts × List Handle)}
    (hok : CheckOK Pf env fe s) (hcv : Store.decCV (IndCtx.store s) cvj = some cvjP)
    (hrl : Store.decRule (IndCtx.store s) rl = some rlP)
    (hrun : Ind.iotaPartsAt cvj cnP mI rP rl s = .ok (r, s')) :
    CoreStep Pf env fe s s' ∧ ∀ p pd, r = some (p, pd) → ∃ pP pdP rest,
      ConLeche.iotaPartsAt cvjP cnP mI rP rlP = some pP ∧ PartsRel (IndCtx.store s') p pP ∧
      (cvjP.type.instantiateLevelParams cvjP.levelParams
        (rlP.ctorLevels cvjP.levelParams)).stripPis cnP = some (pdP, rest) ∧
      denoteEList (IndCtx.store s') pd = some pdP := by
  obtain ⟨g, h⟩ := iotaPartsAt_run_ir' hok.state hcv hrl hrun
  exact ⟨g.toCore hok, h⟩

/-! ## The comparisons -/

theorem denoteEList_cons_inv {st : Store} {a : Handle} {as : List Handle} {xs : List Expr}
    (h : denoteEList st (a :: as) = some xs) :
    ∃ x xs', xs = x :: xs' ∧ Store.decodeE st a = some x ∧ denoteEList st as = some xs' :=
  denoteEList_inv_ir' h

theorem denoteEList_nil_inv {st : Store} {xs : List Expr}
    (h : denoteEList st [] = some xs) : xs = [] := by
  simp only [denoteEList, Option.some.injEq] at h
  exact h.symm

theorem lvlEq_run {s s' : σ} {a b : Handle} {aP bP : Expr} {r : Bool}
    (hok : CheckOK Pf env fe s) (ha : Store.decodeE (IndCtx.store s) a = some aP)
    (hb : Store.decodeE (IndCtx.store s) b = some bP)
    (hrun : lvlEq coreWalkFuel a b s = .ok (r, s')) :
    CoreStep Pf env fe s s' ∧ r = aP.lvlEq bP := by
  obtain ⟨g, h⟩ := lvlEq_run_ir' coreWalkFuel hok.kok ha hb hrun
  exact ⟨g.toCore hok, h⟩

private theorem listLvlEq_run_ir' : ∀ (as bs : List Handle) (asP bsP : List Expr) {P env : Env}
    {V : EnvV} {s s' : σ} {r : Bool}, KOK P env V s →
    denoteEList (IndCtx.store s) as = some asP →
    denoteEList (IndCtx.store s) bs = some bsP →
    Ind.listLvlEq as bs s = .ok (r, s') →
    GS_ir' s s' ∧ r = ConLeche.listRel Expr.lvlEq asP bsP
  | [], [], asP, bsP, _, _, _, s, s', r, hk, ha, hb, hrun => by
    simp only [denoteEList, Option.some.injEq] at ha hb; subst ha; subst hb
    simp only [Ind.listLvlEq] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨GS_ir'.refl ⟨(hI (σ := σ)).wf hk, (hI (σ := σ)).ctx hk⟩, rfl⟩
  | [], b :: bs, asP, bsP, _, _, _, s, s', r, hk, ha, hb, hrun => by
    obtain ⟨y, ys, rfl, -, -⟩ := denoteEList_inv_ir' hb
    simp only [denoteEList, Option.some.injEq] at ha; subst ha
    simp only [Ind.listLvlEq] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨GS_ir'.refl ⟨(hI (σ := σ)).wf hk, (hI (σ := σ)).ctx hk⟩, rfl⟩
  | a :: as, [], asP, bsP, _, _, _, s, s', r, hk, ha, hb, hrun => by
    obtain ⟨x, xs, rfl, -, -⟩ := denoteEList_inv_ir' ha
    simp only [denoteEList, Option.some.injEq] at hb; subst hb
    simp only [Ind.listLvlEq] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨GS_ir'.refl ⟨(hI (σ := σ)).wf hk, (hI (σ := σ)).ctx hk⟩, rfl⟩
  | a :: as, b :: bs, asP, bsP, _, _, _, s, s', r, hk, ha, hb, hrun => by
    obtain ⟨x, xs, rfl, hx, hxs⟩ := denoteEList_inv_ir' ha
    obtain ⟨y, ys, rfl, hy, hys⟩ := denoteEList_inv_ir' hb
    simp only [Ind.listLvlEq] at hrun
    obtain ⟨c, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨g1, rfl⟩ := lvlEq_run_ir' coreWalkFuel hk hx hy h1
    simp only [ConLeche.listRel]
    cases hc : x.lvlEq y
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h2
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      exact ⟨g1, rfl⟩
    · simp only [hc, ↓reduceIte] at h2
      obtain ⟨g2, h⟩ := listLvlEq_run_ir' as bs xs ys (g1.kok _ _ _ hk)
        (denoteEList_ext_ir' g1.ext hxs) (denoteEList_ext_ir' g1.ext hys) h2
      exact ⟨g1.trans g2, by simp [h]⟩

theorem listLvlEq_run : ∀ (as bs : List Handle) (asP bsP : List Expr) {s s' : σ}
    {r : Bool}, CheckOK Pf env fe s → denoteEList (IndCtx.store s) as = some asP →
    denoteEList (IndCtx.store s) bs = some bsP →
    Ind.listLvlEq as bs s = .ok (r, s') →
    CoreStep Pf env fe s s' ∧ r = ConLeche.listRel Expr.lvlEq asP bsP := by
  intro as bs asP bsP s s' r hok ha hb hrun
  obtain ⟨g, h⟩ := listLvlEq_run_ir' as bs asP bsP hok.kok ha hb hrun
  exact ⟨g.toCore hok, h⟩

private theorem topName_run_ir' {s s' : σ} {str : String} {r : Handle}
    (hok : StateOK s) (hrun : Ind.topName str s = .ok (r, s')) :
    GS_ir' s s' ∧ Store.decodeN (IndCtx.store s') r = some (.str .anonymous str) := by
  unfold Ind.topName at hrun
  obtain ⟨a, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨g1, ha⟩ := internNAnon_run_ir' hok h1
  obtain ⟨x, s₂, h3, h4⟩ := AM.bind_ok h2
  obtain ⟨g2, hx⟩ := internS_run_ir' g1.ok h3
  obtain ⟨g3, hr⟩ := internNStr_run_ir' g2.ok (decodeN_ext g2.ext ha) hx h4
  exact ⟨(g1.trans g2).trans g3, hr⟩

theorem topName_run {s s' : σ} {str : String} {r : Handle}
    (hok : CheckOK Pf env fe s) (hrun : Ind.topName str s = .ok (r, s')) :
    CoreStep Pf env fe s s' ∧ Store.decodeN (IndCtx.store s') r = some (.str .anonymous str) := by
  obtain ⟨g, h⟩ := topName_run_ir' hok.state hrun
  exact ⟨g.toCore hok, h⟩

theorem nidx_eq_of_beq {st : Store} {a b : Handle} {x y : ConLeche.Name}
    (h : (a == b) = true) (ha : Store.decodeN st a = some x) (hb : Store.decodeN st b = some y) :
    x = y := by
  have e := eq_of_beq h
  subst e
  rw [ha] at hb
  exact Option.some.inj hb

private theorem envOKV_decode_parts_ir' {st : Store} {V : EnvV} {env : Env} (hV : EnvOKV st V env) :
    ∃ cs ts os, V.base.consts.toList.mapM st.decCI = some cs ∧
      V.base.tables.toList.mapM st.decPT = some ts ∧ V.ovl.mapM st.decCI = some os ∧
      env = ⟨os ++ cs.reverse, ts.reverse⟩ := by
  have hd := hV.decode
  unfold EnvV.decode EnvT.decode at hd
  cases h1 : V.base.consts.toList.mapM st.decCI <;> cases h2 : V.base.tables.toList.mapM st.decPT <;>
    cases h3 : V.ovl.mapM st.decCI <;> simp [h1, h2, h3, bind, pure] at hd
  exact ⟨_, _, _, rfl, rfl, rfl, hd.symm⟩

private theorem findV_decCI_ir' {st : Store} {V : EnvV} {env : Env} (hV : EnvOKV st V env) {h : Handle}
    {c : CInfoH} (hf : V.findV st h = some c) : ∃ C, st.decCI c = some C := by
  obtain ⟨cs, ts, os, hcs, -, hos, -⟩ := envOKV_decode_parts_ir' hV
  unfold EnvV.findV at hf
  split at hf
  · rename_i c' hc'
    simp only [Option.some.injEq] at hf
    subst hf
    exact Option.isSome_iff_exists.mp (EnvGrow.mapM_some_isSome hos (List.mem_of_find?_eq_some hc'))
  · unfold EnvT.findH at hf
    split at hf
    · exact Option.isSome_iff_exists.mp
        (EnvGrow.mapM_some_isSome hcs (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hf)))
    · simp at hf

private theorem findV_find_ir' {st : Store} {V : EnvV} {env : Env} (hV : EnvOKV st V env) {n : Handle}
    {N : ConLeche.Name} (hn : st.decodeN n = some N) {c : CInfoH} (hc : V.findV st n = some c) :
    ∃ C, st.decCI c = some C ∧ env.find? N = some C := by
  obtain ⟨C, hC⟩ := findV_decCI_ir' hV hc
  have hf := hV.find n N hn
  rw [hc, Option.bind_some, hC] at hf
  exact ⟨C, hC, hf.symm⟩

private theorem decodeL_param_ir' {st : Store} {u p : Handle} {uP : Level}
    (hv : st.viewL? u = some (.param p)) (hd : st.decodeL u = some uP) :
    ∃ P, uP = .param P ∧ st.decodeN p = some P := by
  have hi := decodeL_inv hd
  cases uP with
  | param P =>
    obtain ⟨nh, hv', -, hn⟩ := hi
    rw [hv] at hv'
    cases hv'
    exact ⟨P, rfl, hn⟩
  | zero => rw [hv] at hi; cases hi
  | succ a => obtain ⟨_, hv', -⟩ := hi; rw [hv] at hv'; cases hv'
  | max a b => obtain ⟨_, _, hv', -⟩ := hi; rw [hv] at hv'; cases hv'
  | imax a b => obtain ⟨_, _, hv', -⟩ := hi; rw [hv] at hv'; cases hv'

section Ann

variable {E : Env} {feR : EnvV}

private theorem annWitness_run_ir' {s s' : σ} {D : Handle} {DP : Expr} {r : Bool}
    (hok : StateOK s) (hE : IFEnvOK E feR s)
    (hD : Store.decodeE (IndCtx.store s) D = some DP)
    (hrun : Ind.annWitness feR D s = .ok (r, s')) :
    GS_ir' s s' ∧ (r = true → ConLeche.annWitness E.find? DP = true) := by
  unfold Ind.annWitness at hrun
  rw [tagOf_bind_ir' hok.wf hD] at hrun
  cases DP
  case const N us =>
    simp only [exprTag, beq_self_eq_true, ↓reduceIte] at hrun
    obtain ⟨o, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨rfl, n, u, rfl, hn, hu⟩ := viewConst_dec_ir' hD h1
    simp only at h2
    obtain ⟨o2, s₂, h3, h4⟩ := AM.bind_ok h2
    obtain ⟨rfl, rfl⟩ := viewLsLen_run_ir' h3
    rw [lsLen_spec hu] at h4
    cases us with
    | cons l ls =>
      simp only [List.length_cons] at h4
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
      exact ⟨GS_ir'.refl hok, fun hr => nomatch hr⟩
    | nil =>
      simp only [List.length_nil] at h4
      obtain ⟨x, s₃, h5, h6⟩ := AM.bind_ok h4
      obtain ⟨g1, hx⟩ := internS_run_ir' hok h5
      obtain ⟨m, s₄, h7, h8⟩ := AM.bind_ok h6
      obtain ⟨g2, hm⟩ := internNStr_run_ir' g1.ok (decodeN_ext g1.ext hn) hx h7
      have g12 := g1.trans g2
      have hE' := IFEnvOK.mono_ir' hE g12
      obtain ⟨o3, s₅, h9, h10⟩ := AM.bind_ok h8
      obtain ⟨hs, ho3⟩ := find?_run_ir' h9
      subst hs
      cases o3 with
      | none =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h10
        exact ⟨g12, fun hr => nomatch hr⟩
      | some c =>
        obtain ⟨C, hC, hfind⟩ := findV_find_ir' hE'.view hm ho3.symm
        have hcv := EnvGrow.decCI_cv hC
        obtain ⟨-, hlps, hty⟩ := decCV_parts_ir' hcv
        simp only at h10
        by_cases hb : (c.toConstantVal.type == D) = true
        · rw [ite_eq_left hb] at h10
          obtain ⟨rfl, rfl⟩ := AM.pure_ok h10
          refine ⟨g12, fun hr => ?_⟩
          simp only [CInfoH.toConstantVal] at hb
          simp only [CInfoH.toConstantVal, CValH.levelParams, beq_iff_eq,
            List.length_eq_zero_iff] at hr
          rw [hr] at hlps
          simp only [denoteNList, Option.some.injEq] at hlps
          have hbe : (C.toConstantVal.type == Expr.const N []) = true := by
            rw [beq_decodeE g12.ok.wf hty (decodeE_ext g12.ext hD)]; exact hb
          simp only [ConLeche.annWitness, hfind, hbe, ← hlps, List.isEmpty_nil, Bool.and_self]
        · rw [ite_eq_right hb] at h10
          obtain ⟨rfl, rfl⟩ := AM.pure_ok h10
          exact ⟨g12, fun hr => nomatch hr⟩
  all_goals
    simp only [exprTag] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨GS_ir'.refl hok, fun hr => nomatch hr⟩

theorem annWitness_run {s s' : σ} {D : Handle} {DP : Expr} {r : Bool}
    (hok : CheckOK Pf env fe s) (hE : IFEnvOK E feR s)
    (hD : Store.decodeE (IndCtx.store s) D = some DP)
    (hrun : Ind.annWitness feR D s = .ok (r, s')) :
    CoreStep Pf env fe s s' ∧ (r = true → ConLeche.annWitness E.find? DP = true) := by
  obtain ⟨g, h⟩ := annWitness_run_ir' hok.state hE hD hrun
  exact ⟨g.toCore hok, h⟩

private theorem annIdentBody_run_ir' {s s' : σ} {p p' : Handle} {pN p'N : ConLeche.Name}
    {arity : Nat} {b : Handle} {bP : Expr} {r : Bool}
    (hok : StateOK s) (hE : IFEnvOK E feR s)
    (hp : Store.decodeN (IndCtx.store s) p = some pN) (hp' : Store.decodeN (IndCtx.store s) p' = some p'N)
    (hb : Store.decodeE (IndCtx.store s) b = some bP)
    (hrun : Ind.annIdentBody feR p p' arity b s = .ok (r, s')) :
    GS_ir' s s' ∧
      (r = true → ConLeche.annIdentVal E.find? [pN] arity (.lam (.sort (.param p'N)) bP) = true) := by
  have hwf := hok.wf
  unfold Ind.annIdentBody at hrun
  by_cases a1 : arity = 1
  · subst a1
    rw [ite_eq_left (by rfl)] at hrun
    rw [tagOf_bind_ir' hwf hb] at hrun
    cases bP
    case bvar j =>
      simp only [exprTag, beq_self_eq_true, ↓reduceIte] at hrun
      obtain ⟨o, s₁, h1, h2⟩ := AM.bind_ok hrun
      obtain ⟨rfl, rfl⟩ := viewBVar_dec_ir' hb h1
      simp only at h2
      by_cases j0 : j = 0
      · subst j0
        rw [ite_eq_left (by rfl)] at h2
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
        refine ⟨GS_ir'.refl hok, fun hr => ?_⟩
        simp only [ConLeche.annIdentVal]
        rw [beq_decodeN hwf hp hp']; exact hr
      · rw [ite_eq_right (by simpa using j0)] at h2
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
        exact ⟨GS_ir'.refl hok, fun hr => nomatch hr⟩
    all_goals
      simp only [exprTag] at hrun
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
      exact ⟨GS_ir'.refl hok, fun hr => nomatch hr⟩
  · rw [ite_eq_right (by simpa using a1)] at hrun
    by_cases a2 : arity = 2
    · subst a2
      rw [ite_eq_left (by rfl)] at hrun
      rw [tagOf_bind_ir' hwf hb] at hrun
      cases bP
      case lam DP cP =>
        simp only [exprTag, beq_self_eq_true, ↓reduceIte] at hrun
        obtain ⟨o, s₁, h1, h2⟩ := AM.bind_ok hrun
        obtain ⟨rfl, D, c, rfl, hD, hc⟩ := viewBind_lam_ir' hb h1
        simp only at h2
        rw [tagOf_bind_ir' hwf hc] at h2
        cases cP
        case bvar j =>
          simp only [exprTag, beq_self_eq_true, ↓reduceIte] at h2
          obtain ⟨o2, s₂, h3, h4⟩ := AM.bind_ok h2
          obtain ⟨rfl, rfl⟩ := viewBVar_dec_ir' hc h3
          simp only at h4
          by_cases j1 : j = 1
          · subst j1
            rw [ite_eq_left (by rfl)] at h4
            by_cases hpp : (p == p') = true
            · rw [ite_eq_left hpp] at h4
              obtain ⟨z, s₃, h5, h6⟩ := AM.bind_ok h4
              obtain ⟨g1, hz⟩ := internBVarE_run_ir' hok h5
              have hpN : (pN == p'N) = true := by rw [beq_decodeN hwf hp hp']; exact hpp
              by_cases hDz : (D == z) = true
              · rw [ite_eq_left hDz] at h6
                obtain ⟨rfl, rfl⟩ := AM.pure_ok h6
                refine ⟨g1, fun _ => ?_⟩
                have h0 : (DP == Expr.bvar 0) = true := by
                  rw [beq_decodeE g1.ok.wf (decodeE_ext g1.ext hD) hz]; exact hDz
                simp only [ConLeche.annIdentVal, hpN, h0, Bool.true_or, Bool.and_self]
              · rw [ite_eq_right hDz] at h6
                obtain ⟨g2, hw⟩ :=
                  annWitness_run_ir' g1.ok (IFEnvOK.mono_ir' hE g1) (decodeE_ext g1.ext hD) h6
                refine ⟨g1.trans g2, fun hr => ?_⟩
                simp only [ConLeche.annIdentVal, hpN, hw hr, Bool.or_true, Bool.and_self]
            · rw [ite_eq_right hpp] at h4
              obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
              exact ⟨GS_ir'.refl hok, fun hr => nomatch hr⟩
          · rw [ite_eq_right (by simpa using j1)] at h4
            obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
            exact ⟨GS_ir'.refl hok, fun hr => nomatch hr⟩
        all_goals
          simp only [exprTag] at h2
          obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
          exact ⟨GS_ir'.refl hok, fun hr => nomatch hr⟩
      all_goals
        simp only [exprTag] at hrun
        obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
        exact ⟨GS_ir'.refl hok, fun hr => nomatch hr⟩
    · rw [ite_eq_right (by simpa using a2)] at hrun
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
      exact ⟨GS_ir'.refl hok, fun hr => nomatch hr⟩

theorem annIdentBody_run {s s' : σ} {p p' : Handle} {pN p'N : ConLeche.Name}
    {arity : Nat} {b : Handle} {bP : Expr} {r : Bool}
    (hok : CheckOK Pf env fe s) (hE : IFEnvOK E feR s)
    (hp : Store.decodeN (IndCtx.store s) p = some pN) (hp' : Store.decodeN (IndCtx.store s) p' = some p'N)
    (hb : Store.decodeE (IndCtx.store s) b = some bP)
    (hrun : Ind.annIdentBody feR p p' arity b s = .ok (r, s')) :
    CoreStep Pf env fe s s' ∧
      (r = true → ConLeche.annIdentVal E.find? [pN] arity (.lam (.sort (.param p'N)) bP) = true) := by
  obtain ⟨g, h⟩ := annIdentBody_run_ir' hok.state hE hp hp' hb hrun
  exact ⟨g.toCore hok, h⟩

private theorem annIdentVal_run_ir' {s s' : σ} {lps : List Handle} {lpsP : List ConLeche.Name}
    {arity : Nat} {v : Handle} {vP : Expr} {r : Bool}
    (hok : StateOK s) (hE : IFEnvOK E feR s)
    (hlps : denoteNList (IndCtx.store s) lps = some lpsP)
    (hv : Store.decodeE (IndCtx.store s) v = some vP)
    (hrun : Ind.annIdentVal feR lps arity v s = .ok (r, s')) :
    GS_ir' s s' ∧ (r = true → ConLeche.annIdentVal E.find? lpsP arity vP = true) := by
  have hwf := hok.wf
  unfold Ind.annIdentVal at hrun
  rcases lps with _ | ⟨p, _ | ⟨q, rest⟩⟩
  · rw [ite_eq_right (by simp)] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨GS_ir'.refl hok, fun hr => nomatch hr⟩
  · rw [ite_eq_left (by rfl)] at hrun
    obtain ⟨pN, rfl, hp⟩ : ∃ pN, lpsP = [pN] ∧ (IndCtx.store s).decodeN p = some pN := by
      simp only [denoteNList] at hlps
      cases hpn : (IndCtx.store s).decodeN p with
      | none => rw [hpn] at hlps; simp at hlps
      | some P =>
        rw [hpn] at hlps
        simp only [Option.some.injEq] at hlps
        exact ⟨P, hlps.symm, rfl⟩
    rw [tagOf_bind_ir' hwf hv] at hrun
    cases vP
    case lam tyP bP =>
      simp only [exprTag, beq_self_eq_true, ↓reduceIte] at hrun
      obtain ⟨o, s₁, h1, h2⟩ := AM.bind_ok hrun
      obtain ⟨rfl, ty, b, rfl, hty, hb⟩ := viewBind_lam_ir' hv h1
      simp only at h2
      rw [tagOf_bind_ir' hwf hty] at h2
      cases tyP
      case sort uP =>
        simp only [exprTag, beq_self_eq_true, ↓reduceIte] at h2
        obtain ⟨o2, s₂, h3, h4⟩ := AM.bind_ok h2
        obtain ⟨rfl, u, rfl, hu⟩ := viewSort_dec_ir' hty h3
        simp only at h4
        obtain ⟨w, s₃, h5, h6⟩ := AM.bind_ok h4
        obtain ⟨rfl, hw⟩ := viewL_run_ir' h5
        cases w
        case param p' =>
          obtain ⟨P', rfl, hp'⟩ := decodeL_param_ir' hw hu
          simp only at h6
          exact annIdentBody_run_ir' hok hE hp hp' hb h6
        all_goals
          simp only at h6
          obtain ⟨rfl, rfl⟩ := AM.pure_ok h6
          exact ⟨GS_ir'.refl hok, fun hr => nomatch hr⟩
      all_goals
        simp only [exprTag] at h2
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
        exact ⟨GS_ir'.refl hok, fun hr => nomatch hr⟩
    all_goals
      simp only [exprTag] at hrun
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
      exact ⟨GS_ir'.refl hok, fun hr => nomatch hr⟩
  · rw [ite_eq_right (by simp)] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨GS_ir'.refl hok, fun hr => nomatch hr⟩

theorem annIdentVal_run {s s' : σ} {lps : List Handle} {lpsP : List ConLeche.Name}
    {arity : Nat} {v : Handle} {vP : Expr} {r : Bool}
    (hok : CheckOK Pf env fe s) (hE : IFEnvOK E feR s)
    (hlps : denoteNList (IndCtx.store s) lps = some lpsP)
    (hv : Store.decodeE (IndCtx.store s) v = some vP)
    (hrun : Ind.annIdentVal feR lps arity v s = .ok (r, s')) :
    CoreStep Pf env fe s s' ∧ (r = true → ConLeche.annIdentVal E.find? lpsP arity vP = true) := by
  obtain ⟨g, h⟩ := annIdentVal_run_ir' hok.state hE hlps hv hrun
  exact ⟨g.toCore hok, h⟩

private theorem annIdent_run_ir' {s s' : σ} {n : Handle} {nm : ConLeche.Name} {arity : Nat} {r : Bool}
    (hok : StateOK s) (hE : IFEnvOK E feR s)
    (hn : Store.decodeN (IndCtx.store s) n = some nm)
    (hrun : Ind.annIdent feR n arity s = .ok (r, s')) :
    GS_ir' s s' ∧ (r = true → ConLeche.annIdent E.find? nm arity = true) := by
  unfold Ind.annIdent at hrun
  obtain ⟨o, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨hs, ho⟩ := find?_run_ir' h1
  subst hs
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
    exact ⟨GS_ir'.refl hok, fun hr => nomatch hr⟩
  | some c =>
    obtain ⟨C, hC, hfind⟩ := findV_find_ir' hE.view hn ho.symm
    cases c
    case defnInfo v x hh =>
      simp only [Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hC
      obtain ⟨CV, hCV, X, hX, rfl⟩ := hC
      obtain ⟨-, hlps, -⟩ := decCV_parts_ir' hCV
      simp only at h2
      obtain ⟨g, h⟩ := annIdentVal_run_ir' hok hE hlps hX h2
      refine ⟨g, fun hr => ?_⟩
      simp only [ConLeche.annIdent, hfind]
      exact h hr
    all_goals
      simp only at h2
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      exact ⟨GS_ir'.refl hok, fun hr => nomatch hr⟩

theorem annIdent_run {s s' : σ} {n : Handle} {nm : ConLeche.Name} {arity : Nat} {r : Bool}
    (hok : CheckOK Pf env fe s) (hE : IFEnvOK E feR s)
    (hn : Store.decodeN (IndCtx.store s) n = some nm)
    (hrun : Ind.annIdent feR n arity s = .ok (r, s')) :
    CoreStep Pf env fe s s' ∧ (r = true → ConLeche.annIdent E.find? nm arity = true) := by
  obtain ⟨g, h⟩ := annIdent_run_ir' hok.state hE hn hrun
  exact ⟨g.toCore hok, h⟩

theorem annEq_of_lvlEq (find? : ConLeche.Name → Option ConstantInfo) {a c : Expr}
    (h : a.lvlEq c = true) : ConLeche.annEq find? a c = true := by
  rw [ConLeche.annEq.eq_def]
  split <;> simp [h]

/-- `annHead_run`'s walk, up to the continuation: a pure step to `t`, then either a refusal there
or the continuation run from `t`. -/
private theorem annHead_gen_ir' {s s' : σ} {n : Handle} {nm : ConLeche.Name} {us : Handle}
    {ls : List Level} {arity : Nat} {s1 s2 : String}
    {k : AM σ Bool} {r : Bool}
    (hok : StateOK s) (hE : IFEnvOK E feR s)
    (hn : Store.decodeN (IndCtx.store s) n = some nm) (hus : Store.decodeLs (IndCtx.store s) us = some ls)
    (hrun : (do
      match ← viewLsLen us with
      | some 1 => do
        let o ← topName s1
        let t ← topName s2
        if n == o || n == t then
          if ← annIdent feR n arity then k else pure false
        else pure false
      | some _ => pure false
      | none => failDanglingLs) s = .ok (r, s')) :
    ∃ t, GS_ir' s t ∧ ((r = false ∧ s' = t) ∨ ((∃ l, ls = [l]) ∧
      (nm = .str .anonymous s1 ∨ nm = .str .anonymous s2) ∧
      ConLeche.annIdent E.find? nm arity = true ∧ k t = .ok (r, s'))) := by
  obtain ⟨o, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨rfl, rfl⟩ := viewLsLen_run_ir' h1
  rw [lsLen_spec hus] at h2
  rcases ls with _ | ⟨l, _ | ⟨l2, rest⟩⟩
  · simp only [List.length_nil] at h2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
    exact ⟨_, GS_ir'.refl hok, Or.inl ⟨rfl, rfl⟩⟩
  · simp only [List.length_cons, List.length_nil, Nat.zero_add] at h2
    · obtain ⟨o, s₂, h3, h4⟩ := AM.bind_ok h2
      obtain ⟨g1, ho⟩ := topName_run_ir' hok h3
      obtain ⟨t, s₃, h5, h6⟩ := AM.bind_ok h4
      obtain ⟨g2, ht⟩ := topName_run_ir' g1.ok h5
      have g12 := g1.trans g2
      have hn' := decodeN_ext g12.ext hn
      by_cases hc : (n == o || n == t) = true
      · rw [ite_eq_left hc] at h6
        obtain ⟨b, s₄, h7, h8⟩ := AM.bind_ok h6
        obtain ⟨g3, hb⟩ := annIdent_run_ir' g12.ok (IFEnvOK.mono_ir' hE g12) hn' h7
        have hnm : nm = .str .anonymous s1 ∨ nm = .str .anonymous s2 := by
          rcases Bool.or_eq_true_iff.mp hc with e | e
          · exact Or.inl (nidx_eq_of_beq e hn' (decodeN_ext g2.ext ho))
          · exact Or.inr (nidx_eq_of_beq e hn' ht)
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at h8
          obtain ⟨rfl, rfl⟩ := AM.pure_ok h8
          exact ⟨_, g12.trans g3, Or.inl ⟨rfl, rfl⟩⟩
        · simp only [↓reduceIte] at h8
          exact ⟨_, g12.trans g3, Or.inr ⟨⟨l, rfl⟩, hnm, hb rfl, h8⟩⟩
      · rw [ite_eq_right hc] at h6
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h6
        exact ⟨_, g12, Or.inl ⟨rfl, rfl⟩⟩
  · simp only [List.length_cons] at h2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
    exact ⟨_, GS_ir'.refl hok, Or.inl ⟨rfl, rfl⟩⟩

theorem annHead_run {s s' : σ} {n : Handle} {nm : ConLeche.Name} {us : Handle}
    {ls : List Level} {arity : Nat} {s1 s2 : String} {K : Prop}
    {k : AM σ Bool} {r : Bool}
    (hok : CheckOK Pf env fe s) (hE : IFEnvOK E feR s)
    (hn : Store.decodeN (IndCtx.store s) n = some nm) (hus : Store.decodeLs (IndCtx.store s) us = some ls)
    (hk : ∀ {t t' : σ} {b : Bool}, CheckOK Pf env fe t → IFEnvOK E feR t →
      Store.Ext (IndCtx.store s) (IndCtx.store t) → k t = .ok (b, t') → CoreStep Pf env fe t t' ∧ (b = true → K))
    (hrun : (do
      match ← viewLsLen us with
      | some 1 => do
        let o ← topName s1
        let t ← topName s2
        if n == o || n == t then
          if ← annIdent feR n arity then k else pure false
        else pure false
      | some _ => pure false
      | none => failDanglingLs) s = .ok (r, s')) :
    CoreStep Pf env fe s s' ∧ (r = true → (∃ l, ls = [l]) ∧
      (nm = .str .anonymous s1 ∨ nm = .str .anonymous s2) ∧
      ConLeche.annIdent E.find? nm arity = true ∧ K) := by
  obtain ⟨t, g, hor⟩ := annHead_gen_ir' hok.state hE hn hus hrun
  rcases hor with ⟨rfl, rfl⟩ | ⟨hl, hnm, hid, hkt⟩
  · exact ⟨g.toCore hok, fun hr => nomatch hr⟩
  · obtain ⟨c2, hK⟩ := hk (g.check hok) (IFEnvOK.mono_ir' hE g) g.ext hkt
    exact ⟨(g.toCore hok).trans c2, fun hr => ⟨hl, hnm, hid, hK hr⟩⟩

private theorem annEq_app2_ir' (find? : ConLeche.Name → Option ConstantInfo) (a : Expr)
    (n : ConLeche.Name) (l : Level) (b x : Expr) :
    ConLeche.annEq find? a (.app (.app (.const n [l]) b) x) =
      (a.lvlEq (.app (.app (.const n [l]) b) x) ||
        ((n == optParamName || n == autoParamName) && ConLeche.annIdent find? n 2 &&
          ConLeche.annEq find? a b)) := by
  rw [ConLeche.annEq.eq_def]

private theorem annEq_app1_ir' (find? : ConLeche.Name → Option ConstantInfo) (a : Expr)
    (n : ConLeche.Name) (l : Level) (x : Expr) :
    ConLeche.annEq find? a (.app (.const n [l]) x) =
      (a.lvlEq (.app (.const n [l]) x) ||
        ((n == outParamName || n == semiOutParamName) && ConLeche.annIdent find? n 1 &&
          ConLeche.annEq find? a x)) := by
  rw [ConLeche.annEq.eq_def]

private theorem annEq_run_ir' : ∀ (fuel : Nat) {s s' : σ} {a c : Handle} {aP cP : Expr} {r : Bool},
    StateOK s → IFEnvOK E feR s → Store.decodeE (IndCtx.store s) a = some aP →
    Store.decodeE (IndCtx.store s) c = some cP →
    Ind.annEq feR fuel a c s = .ok (r, s') →
    GS_ir' s s' ∧ (r = true → ConLeche.annEq E.find? aP cP = true)
  | 0, s, s', a, c, aP, cP, r, hok, hE, ha, hc, hrun => by
    simp only [Ind.annEq] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | fuel + 1, s, s', a, c, aP, cP, r, hok, hE, ha, hc, hrun => by
    simp only [Ind.annEq] at hrun
    obtain ⟨b, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨P₀, env₀, fe₀, hk₀, -⟩ := hE.kok
    obtain ⟨g₀, rfl⟩ := lvlEq_run_ir' coreWalkFuel hk₀ ha hc h1
    suffices H : GS_ir' s₁ s' ∧ (r = true → ConLeche.annEq E.find? aP cP = true) from
      ⟨g₀.trans H.1, H.2⟩
    replace hE := IFEnvOK.mono_ir' hE g₀
    replace ha := decodeE_ext g₀.ext ha
    replace hc := decodeE_ext g₀.ext hc
    replace hok := g₀.ok
    have hwf := hok.wf
    clear h1 hk₀ g₀
    cases hl : aP.lvlEq cP
    · simp only [hl, Bool.false_eq_true, ↓reduceIte] at h2
      rw [tagOf_bind_ir' hwf hc] at h2
      cases cP
      case app fP xP =>
        simp only [exprTag, beq_self_eq_true, ↓reduceIte] at h2
        obtain ⟨o, s₂, h3, h4⟩ := AM.bind_ok h2
        obtain ⟨rfl, f, x, rfl, hf, hx⟩ := viewApp_dec_ir' hc h3
        simp only at h4
        rw [tagOf_bind_ir' hwf hf] at h4
        cases fP
        case app gP a2P =>
          simp only [exprTag, beq_self_eq_true, ↓reduceIte] at h4
          obtain ⟨o2, s₃, h5, h6⟩ := AM.bind_ok h4
          obtain ⟨rfl, g, a2, rfl, hg, ha2⟩ := viewApp_dec_ir' hf h5
          simp only at h6
          rw [tagOf_bind_ir' hwf hg] at h6
          cases gP
          case const N usP =>
            simp only [exprTag, beq_self_eq_true, ↓reduceIte] at h6
            obtain ⟨o3, s₄, h7, h8⟩ := AM.bind_ok h6
            obtain ⟨rfl, n, us, rfl, hn, hus⟩ := viewConst_dec_ir' hg h7
            simp only at h8
            obtain ⟨t, g1, hor⟩ := annHead_gen_ir' hok hE hn hus h8
            rcases hor with ⟨rfl, rfl⟩ | ⟨⟨l, rfl⟩, hnm, hid, hk⟩
            · exact ⟨g1, fun hr => nomatch hr⟩
            · obtain ⟨g2, hrec⟩ := annEq_run_ir' fuel g1.ok (IFEnvOK.mono_ir' hE g1)
                (decodeE_ext g1.ext ha) (decodeE_ext g1.ext ha2) hk
              refine ⟨g1.trans g2, fun hr => ?_⟩
              rw [annEq_app2_ir', hl, hid, hrec hr]
              rcases hnm with rfl | rfl <;> simp [optParamName, autoParamName]
          all_goals
            simp only [exprTag] at h6
            obtain ⟨rfl, rfl⟩ := AM.pure_ok h6
            exact ⟨GS_ir'.refl hok, fun hr => nomatch hr⟩
        case const N usP =>
          simp (config := { decide := true }) only [exprTag, ↓reduceIte] at h4
          rw [tagOf_bind_ir' hwf hf] at h4
          simp only [exprTag, beq_self_eq_true, ↓reduceIte] at h4
          obtain ⟨o2, s₃, h5, h6⟩ := AM.bind_ok h4
          obtain ⟨rfl, n, us, rfl, hn, hus⟩ := viewConst_dec_ir' hf h5
          simp only at h6
          obtain ⟨t, g1, hor⟩ := annHead_gen_ir' hok hE hn hus h6
          rcases hor with ⟨rfl, rfl⟩ | ⟨⟨l, rfl⟩, hnm, hid, hk⟩
          · exact ⟨g1, fun hr => nomatch hr⟩
          · obtain ⟨g2, hrec⟩ := annEq_run_ir' fuel g1.ok (IFEnvOK.mono_ir' hE g1)
              (decodeE_ext g1.ext ha) (decodeE_ext g1.ext hx) hk
            refine ⟨g1.trans g2, fun hr => ?_⟩
            rw [annEq_app1_ir', hl, hid, hrec hr]
            rcases hnm with rfl | rfl <;> simp [outParamName, semiOutParamName]
        all_goals
          simp (config := { decide := true }) only [exprTag, ↓reduceIte] at h4
          rw [tagOf_bind_ir' hwf hf] at h4
          obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
          exact ⟨GS_ir'.refl hok, fun hr => nomatch hr⟩
      all_goals
        simp only [exprTag] at h2
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
        exact ⟨GS_ir'.refl hok, fun hr => nomatch hr⟩
    · simp only [hl, ↓reduceIte] at h2
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      exact ⟨GS_ir'.refl hok, fun _ => annEq_of_lvlEq _ hl⟩

theorem annEq_run : ∀ (fuel : Nat) {s s' : σ} {a c : Handle} {aP cP : Expr} {r : Bool},
    CheckOK Pf env fe s → IFEnvOK E feR s → Store.decodeE (IndCtx.store s) a = some aP →
    Store.decodeE (IndCtx.store s) c = some cP →
    Ind.annEq feR fuel a c s = .ok (r, s') →
    CoreStep Pf env fe s s' ∧ (r = true → ConLeche.annEq E.find? aP cP = true) := by
  intro fuel s s' a c aP cP r hok hE ha hc hrun
  obtain ⟨g, h⟩ := annEq_run_ir' fuel hok.state hE ha hc hrun
  exact ⟨g.toCore hok, h⟩

private theorem listAnnEq_run_ir' : ∀ (as bs : List Handle) (asP bsP : List Expr) {s s' : σ}
    {r : Bool}, StateOK s → IFEnvOK E feR s →
    denoteEList (IndCtx.store s) as = some asP →
    denoteEList (IndCtx.store s) bs = some bsP →
    Ind.listAnnEq feR as bs s = .ok (r, s') →
    GS_ir' s s' ∧ (r = true → ConLeche.listRel (ConLeche.annEq E.find?) asP bsP = true)
  | [], [], asP, bsP, s, s', r, hok, _, ha, hb, hrun => by
    simp only [denoteEList, Option.some.injEq] at ha hb; subst ha; subst hb
    simp only [Ind.listAnnEq] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨GS_ir'.refl hok, fun _ => rfl⟩
  | [], b :: bs, asP, bsP, s, s', r, hok, _, ha, hb, hrun => by
    simp only [Ind.listAnnEq] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨GS_ir'.refl hok, fun hr => nomatch hr⟩
  | a :: as, [], asP, bsP, s, s', r, hok, _, ha, hb, hrun => by
    simp only [Ind.listAnnEq] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨GS_ir'.refl hok, fun hr => nomatch hr⟩
  | a :: as, b :: bs, asP, bsP, s, s', r, hok, hE, ha, hb, hrun => by
    obtain ⟨x, xs, rfl, hx, hxs⟩ := denoteEList_inv_ir' ha
    obtain ⟨y, ys, rfl, hy, hys⟩ := denoteEList_inv_ir' hb
    simp only [Ind.listAnnEq] at hrun
    obtain ⟨c, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨g1, hc⟩ := annEq_run_ir' coreWalkFuel hok hE hx hy h1
    cases c
    · simp only [Bool.false_eq_true, ↓reduceIte] at h2
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      exact ⟨g1, fun hr => nomatch hr⟩
    · simp only [↓reduceIte] at h2
      obtain ⟨g2, h⟩ := listAnnEq_run_ir' as bs xs ys g1.ok (IFEnvOK.mono_ir' hE g1)
        (denoteEList_ext_ir' g1.ext hxs) (denoteEList_ext_ir' g1.ext hys) h2
      refine ⟨g1.trans g2, fun hr => ?_⟩
      simp only [ConLeche.listRel, hc rfl, h hr, Bool.and_self]

theorem listAnnEq_run : ∀ (as bs : List Handle) (asP bsP : List Expr) {s s' : σ}
    {r : Bool}, CheckOK Pf env fe s → IFEnvOK E feR s →
    denoteEList (IndCtx.store s) as = some asP →
    denoteEList (IndCtx.store s) bs = some bsP →
    Ind.listAnnEq feR as bs s = .ok (r, s') →
    CoreStep Pf env fe s s' ∧ (r = true → ConLeche.listRel (ConLeche.annEq E.find?) asP bsP = true) := by
  intro as bs asP bsP s s' r hok hE ha hb hrun
  obtain ⟨g, h⟩ := listAnnEq_run_ir' as bs asP bsP hok.state hE ha hb hrun
  exact ⟨g.toCore hok, h⟩

private theorem paramsAnnEq_run_ir' {s s' : σ} {cnP : Nat} {cv : CValH} {cvP : ConstantVal}
    {pd : List Handle} {pdP : List Expr} {r : Bool}
    (hok : StateOK s) (hE : IFEnvOK E feR s)
    (hcv : Store.decCV (IndCtx.store s) cv = some cvP)
    (hpd : denoteEList (IndCtx.store s) pd = some pdP)
    (hrun : Ind.paramsAnnEq feR cnP cv pd s = .ok (r, s')) :
    GS_ir' s s' ∧ (r = true → ∃ rdP rest, cvP.type.stripPis cnP = some (rdP, rest) ∧
      ConLeche.listRel (ConLeche.annEq E.find?) rdP pdP = true) := by
  obtain ⟨-, -, hty⟩ := decCV_parts_ir' hcv
  unfold Ind.paramsAnnEq at hrun
  obtain ⟨o, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨rfl, ho⟩ := stripPis_run_ir' cnP hok hty h1
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
    exact ⟨GS_ir'.refl hok, fun hr => nomatch hr⟩
  | some q =>
    obtain ⟨rd, e⟩ := q
    obtain ⟨rdP, eP, hx, hrd, -⟩ := denoteOpen_some_ir' ho
    simp only at h2
    obtain ⟨g, h⟩ := listAnnEq_run_ir' rd pd rdP pdP hok hE hrd hpd h2
    exact ⟨g, fun hr => ⟨rdP, eP, hx, h hr⟩⟩

theorem paramsAnnEq_run {s s' : σ} {cnP : Nat} {cv : CValH} {cvP : ConstantVal}
    {pd : List Handle} {pdP : List Expr} {r : Bool}
    (hok : CheckOK Pf env fe s) (hE : IFEnvOK E feR s)
    (hcv : Store.decCV (IndCtx.store s) cv = some cvP)
    (hpd : denoteEList (IndCtx.store s) pd = some pdP)
    (hrun : Ind.paramsAnnEq feR cnP cv pd s = .ok (r, s')) :
    CoreStep Pf env fe s s' ∧ (r = true → ∃ rdP rest, cvP.type.stripPis cnP = some (rdP, rest) ∧
      ConLeche.listRel (ConLeche.annEq E.find?) rdP pdP = true) := by
  obtain ⟨g, h⟩ := paramsAnnEq_run_ir' hok.state hE hcv hpd hrun
  exact ⟨g.toCore hok, h⟩

end Ann

/-! ## The rule, the recursor, the block's recursors -/

private theorem beq_denoteEList_ir' {st : Store} (hwf : st.WF) :
    ∀ {as bs : List Handle} {xs ys : List Expr},
      denoteEList st as = some xs → denoteEList st bs = some ys → (as == bs) = (xs == ys)
  | [], [], xs, ys, ha, hb => by
    simp only [denoteEList, Option.some.injEq] at ha hb; subst ha; subst hb; rfl
  | [], b :: bs, xs, ys, ha, hb => by
    simp only [denoteEList, Option.some.injEq] at ha; subst ha
    obtain ⟨y, ys', rfl, -, -⟩ := denoteEList_inv_ir' hb; rfl
  | a :: as, [], xs, ys, ha, hb => by
    simp only [denoteEList, Option.some.injEq] at hb; subst hb
    obtain ⟨x, xs', rfl, -, -⟩ := denoteEList_inv_ir' ha; rfl
  | a :: as, b :: bs, xs, ys, ha, hb => by
    obtain ⟨x, xs', rfl, hx, hxs⟩ := denoteEList_inv_ir' ha
    obtain ⟨y, ys', rfl, hy, hys⟩ := denoteEList_inv_ir' hb
    simp only [List.cons_beq_cons, beq_decodeE hwf hx hy, beq_denoteEList_ir' hwf hxs hys]

private theorem beq_lshandle_ir' {st : Store} (hwf : st.WF) {a b : Handle} {x y : List Level}
    (ha : st.decodeLs a = some x) (hb : st.decodeLs b = some y) : (a == b) = (x == y) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · rintro rfl; rw [ha] at hb; exact Option.some.inj hb
  · rintro rfl; exact decodeLs_inj hwf ha hb

private theorem denoteRules_eq_mapM_ir' (st : Store) :
    ∀ rs : List RecRuleH, denoteRules st rs = rs.mapM st.decRule
  | [] => rfl
  | r :: rs => by
    simp only [denoteRules, List.mapM_cons, denoteRules_eq_mapM_ir' st rs]
    cases st.decRule r <;> cases rs.mapM st.decRule <;> rfl

section Rules

variable {E : Env} {feR : EnvV}

private theorem iotaPartsRel_run_ir' {s s' : σ} {cnP : Nat} {cv : CValH} {cvP cvjP : ConstantVal}
    {rl : RecRuleH} {rlP : RecRule} {p' p : IIotaParts} {p'P pP : IotaParts}
    {pd : List Handle} {pdP : List Expr} {rest : Expr} {r : Bool}
    (hok : StateOK s) (hE : IFEnvOK E feR s)
    (hcv : Store.decCV (IndCtx.store s) cv = some cvP)
    (hfire : Store.decFire (IndCtx.store s) rl.fire = some rlP.fire)
    (hp' : PartsRel (IndCtx.store s) p' p'P) (hp : PartsRel (IndCtx.store s) p pP)
    (hpdP : (cvjP.type.instantiateLevelParams cvjP.levelParams
      (rlP.ctorLevels cvjP.levelParams)).stripPis cnP = some (pdP, rest))
    (hpd : denoteEList (IndCtx.store s) pd = some pdP)
    (hrun : Ind.iotaPartsRel feR cnP cv rl p' p pd s = .ok (r, s')) :
    GS_ir' s s' ∧
      (r = true → ConLeche.iotaPartsRel E.find? cvjP cnP cvP rlP p'P pP = true) := by
  have hwf := hok.wf
  obtain ⟨f1, i1, u1, q1⟩ := hp'
  obtain ⟨f2, i2, u2, q2⟩ := hp
  unfold Ind.iotaPartsRel at hrun
  by_cases c1 : (p'.idx == p.idx) = true
  · rw [ite_eq_left c1] at hrun
    by_cases c2 : (p'.us == p.us) = true
    · rw [ite_eq_left c2] at hrun
      by_cases c3 : (p'.params == p.params) = true
      · rw [ite_eq_left c3] at hrun
        have e1 : (p'P.idx == pP.idx) = true := by rw [← beq_denoteEList_ir' hwf i1 i2]; exact c1
        have e2 : (p'P.us == pP.us) = true := by rw [← beq_lshandle_ir' hwf u1 u2]; exact c2
        have e3 : (p'P.params == pP.params) = true := by
          rw [← beq_denoteEList_ir' hwf q1 q2]; exact c3
        obtain ⟨b, s₁, h1, h2⟩ := AM.bind_ok hrun
        obtain ⟨P₀, env₀, fe₀, hk₀, -⟩ := hE.kok
        obtain ⟨g₀, rfl⟩ := listLvlEq_run_ir' _ _ _ _ hk₀ f1 f2 h1
        suffices H : GS_ir' s₁ s' ∧
            (r = true → ConLeche.iotaPartsRel E.find? cvjP cnP cvP rlP p'P pP = true) from
          ⟨g₀.trans H.1, H.2⟩
        replace hok := g₀.ok
        replace hE := IFEnvOK.mono_ir' hE g₀
        replace hcv := decCV_ext g₀.ext hcv
        replace hpd := denoteEList_ext_ir' g₀.ext hpd
        replace f1 := denoteEList_ext_ir' g₀.ext f1
        replace f2 := denoteEList_ext_ir' g₀.ext f2
        clear h1 hk₀ g₀
        cases hl : ConLeche.listRel Expr.lvlEq p'P.fieldDoms pP.fieldDoms
        · simp only [hl, Bool.false_eq_true, ↓reduceIte] at h2
          cases hf : rl.fire
          case plain =>
            rw [hf] at h2 hfire
            simp only [Store.decFire, Option.some.injEq] at hfire
            simp only at h2
            obtain ⟨b2, s₂, h3, h4⟩ := AM.bind_ok h2
            obtain ⟨g1, hpa⟩ := paramsAnnEq_run_ir' hok hE hcv hpd h3
            cases b2
            · simp only [Bool.false_eq_true, ↓reduceIte] at h4
              obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
              exact ⟨g1, fun hr => nomatch hr⟩
            · simp only [↓reduceIte] at h4
              obtain ⟨g2, hla⟩ := listAnnEq_run_ir' _ _ _ _ g1.ok (IFEnvOK.mono_ir' hE g1)
                (denoteEList_ext_ir' g1.ext f1) (denoteEList_ext_ir' g1.ext f2) h4
              refine ⟨g1.trans g2, fun hr => ?_⟩
              obtain ⟨rdP, rest', hrd, hrel⟩ := hpa rfl
              have hpae : ConLeche.paramsAnnEq E.find? cvjP cnP cvP rlP = true := by
                simp only [ConLeche.paramsAnnEq, hrd, hpdP, hrel]
              simp [ConLeche.iotaPartsRel, e1, e2, e3, hl, ← hfire, hpae, hla hr]
          all_goals
            rw [hf] at h2
            obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
            exact ⟨GS_ir'.refl hok, fun hr => nomatch hr⟩
        · simp only [hl, ↓reduceIte] at h2
          obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
          refine ⟨GS_ir'.refl hok, fun _ => ?_⟩
          simp [ConLeche.iotaPartsRel, e1, e2, e3, hl]
      · rw [ite_eq_right c3] at hrun
        obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
        exact ⟨GS_ir'.refl hok, fun hr => nomatch hr⟩
    · rw [ite_eq_right c2] at hrun
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
      exact ⟨GS_ir'.refl hok, fun hr => nomatch hr⟩
  · rw [ite_eq_right c1] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨GS_ir'.refl hok, fun hr => nomatch hr⟩

theorem iotaPartsRel_run {s s' : σ} {cnP : Nat} {cv : CValH} {cvP cvjP : ConstantVal}
    {rl : RecRuleH} {rlP : RecRule} {p' p : IIotaParts} {p'P pP : IotaParts}
    {pd : List Handle} {pdP : List Expr} {rest : Expr} {r : Bool}
    (hok : CheckOK Pf env fe s) (hE : IFEnvOK E feR s)
    (hcv : Store.decCV (IndCtx.store s) cv = some cvP)
    (hfire : Store.decFire (IndCtx.store s) rl.fire = some rlP.fire)
    (hp' : PartsRel (IndCtx.store s) p' p'P) (hp : PartsRel (IndCtx.store s) p pP)
    (hpdP : (cvjP.type.instantiateLevelParams cvjP.levelParams
      (rlP.ctorLevels cvjP.levelParams)).stripPis cnP = some (pdP, rest))
    (hpd : denoteEList (IndCtx.store s) pd = some pdP)
    (hrun : Ind.iotaPartsRel feR cnP cv rl p' p pd s = .ok (r, s')) :
    CoreStep Pf env fe s s' ∧
      (r = true → ConLeche.iotaPartsRel E.find? cvjP cnP cvP rlP p'P pP = true) := by
  obtain ⟨g, h⟩ := iotaPartsRel_run_ir' hok.state hE hcv hfire hp' hp hpdP hpd hrun
  exact ⟨g.toCore hok, h⟩

private theorem ruleReads_run_ir' {s s' : σ} {cv : CValH} {cvP : ConstantVal}
    {rr : Option IotaRec} {mI rP i : Nat} {rl : RecRuleH} {rlP : RecRule} {r : Bool}
    (hok : StateOK s) (hE : IFEnvOK E feR s)
    (hcv : Store.decCV (IndCtx.store s) cv = some cvP)
    (hrr : ∀ r0, rr = some r0 → ∃ x, iotaRecP cvP mI rP = some x ∧ RecRel (IndCtx.store s) r0 x)
    (hrl : Store.decRule (IndCtx.store s) rl = some rlP)
    (hrun : Ind.ruleReads feR cv rr mI rP i rl s = .ok (r, s')) :
    GS_ir' s s' ∧ (r = true → ConLeche.ruleReadsB E.find? cvP mI rP i rlP = true) := by
  obtain ⟨hctor, hfire, -, hnf⟩ := decRule_parts_ir' hrl
  unfold Ind.ruleReads at hrun
  cases rr with
  | none =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨GS_ir'.refl hok, fun hr => nomatch hr⟩
  | some r0 =>
    obtain ⟨x, hx, hrel⟩ := hrr r0 rfl
    simp only at hrun
    obtain ⟨o, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨g1, hpo⟩ := iotaPartsOfAt_run_ir' hok hrel h1
    cases o with
    | none =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      exact ⟨g1, fun hr => nomatch hr⟩
    | some p' =>
      obtain ⟨p'P, hp'P, hp'rel⟩ := hpo p' rfl
      simp only at h2
      obtain ⟨o2, s₂, h3, h4⟩ := AM.bind_ok h2
      obtain ⟨hs, ho2⟩ := find?_run_ir' h3
      subst hs
      have hE1 := IFEnvOK.mono_ir' hE g1
      cases o2 with
      | none =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
        exact ⟨g1, fun hr => nomatch hr⟩
      | some c =>
        obtain ⟨C, hC, hfind⟩ := findV_find_ir' hE1.view (decodeN_ext g1.ext hctor) ho2.symm
        cases c
        case ctorInfo v nP nF T =>
          simp only [Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at hC
          obtain ⟨CV, hCV, TN, hT, rfl⟩ := hC
          simp only at h4
          obtain ⟨o3, s₃, h5, h6⟩ := AM.bind_ok h4
          obtain ⟨g2, hpa⟩ := iotaPartsAt_run_ir' g1.ok hCV (decRule_ext g1.ext hrl) h5
          cases o3 with
          | none =>
            obtain ⟨rfl, rfl⟩ := AM.pure_ok h6
            exact ⟨g1.trans g2, fun hr => nomatch hr⟩
          | some q =>
            obtain ⟨p, pd⟩ := q
            obtain ⟨pP, pdP, rest, hpP, hprel, hpdP, hpd⟩ := hpa p pd rfl
            simp only at h6
            have g12 := g1.trans g2
            obtain ⟨g3, hrel3⟩ := iotaPartsRel_run_ir' g12.ok (IFEnvOK.mono_ir' hE g12)
              (decCV_ext g12.ext hcv) (decFire_ext g12.ext hfire) (PartsRel.mono g2.ext hp'rel)
              hprel hpdP hpd h6
            refine ⟨g12.trans g3, fun hr => ?_⟩
            have hof : ConLeche.iotaPartsOf cvP mI rP i rlP = some p'P := by
              rw [iotaPartsOf_eq, hx, Option.bind_some, ← hnf]; exact hp'P
            simp only [ConLeche.ruleReadsB, hof, hfind, hpP]
            exact hrel3 hr
        all_goals
          obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
          exact ⟨g1, fun hr => nomatch hr⟩

theorem ruleReads_run {s s' : σ} {cv : CValH} {cvP : ConstantVal}
    {rr : Option IotaRec} {mI rP i : Nat} {rl : RecRuleH} {rlP : RecRule} {r : Bool}
    (hok : CheckOK Pf env fe s) (hE : IFEnvOK E feR s)
    (hcv : Store.decCV (IndCtx.store s) cv = some cvP)
    (hrr : ∀ r0, rr = some r0 → ∃ x, iotaRecP cvP mI rP = some x ∧ RecRel (IndCtx.store s) r0 x)
    (hrl : Store.decRule (IndCtx.store s) rl = some rlP)
    (hrun : Ind.ruleReads feR cv rr mI rP i rl s = .ok (r, s')) :
    CoreStep Pf env fe s s' ∧ (r = true → ConLeche.ruleReadsB E.find? cvP mI rP i rlP = true) := by
  obtain ⟨g, h⟩ := ruleReads_run_ir' hok.state hE hcv hrr hrl hrun
  exact ⟨g.toCore hok, h⟩

private theorem rulesRead_run_ir' {cv : CValH} {cvP : ConstantVal} {rr : Option IotaRec}
    {mI rP : Nat} : ∀ (rules : List RecRuleH) (rulesP : List RecRule) (i : Nat)
    {s s' : σ} {r : Bool}, StateOK s → IFEnvOK E feR s →
    Store.decCV (IndCtx.store s) cv = some cvP →
    (∀ r0, rr = some r0 → ∃ x, iotaRecP cvP mI rP = some x ∧ RecRel (IndCtx.store s) r0 x) →
    denoteRules (IndCtx.store s) rules = some rulesP →
    Ind.rulesRead feR cv rr mI rP rules i s = .ok (r, s') →
    GS_ir' s s' ∧
      (r = true → ∀ y ∈ rulesP.zipIdx i, ConLeche.ruleReadsB E.find? cvP mI rP y.2 y.1 = true)
  | [], rulesP, i, s, s', r, hok, _, _, _, hrs, hrun => by
    simp only [denoteRules, Option.some.injEq] at hrs; subst hrs
    simp only [Ind.rulesRead] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨GS_ir'.refl hok, fun _ y hy => by simp at hy⟩
  | rl :: rest, rulesP, i, s, s', r, hok, hE, hcv, hrr, hrs, hrun => by
    simp only [denoteRules] at hrs
    cases h1 : (IndCtx.store s).decRule rl with
    | none => rw [h1] at hrs; simp at hrs
    | some R =>
      cases h2 : denoteRules (IndCtx.store s) rest with
      | none => rw [h1, h2] at hrs; simp at hrs
      | some Rs =>
        rw [h1, h2] at hrs
        obtain rfl := (Option.some.inj hrs).symm
        simp only [Ind.rulesRead] at hrun
        obtain ⟨b, s₁, k1, k2⟩ := AM.bind_ok hrun
        obtain ⟨g1, hb⟩ := ruleReads_run_ir' hok hE hcv hrr h1 k1
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at k2
          obtain ⟨rfl, rfl⟩ := AM.pure_ok k2
          exact ⟨g1, fun hr => nomatch hr⟩
        · simp only [↓reduceIte] at k2
          have hrr1 : ∀ r0, rr = some r0 →
              ∃ x, iotaRecP cvP mI rP = some x ∧ RecRel (IndCtx.store s₁) r0 x := by
            intro r0 h
            obtain ⟨x, hx, hr⟩ := hrr r0 h
            exact ⟨x, hx, RecRel.mono g1.ext hr⟩
          obtain ⟨g2, hrest⟩ := rulesRead_run_ir' rest Rs (i + 1) g1.ok (IFEnvOK.mono_ir' hE g1)
            (decCV_ext g1.ext hcv) hrr1 (denoteRules_ext_ir' g1.ext h2) k2
          refine ⟨g1.trans g2, fun hr y hy => ?_⟩
          simp only [List.zipIdx_cons, List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact hb rfl
          · exact hrest hr y hy

theorem rulesRead_run {cv : CValH} {cvP : ConstantVal} {rr : Option IotaRec}
    {mI rP : Nat} : ∀ (rules : List RecRuleH) (rulesP : List RecRule) (i : Nat)
    {s s' : σ} {r : Bool}, CheckOK Pf env fe s → IFEnvOK E feR s →
    Store.decCV (IndCtx.store s) cv = some cvP →
    (∀ r0, rr = some r0 → ∃ x, iotaRecP cvP mI rP = some x ∧ RecRel (IndCtx.store s) r0 x) →
    denoteRules (IndCtx.store s) rules = some rulesP →
    Ind.rulesRead feR cv rr mI rP rules i s = .ok (r, s') →
    CoreStep Pf env fe s s' ∧
      (r = true → ∀ y ∈ rulesP.zipIdx i, ConLeche.ruleReadsB E.find? cvP mI rP y.2 y.1 = true) := by
  intro rules rulesP i s s' r hok hE hcv hrr hrs hrun
  obtain ⟨g, h⟩ := rulesRead_run_ir' rules rulesP i hok.state hE hcv hrr hrs hrun
  exact ⟨g.toCore hok, h⟩

theorem forM_ok {α ε : Type} (g : α → Except ε Unit) :
    ∀ (l : List α), (∀ x ∈ l, g x = .ok ()) → l.forM g = .ok () := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro h
    change (g x >>= fun _ => xs.forM g) = _
    rw [h x (by simp)]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem denoteCI_not_rec {st : Store} {ci : CInfoH} {c : ConstantInfo}
    (h : Store.decCI st ci = some c)
    (hne : ∀ v mI rP k rs, ci ≠ .recInfo v mI rP k rs) :
    ∀ v mI rP k rs, c ≠ .recInfo v mI rP k rs := by
  intro v mI rP k rs hc
  subst hc
  cases ci
  case recInfo v' mI' rP' k' rs' => exact hne v' mI' rP' k' rs' rfl
  all_goals
    simp [Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff] at h

private theorem recReads_run_ir' {s s' : σ} {ci : CInfoH} {cP : ConstantInfo} {r : Bool}
    (hok : StateOK s) (hE : IFEnvOK E feR s)
    (hd : Store.decCI (IndCtx.store s) ci = some cP)
    (hrun : Ind.recReads feR ci s = .ok (r, s')) :
    GS_ir' s s' ∧ (r = true → ConLeche.recReadsOk E.find? cP = .ok ()) := by
  unfold Ind.recReads at hrun
  cases ci
  case recInfo v mI rP k rs =>
    simp only [Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hd
    obtain ⟨CV, hCV, RS, hRS, rfl⟩ := hd
    simp only at hrun
    obtain ⟨rr, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨g1, hrr⟩ := iotaRecOf_run_ir' hok hCV h1
    have hRS' : denoteRules (IndCtx.store s) rs = some RS := by
      rw [denoteRules_eq_mapM_ir']; exact hRS
    obtain ⟨g2, hrules⟩ := rulesRead_run_ir' rs RS 0 g1.ok (IFEnvOK.mono_ir' hE g1)
      (decCV_ext g1.ext hCV) hrr (denoteRules_ext_ir' g1.ext hRS') h2
    refine ⟨g1.trans g2, fun hr => ?_⟩
    simp only [ConLeche.recReadsOk]
    apply forM_ok
    intro y hy
    obtain ⟨rl, i⟩ := y
    have h3 := hrules hr (rl, i) hy
    simp only at h3 ⊢
    rw [h3]
    rfl
  all_goals
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    refine ⟨GS_ir'.refl hok, fun _ => ?_⟩
    have hnr := denoteCI_not_rec hd (by intro v mI rP k rs h; cases h)
    cases cP <;> first | rfl | exact absurd rfl (hnr _ _ _ _ _)

theorem recReads_run {s s' : σ} {ci : CInfoH} {cP : ConstantInfo} {r : Bool}
    (hok : CheckOK Pf env fe s) (hE : IFEnvOK E feR s)
    (hd : Store.decCI (IndCtx.store s) ci = some cP)
    (hrun : Ind.recReads feR ci s = .ok (r, s')) :
    CoreStep Pf env fe s s' ∧ (r = true → ConLeche.recReadsOk E.find? cP = .ok ()) := by
  obtain ⟨g, h⟩ := recReads_run_ir' hok.state hE hd hrun
  exact ⟨g.toCore hok, h⟩

private theorem recsRead_run_ir' {E : Env} {feR : EnvV} :
    ∀ (recs : List CInfoH) (rs : List ConstantInfo) {s s' : σ} {b : Bool},
    StateOK s → IFEnvOK E feR s → denoteCIList (IndCtx.store s) recs = some rs →
    recsRead feR recs s = .ok (b, s') →
    GS_ir' s s' ∧ (b = true → rs.forM (recReadsOk E.find?) = .ok ())
  | [], rs, s, s', b, hok, _, hd, hrun => by
    simp only [denoteCIList, Option.some.injEq] at hd; subst hd
    simp only [Ind.recsRead] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨GS_ir'.refl hok, fun _ => rfl⟩
  | ci :: rest, rs, s, s', b, hok, hE, hd, hrun => by
    simp only [denoteCIList] at hd
    cases h1 : (IndCtx.store s).decCI ci with
    | none => rw [h1] at hd; simp at hd
    | some C =>
      cases h2 : denoteCIList (IndCtx.store s) rest with
      | none => rw [h1, h2] at hd; simp at hd
      | some Cs =>
        rw [h1, h2] at hd
        obtain rfl := (Option.some.inj hd).symm
        simp only [Ind.recsRead] at hrun
        obtain ⟨b1, s₁, k1, k2⟩ := AM.bind_ok hrun
        obtain ⟨g1, hb1⟩ := recReads_run_ir' hok hE h1 k1
        cases b1
        · simp only [Bool.false_eq_true, ↓reduceIte] at k2
          obtain ⟨rfl, rfl⟩ := AM.pure_ok k2
          exact ⟨g1, fun hr => nomatch hr⟩
        · simp only [↓reduceIte] at k2
          obtain ⟨g2, hrest⟩ := recsRead_run_ir' rest Cs g1.ok (IFEnvOK.mono_ir' hE g1)
            (denoteCIList_ext_ir' g1.ext h2) k2
          refine ⟨g1.trans g2, fun hb => ?_⟩
          change (recReadsOk E.find? C >>= fun _ => Cs.forM (recReadsOk E.find?)) = _
          rw [hb1 rfl]
          exact hrest hb

end Rules

/-! ## The recursors' walk -/

theorem recsRead_bridge {env E : Env} {fe feR : EnvV} {s s' : σ}
    {recs : List CInfoH} {rs : List ConstantInfo} {b : Bool}
    (hok : CheckOK Pf env fe s) (hE : IFEnvOK E feR s)
    (hd : denoteCIList (IndCtx.store s) recs = some rs)
    (hrun : recsRead feR recs s = .ok (b, s')) :
    CheckOK Pf env fe s' ∧ Store.Ext (IndCtx.store s) (IndCtx.store s') ∧
      (b = true → rs.forM (recReadsOk E.find?) = .ok ()) := by
  obtain ⟨g, h⟩ := recsRead_run_ir' recs rs hok.state hE hd hrun
  exact ⟨g.check hok, g.ext, h⟩

/-! ## The block -/

end ConLecheX86.Link.Ind
