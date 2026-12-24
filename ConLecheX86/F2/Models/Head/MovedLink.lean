module

public import ConLecheX86.M3k.MovedOpen
public import ConLecheX86.M3k.CtxSwitch
public import ConLecheX86.M3k.MemoAside
public import ConLecheX86.M3a.CloseLink
public import ConLecheX86.M3a.RMLink
public import ConLecheX86.M3a.ScopeLink
public import ConLecheX86.M3b.BindersLemmas
public import ConLecheX86.F2.Models.Moved

@[expose] public section

namespace ConLecheX86.Link.Moved

open ConLeche ConLeche.Expr ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Names

variable {P env : Env} {fe : EnvV}

/-! ## What the walk says -/

def IsX (st : Store) (x : Handle) : Prop := ∃ i T, st.viewE? x = some (.fvar i T) ∧ mqName ≤ i ∧ st.hasFV T = false

/-- What the walk says of the term `n` (with nothing open) of the node it was sent to: every variable is a named one with a closed type and not `y`; one whose number is `mqName` or more is `x'`;
`x'` is what it was sent with or a variable of the term. -/
structure Walked (st : Store) (y x x' : Handle) (n : Expr) : Prop where
  leaf : ∀ l ∈ n.fvarLeaves, l.2.hasFvar = false ∧ ∃ v, 0 < v ∧ v ≠ y ∧ l.1 = 2 ^ 29 + 2 * v
  keep : x ≠ 0 → x' = x
  found : x' ≠ x → IsX st x' ∧ ∃ l ∈ n.fvarLeaves, l.1 = 2 ^ 29 + 2 * x'

theorem Walked.none (st : Store) (y x : Handle) {n : Expr} (h : n.fvarLeaves = []) : Walked st y x x n :=
  ⟨fun l hl => by rw [h] at hl; exact absurd hl List.not_mem_nil, fun _ => rfl, fun h => absurd rfl h⟩

theorem Walked.two {st : Store} {y x x₁ x₂ : Handle} {n n₁ n₂ : Expr} (hn : n.fvarLeaves = n₁.fvarLeaves ++ n₂.fvarLeaves) (h₁ : Walked st y x x₁ n₁) (h₂ : Walked st y x₁ x₂ n₂) :
    Walked st y x x₂ n where
  leaf := fun l hl => by
    rw [hn] at hl
    rcases List.mem_append.mp hl with hl | hl
    · exact h₁.leaf l hl
    · exact h₂.leaf l hl
  keep := fun hx => by
    have h3 := h₁.keep hx
    rw [h₂.keep (by rw [h3]; exact hx), h3]
  found := fun hx => by
    by_cases h3 : x₂ = x₁
    · subst h3
      obtain ⟨h4, l, hl, h5⟩ := h₁.found hx
      exact ⟨h4, l, by rw [hn]; exact List.mem_append_left _ hl, h5⟩
    · obtain ⟨h4, l, hl, h5⟩ := h₂.found h3
      exact ⟨h4, l, by rw [hn]; exact List.mem_append_right _ hl, h5⟩

theorem walked_swap {st : Store} {y x x' : Handle} {n n' : Expr} (hs : ∀ l, l ∈ n.fvarLeaves ↔ l ∈ n'.fvarLeaves) (h : Walked st y x x' n) : Walked st y x x' n' :=
  ⟨fun l hl => h.leaf l ((hs l).mpr hl), h.keep, fun hx => let ⟨h1, l, hl, h2⟩ := h.found hx; ⟨h1, l, (hs l).mp hl, h2⟩⟩

theorem mqWalk_ok {st : Store} (hwf : st.WF) (y : Handle) : ∀ (f : Nat) (e x : Handle) (k : Nat) {n : Expr}, (st.withCtx []).decodeE e = some n → (st.mqWalk y f e x k).ok = true →
    Walked st y x (st.mqWalk y f e x k).x n := by
  intro f
  induction f with
  | zero => intro e x k n _ h; exact nomatch h
  | succ f ih =>
    intro e x k n hn hok
    have hwf' : (st.withCtx []).WF := wf_withCtx hwf []
    unfold Store.mqWalk at hok ⊢
    by_cases hf : st.hasFV e = false
    · rw [ite_eq_left hf]
      have h1 : n.hasFvar = false := by rw [← hasFV_spec hwf' hn]; exact hf
      exact Walked.none st y x (fvarLeaves_eq_nil_of_not_hasFvar h1)
    · rw [ite_eq_right hf] at hok ⊢
      cases k with
      | zero => exact nomatch hok
      | succ k =>
        dsimp only at hok ⊢
        cases hv : st.viewE? e with
        | none => rw [hv] at hok; exact nomatch hok
        | some w =>
          rw [hv] at hok
          cases w with
          | app g a =>
            rw [decodeE_of_view hwf' (show (st.withCtx []).viewE? e = _ from hv)] at hn
            obtain ⟨u, w, hu, hw, rfl⟩ := opt2_eq_some.mp hn
            dsimp only at hok ⊢
            by_cases h1 : (st.mqWalk y f a x k).ok = true
            · rw [ite_eq_left h1] at hok ⊢
              exact walked_swap (n := .app w u) (fun l => by simp only [fvarLeaves, List.mem_append]; exact Or.comm) (Walked.two (by rw [fvarLeaves]) (ih a x k hw h1) (ih g _ _ hu hok))
            · rw [ite_eq_right h1] at hok; exact absurd hok h1
          | lam g a =>
            rw [decodeE_of_view hwf' (show (st.withCtx []).viewE? e = _ from hv)] at hn
            obtain ⟨u, w, hu, hw, rfl⟩ := opt2_eq_some.mp hn
            dsimp only at hok ⊢
            by_cases h1 : (st.mqWalk y f g x k).ok = true
            · rw [ite_eq_left h1] at hok ⊢
              exact Walked.two (by rw [fvarLeaves]) (ih g x k hu h1) (ih a _ _ hw hok)
            · rw [ite_eq_right h1] at hok; exact absurd hok h1
          | forallE g a =>
            rw [decodeE_of_view hwf' (show (st.withCtx []).viewE? e = _ from hv)] at hn
            obtain ⟨u, w, hu, hw, rfl⟩ := opt2_eq_some.mp hn
            dsimp only at hok ⊢
            by_cases h1 : (st.mqWalk y f g x k).ok = true
            · rw [ite_eq_left h1] at hok ⊢
              exact Walked.two (by rw [fvarLeaves]) (ih g x k hu h1) (ih a _ _ hw hok)
            · rw [ite_eq_right h1] at hok; exact absurd hok h1
          | letE g v a =>
            rw [decodeE_of_view hwf' (show (st.withCtx []).viewE? e = _ from hv)] at hn
            obtain ⟨u, z, w, hu, hz, hw, rfl⟩ := opt3_eq_some.mp hn
            dsimp only at hok ⊢
            by_cases h1 : (st.mqWalk y f g x k).ok = true
            · rw [ite_eq_left h1] at hok ⊢
              by_cases h2 : (st.mqWalk y f v (st.mqWalk y f g x k).x (st.mqWalk y f g x k).left).ok = true
              · rw [ite_eq_left h2] at hok ⊢
                exact Walked.two (n₁ := .app u z) (by simp only [fvarLeaves]) (Walked.two (by rw [fvarLeaves]) (ih g x k hu h1) (ih v _ _ hz h2)) (ih a _ _ hw hok)
              · rw [ite_eq_right h2] at hok; exact absurd hok h2
            · rw [ite_eq_right h1] at hok; exact absurd hok h1
          | proj sn i b =>
            rw [decodeE_of_view hwf' (show (st.withCtx []).viewE? e = _ from hv)] at hn
            obtain ⟨u, w, -, hw, rfl⟩ := opt2_eq_some.mp hn
            dsimp only at hok ⊢
            exact walked_swap (n := w) (fun l => by simp only [fvarLeaves]) (ih b x k hw hok)
          | fvar i t =>
            rw [decodeE_of_view hwf' (show (st.withCtx []).viewE? e = _ from hv)] at hn
            obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hn
            dsimp only at hok ⊢
            by_cases h1 : e = y ∨ st.hasFV t = true ∨ i < nameBase
            · rw [ite_eq_left h1] at hok; exact nomatch hok
            · rw [ite_eq_right h1] at hok ⊢
              obtain ⟨hy, h2⟩ := not_or.mp h1
              obtain ⟨ht, hi⟩ := not_or.mp h2
              have ht' : st.hasFV t = false := Bool.eq_false_iff.mpr ht
              have hc : u.hasFvar = false := by rw [← hasFV_spec hwf' hu]; exact ht'
              have he0 : 0 < e := pos_of_viewE hwf hv
              have hi9 : ¬ i < 2 ^ 29 := fun h => hi (Nat.lt_of_lt_of_le h (by decide))
              have hnum : numIn (st.withCtx []).ctx e i = 2 ^ 29 + 2 * e := by
                show numIn [] e i = _
                simp only [numIn, hi9, ite_false, List.idxOf?_nil, List.length_nil, Nat.zero_add]
              have hleaf : ∀ l ∈ (Expr.fvar (numIn (st.withCtx []).ctx e i) u).fvarLeaves, l.2.hasFvar = false ∧ ∃ v, 0 < v ∧ v ≠ y ∧ l.1 = 2 ^ 29 + 2 * v := by
                intro l hl
                rw [fvarLeaves, fvarLeaves_eq_nil_of_not_hasFvar hc, List.mem_singleton] at hl
                subst hl
                exact ⟨hc, e, he0, hy, hnum⟩
              by_cases h3 : i < mqName
              · rw [ite_eq_left h3]
                exact ⟨hleaf, fun _ => rfl, fun h => absurd rfl h⟩
              · rw [ite_eq_right h3] at hok ⊢
                by_cases h4 : x = 0 ∨ x = e
                · rw [ite_eq_left h4]
                  refine ⟨hleaf, fun hx => (h4.resolve_left hx).symm, fun _ => ⟨⟨i, t, hv, Nat.not_lt.mp h3, ht'⟩, (numIn (st.withCtx []).ctx e i, u), ?_, hnum⟩⟩
                  rw [fvarLeaves]; exact List.mem_cons_self
                · rw [ite_eq_right h4] at hok; exact nomatch hok
          | bvar _ => exact nomatch hok
          | sort _ => exact nomatch hok
          | const _ _ => exact nomatch hok
          | natLit _ => exact nomatch hok
          | strLit _ => exact nomatch hok

theorem Walked.beside {st : Store} {y x x' h : Handle} {n : Expr} (hn : (st.withCtx []).decodeE h = some n) (h1 : Walked st y x x' n) : Beside st y h :=
  ⟨fun m hm => by rw [hn] at hm; cases hm; exact h1.leaf⟩

/-- **What a look at both sides says.** -/
theorem mqLook_ok {st : Store} (hwf : st.WF) {y a b : Handle} {k : Nat} {na nb : Expr} (ha : (st.withCtx []).decodeE a = some na) (hb : (st.withCtx []).decodeE b = some nb)
    (hok : (st.mqLook y a b k).ok = true) :
    Beside st y a ∧ Beside st y b ∧ ((st.mqLook y a b k).x ≠ 0 → IsX st (st.mqLook y a b k).x ∧
      ((∃ l ∈ na.fvarLeaves, l.1 = 2 ^ 29 + 2 * (st.mqLook y a b k).x) ∨ ∃ l ∈ nb.fvarLeaves, l.1 = 2 ^ 29 + 2 * (st.mqLook y a b k).x)) := by
  unfold Store.mqLook at hok ⊢
  dsimp only at hok ⊢
  by_cases h1 : (st.mqWalk y (a + 1) a 0 k).ok = true
  · rw [ite_eq_left h1] at hok ⊢
    have w1 := mqWalk_ok hwf y _ a 0 k ha h1
    have w2 := mqWalk_ok hwf y _ b _ _ hb hok
    refine ⟨w1.beside ha, w2.beside hb, fun hx => ?_⟩
    by_cases h2 : (st.mqWalk y (b + 1) b (st.mqWalk y (a + 1) a 0 k).x (st.mqWalk y (a + 1) a 0 k).left).x = (st.mqWalk y (a + 1) a 0 k).x
    · rw [h2] at hx ⊢
      obtain ⟨h3, h4⟩ := w1.found hx
      exact ⟨h3, .inl h4⟩
    · obtain ⟨h3, h4⟩ := w2.found h2
      exact ⟨h3, .inr h4⟩
  · rw [ite_eq_right h1] at hok; exact absurd hok h1

/-! ## Names given -/

/-- **A name given stands at one place.** -/
theorem name_once {st : Store} {l : List Handle} (hO : OpenedOK st l) {p q : Nat} {v : Handle} (hp : l[p]? = some v) (hq : l[q]? = some v) (h0 : v ≠ 0) : p = q := by
  obtain ⟨T, h1⟩ := hO.entry p v hp h0
  obtain ⟨T', h2⟩ := hO.entry q v hq h0
  rw [h1] at h2
  simp only [Option.some.injEq, NodeE.fvar.injEq] at h2
  obtain ⟨h2, rfl⟩ := h2
  rcases Nat.lt_trichotomy p q with h | h | h
  · have := nameCount_lt h hp (varTy_of_view h1); omega
  · exact h
  · have := nameCount_lt h hq (varTy_of_view h1); omega

/-- **The first variable of `x`'s type**: number 0, at a smaller place. -/
theorem mqFirst_ok {s : RState} (hwf : s.store.WF) (hO : OpenedOK s.store s.opened) {x : Handle} (hx : IsX s.store x) {p q : Nat} {x' : Handle} (hf : s.mqFirst x = some (p, q, x')) :
    ∃ i T, s.store.viewE? x = some (.fvar i T) ∧ s.store.hasFV T = false ∧ i ≠ nameBase ∧ s.opened[p]? = some x ∧ s.opened[q]? = some x' ∧ x' ≠ 0 ∧
      s.store.viewE? x' = some (.fvar nameBase T) ∧ q < p := by
  obtain ⟨i, T, vx, hi, hT⟩ := hx
  have hne : i ≠ nameBase := by unfold mqName at hi; omega
  unfold RState.mqFirst at hf
  rw [varTy_of_view vx] at hf
  cases hp : s.opened.idxOf? x with
  | none => rw [hp] at hf; exact nomatch hf
  | some p' =>
    rw [hp] at hf
    dsimp only at hf
    cases hq : s.opened.findIdx? (fun v => decide (s.store.varTy v = some T)) with
    | none => rw [hq] at hf; exact nomatch hf
    | some q' =>
      rw [hq] at hf
      simp only [Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl, hx'⟩ := hf
      have hp' : s.opened[p']? = some x := by
        obtain ⟨hlt, h1, -⟩ := List.idxOf?_eq_some_iff.mp hp
        rw [List.getElem?_eq_getElem hlt]; exact congrArg some (by simpa using h1)
      obtain ⟨hlt, h1, h2⟩ := List.findIdx?_eq_some_iff_getElem.mp hq
      have hq' : s.opened[q']? = some x' := by rw [← hx', List.getElem?_eq_getElem hlt]; rfl
      have hT' : s.store.varTy x' = some T := by
        have : s.opened[q'] = x' := by rw [List.getElem?_eq_getElem hlt] at hq'; exact Option.some.inj hq'
        rw [← this]; exact of_decide_eq_true h1
      obtain ⟨j, vj⟩ : ∃ j, s.store.viewE? x' = some (.fvar j T) := by
        unfold Store.varTy at hT'
        split at hT'
        · rename_i j T1 hv
          cases hT'
          exact ⟨j, hv⟩
        · exact nomatch hT'
      have h0' : x' ≠ 0 := Nat.ne_of_gt (pos_of_viewE hwf vj)
      obtain ⟨T1, h3⟩ := hO.entry q' x' hq' h0'
      rw [vj] at h3
      simp only [Option.some.injEq, NodeE.fvar.injEq] at h3
      obtain ⟨h3, rfl⟩ := h3
      have h4 : nameCount s.store s.opened q' T = 0 := by
        unfold nameCount
        rw [List.countP_eq_zero]
        intro v hv
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
        rw [List.length_take] at hk
        rw [List.getElem_take]
        simpa using h2 k (by omega)
      rw [h4, Nat.add_zero] at h3
      subst h3
      exact ⟨i, T, vx, hT, hne, hp', hq', h0', vj, first_below hO hp' vx hne hq' h0' vj⟩

def SameHm (s s' : RState) : Prop := ∃ g : HmSt, s' = { s with hm := g } ∧ g.mask = s.hm.mask ∧ g.ask = s.hm.ask ∧ g.rk = s.hm.rk

theorem SameHm.refl (s : RState) : SameHm s s := ⟨s.hm, rfl, rfl, rfl, rfl⟩

theorem SameHm.trans {a b c : RState} (h : SameHm a b) (h' : SameHm b c) : SameHm a c := by
  obtain ⟨g, rfl, h1, h2, h3⟩ := h
  obtain ⟨g', rfl, h4, h5, h6⟩ := h'
  exact ⟨g', rfl, h4.trans h1, h5.trans h2, h6.trans h3⟩

theorem SameHm.ok {s s' : RState} (h : SameHm s s') (hs : KOKL P env fe s) : KOKL P env fe s' ∧ s'.store = s.store ∧ s'.opened = s.opened := by
  obtain ⟨g, rfl, h1, h2, h3⟩ := h
  exact ⟨hs.hm g h1 h2 h3, rfl, rfl⟩

theorem same_place {p : BitVec 32} {s s' : RState} {u : Unit} (h : mqSetPlace p s = .ok (u, s')) : SameHm s s' := by cases h; exact ⟨_, rfl, rfl, rfl, rfl⟩
theorem same_gate {g : BitVec 64} {s s' : RState} {u : Unit} (h : mqSetGate g s = .ok (u, s')) : SameHm s s' := by cases h; exact ⟨_, rfl, rfl, rfl, rfl⟩
theorem same_cred {c : BitVec 64} {s s' : RState} {u : Unit} (h : mqSetCred c s = .ok (u, s')) : SameHm s s' := by cases h; exact ⟨_, rfl, rfl, rfl, rfl⟩
theorem same_shut {s s' : RState} {u : Unit} (h : mqShutH s = .ok (u, s')) : SameHm s s' := by cases h; exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem mqMove_ok {d : Nat} {a b : Handle} {s s' : RState} {r : Option MqAsk} (h : mqMoveH d a b s = .ok (r, s')) :
    SameHm s s' ∧ ∀ m, r = some m → s.store.lbr a = 0 ∧ s.store.lbr b = 0 ∧ d ≤ 2 ^ 29 ∧ m.x ≠ 0 ∧ s.mqFirst m.x = some (m.p, m.q, m.x') ∧
      ∃ k, (s.store.mqLook 0 a b k).ok = true ∧ (s.store.mqLook 0 a b k).x = m.x ∧ (s.store.mqLook m.x' a b k).ok = true := by
  unfold mqMoveH at h
  obtain ⟨s0, s1, h1, h⟩ := RM.bind_ok.mp h
  cases h1
  split at h
  · obtain ⟨u, s2, h2, h⟩ := RM.bind_ok.mp h
    obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp h
    exact ⟨same_place h2, fun m hm => nomatch hm⟩
  · split at h
    · obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp h
      exact ⟨.refl _, fun m hm => nomatch hm⟩
    · dsimp only at h
      obtain ⟨u, s2, h2, h⟩ := RM.bind_ok.mp h
      have e2 := same_cred h2
      split at h
      · obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp h
        exact ⟨e2, fun m hm => nomatch hm⟩
      · rename_i hg
        obtain ⟨u, s3, h3, h⟩ := RM.bind_ok.mp h
        have e3 := e2.trans (same_cred h3)
        split at h
        · obtain ⟨u, s4, h4, h⟩ := RM.bind_ok.mp h
          obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp h
          exact ⟨e3.trans (same_shut h4), fun m hm => nomatch hm⟩
        · rename_i hl
          split at h
          · obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp h
            exact ⟨e3, fun m hm => nomatch hm⟩
          · rename_i hx
            cases hf : s.mqFirst (s.store.mqLook 0 a b (min (s.hm.w.mqCred + BitVec.ofNat 64 mqNodes).toNat mqMost)).x with
            | none =>
              rw [hf] at h
              obtain ⟨u, s4, h4, h⟩ := RM.bind_ok.mp h
              obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp h
              exact ⟨e3.trans (same_shut h4), fun m hm => nomatch hm⟩
            | some w =>
              obtain ⟨p, q, x'⟩ := w
              rw [hf] at h
              dsimp only at h
              split at h
              · obtain ⟨u, s4, h4, h⟩ := RM.bind_ok.mp h
                obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp h
                exact ⟨e3.trans (same_shut h4), fun m hm => nomatch hm⟩
              · rename_i hl2
                obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp h
                refine ⟨e3, fun m hm => ?_⟩
                cases hm
                simp only [not_or, Decidable.not_not] at hg
                exact ⟨hg.2.2.1, hg.2.2.2.1, Nat.not_lt.mp hg.2.2.2.2, hx, hf, _, by simpa using hl, rfl, by simpa using hl2⟩

/-! ## The answer -/

/-- A variable of a side stands where the names given have it. -/
theorem mq_open_of_leaf {st : Store} {G O : List Handle} (hwf : st.WF) (hO : OpenedOK st O) (hG : CtxOK (st.withCtx G) O) {h x p : Handle} {n E : Expr} {d : Nat} (hn : (st.withCtx []).decodeE h = some n)
    (hd : (st.withCtx G).decodeE h = some E) (hw : WScoped d E) (hdl : d ≤ 2 ^ 29) (h0 : 0 < x) (hl : ∃ l ∈ n.fvarLeaves, l.1 = 2 ^ 29 + 2 * x) (hp : O[p]? = some x) :
    G.idxOf? x = some p ∧ p < d ∧ p < G.length ∧ E.hasFvar = true := by
  obtain ⟨l, hl, hl1⟩ := hl
  rw [decodeE_ren hwf, hn] at hd
  obtain rfl := Option.some.inj hd
  have hm : renLeaf (phi G) l ∈ (ren (phi G) n).fvarLeaves := by rw [fvarLeaves_ren]; exact List.mem_map_of_mem hl
  have hlt := (WScoped_leaves _ hw _ hm).1
  have e : l.1 = numIn [] x (2 ^ 29) := by rw [hl1]; simp only [numIn, Nat.lt_irrefl, ite_false, List.idxOf?_nil, List.length_nil, Nat.zero_add]
  have e1 : (renLeaf (phi G) l).1 = numIn G x (2 ^ 29) := by show phi G l.1 = _; rw [e, phi_numIn _ h0]
  rw [e1] at hlt
  have hfv : (ren (phi G) n).hasFvar = true := by
    cases hc : (ren (phi G) n).hasFvar with
    | true => rfl
    | false => rw [fvarLeaves_eq_nil_of_not_hasFvar hc] at hm; exact absurd hm List.not_mem_nil
  rcases numIn_named G x (i := 2 ^ 29) (Nat.lt_irrefl _) with ⟨k, h1, h2, h3, h4, -⟩ | h2
  · rw [h2] at hlt
    have h5 : G[k]? = some x := by
      rw [List.getElem?_eq_getElem h3, Option.getD_some] at h4
      rw [List.getElem?_eq_getElem h3, h4]
    have h6 := (hG.entry k x h5 (Nat.ne_of_gt h0)).2
    obtain rfl := name_once hO hp h6 (Nat.ne_of_gt h0)
    exact ⟨h1, hlt, h3, hfv⟩
  · rw [h2] at hlt; omega

theorem setCtx_ok {G : List Handle} {s s' : RState} {u : Unit} (h : setCtx G s = .ok (u, s')) : s' = { s with store := s.store.withCtx G } := by cases h; rfl

private theorem get_eq {s s' r : RState} (h : (get : RM RState) s = .ok (r, s')) : r = s ∧ s' = s := by
  have h2 : (Except.ok (s, s) : Except _ (RState × RState)) = .ok (r, s') := h
  injection h2 with h2
  injection h2 with h3 h4
  exact ⟨h3.symm, h4.symm⟩

/-- `x` out and `x'` in. -/
theorem mqPut_ok {s₀ : RState} {p q : Nat} {x x' e : Handle} {E Ty : Expr} (hs : KOKL P env fe s₀) (hN : Nest s₀.store [x] p) (he : s₀.store.decodeE e = some E)
    (hx' : s₀.store.decodeE x' = some (.fvar q Ty)) : Runs P env fe s₀ (mqPutH p x x' e) (fun st r => st.decodeE r = some ((E.abstract1 p).instantiate1 (.fvar q Ty))) := by
  intro r s' h
  unfold mqPutH at h
  obtain ⟨c, s1, h1, h⟩ := RM.bind_ok.mp h
  obtain ⟨k1, e1, d1⟩ := closeH_runs hs hN he c s1 h1
  rw [show ([x] : List Handle).length = 1 from rfl, abstractRange_one] at d1
  obtain ⟨k2, e2, d2⟩ := inst1H_runs k1 d1 (decodeE_ext e1 hx') r s' h
  exact ⟨k2, e1.trans e2, d2⟩

/-- **What a try hands on**: the two new sides, read where `x'` stands open, ask con-leche the question itself; the state's own context is as before. -/
theorem moved_sides (henv : EnvWF env) {s₀ s₁ s₂ : RState} {d : Nat} {a b : H} {A B : Expr} {m : MqAsk} {n : H × H} (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE a = some A)
    (hb : s₀.store.decodeE b = some B) (hwa : WScoped d A) (hwb : WScoped d B) (h1 : mqMoveH d a b s₀ = .ok (some m, s₁)) (h2 : withSet m.q m.x' (mqSidesH m a b) s₁ = .ok (n, s₂)) :
    KOKL P env fe s₂ ∧ s₀.store.Ext s₂.store ∧ ∃ G A' B', (s₂.store.withCtx G).decodeE n.1 = some A' ∧ (s₂.store.withCtx G).decodeE n.2 = some B' ∧ WScoped d A' ∧ WScoped d B' ∧
      ∀ e, isDefEqCore .verified e env d A' B' = isDefEqCore .verified e env d A B := by
  obtain ⟨hsame, hm⟩ := mqMove_ok h1
  obtain ⟨hs1, est, eop⟩ := hsame.ok hs
  obtain ⟨hla, hlb, hd29, hx0, hfst, j, hl1, hlx, hl2⟩ := hm m rfl
  obtain ⟨na, hna, -⟩ := decodeE_names hs.wf (G := s₀.store.ctx) ha
  obtain ⟨nb, hnb, -⟩ := decodeE_names hs.wf (G := s₀.store.ctx) hb
  obtain ⟨-, -, hX⟩ := mqLook_ok hs.wf hna hnb hl1
  rw [hlx] at hX
  obtain ⟨hIsX, hocc⟩ := hX hx0
  obtain ⟨ba, bb, -⟩ := mqLook_ok hs.wf hna hnb hl2
  obtain ⟨i, T, vx, hT, hi, hp, hq, hx0', vx', hqp⟩ := mqFirst_ok hs.wf hs.opened hIsX hfst
  have hG : CtxOK (s₀.store.withCtx s₀.store.ctx) s₀.opened := hs.names
  have hx1 : 0 < m.x := Nat.pos_of_ne_zero hx0
  have hopen : s₀.store.ctx.idxOf? m.x = some m.p ∧ m.p < d ∧ m.p < s₀.store.ctx.length  := by
    rcases hocc with h | h
    · obtain ⟨h1, h2, h3, -⟩ := mq_open_of_leaf hs.wf hs.opened hG hna ha hwa hd29 hx1 h hp
      exact ⟨h1, h2, h3⟩
    · obtain ⟨h1, h2, h3, -⟩ := mq_open_of_leaf hs.wf hs.opened hG hnb hb hwb hd29 hx1 h hp
      exact ⟨h1, h2, h3⟩
  obtain ⟨hidx, hpd, hpl⟩ := hopen
  have hp16 : m.p < 65536 := by
    obtain ⟨hlt, h3, -⟩ := List.idxOf?_eq_some_iff.mp hidx
    exact (hs.names.entry m.p m.x (by rw [List.getElem?_eq_getElem hlt]; exact congrArg some (by simpa using h3)) hx0).1
  have hq16 : m.q < 65536 := Nat.lt_trans hqp hp16
  have hql : m.q < s₀.store.ctx.length := Nat.lt_trans hqp hpl
  obtain ⟨Ty, hTy⟩ : ∃ Ty, s₀.store.decodeE T = some Ty := by
    have h3 := decodeE_isSome_of_view hs.wf vx
    rw [decodeE.eq_def, vx] at h3
    dsimp only at h3
    split at h3
    · rw [Option.isSome_map] at h3; exact Option.isSome_iff_exists.mp h3
    · exact nomatch h3
  have hTc : Ty.hasFvar = false := by rw [← hasFV_spec hs.wf hTy]; exact hT
  have bnd : ∀ {h : Handle} {E : Expr}, s₀.store.decodeE h = some E → s₀.store.lbr h = 0 → E.looseBVarsBounded 0 = true := by
    intro h E hE h0
    rw [← ConLecheX86.Link.lbb_cut hs.wf hE (by rw [h0]; decide)]
    exact decide_eq_true (Nat.le_of_eq h0)
  have hq1 := fun e => moved_question (eager := e) henv hs.wf hG hq hq16 ba bb ha hb hidx vx hTy hTc hqp hpd hwa hwb (bnd ha hla) (bnd hb hlb)
  unfold withSet at h2
  obtain ⟨s2, s3, h3, r1⟩ := RM.bind_ok.mp h2
  obtain ⟨rfl, rfl⟩ := get_eq h3
  obtain ⟨u, s4, h4, r2⟩ := RM.bind_ok.mp r1
  have e4 := setCtx_ok h4
  rw [est] at e4
  have hG' := ctxOK_set hG hq hq16
  have k4 : KOKL P env fe s4 := by
    rw [e4]
    have h5 := hs1.withCtx (G := s₀.store.ctx.set m.q m.x') henv (by rw [est, eop]; exact hG')
    rw [est] at h5
    exact h5
  have st4 : s4.store = s₀.store.withCtx (s₀.store.ctx.set m.q m.x') := by rw [e4]
  have da : s4.store.decodeE a = some A := by rw [st4, decode_set hs.wf hG hq ba]; exact ha
  have db : s4.store.decodeE b = some B := by rw [st4, decode_set hs.wf hG hq bb]; exact hb
  have dx' : s4.store.decodeE m.x' = some (.fvar m.q Ty) := by rw [st4]; exact decode_first hs.wf hs.opened hG hq hql hx0' vx' hTy hTc
  have hxx : m.x ≠ m.x' := by
    intro h; rw [h] at vx; rw [vx] at vx'; cases vx'; exact hi rfl
  have hN : Nest s4.store [m.x] m.p := by
    rw [st4]
    constructor
    · intro l v hl _
      cases l with
      | zero =>
        cases hl
        refine ⟨by show (s₀.store.ctx.set m.q m.x').idxOf? m.x = _; rw [idxOf_set hG hq hx1 hxx]; exact hidx, hx0, i, T, vx, ?_⟩
        obtain ⟨i', T', vx2, hi', -⟩ := hIsX
        rw [vx] at vx2; cases vx2
        exact Nat.le_trans (by decide) hi'
      | succ l => simp at hl
    · intro l v hl hf
      cases l with
      | zero => omega
      | succ l => simp at hl
  obtain ⟨v, s5, h5, r3⟩ := RM.bind_ok.mp r2
  obtain ⟨u, s6, h6, r4⟩ := RM.bind_ok.mp r3
  obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp r4
  have e6 := setCtx_ok h6
  unfold mqSidesH at h5
  obtain ⟨a', t1, g1, k1q⟩ := RM.bind_ok.mp h5
  obtain ⟨m1, x1, da'⟩ := mqPut_ok k4 hN da dx' a' t1 g1
  obtain ⟨b', t2, g2, k2q⟩ := RM.bind_ok.mp k1q
  obtain ⟨m7, x2, db'⟩ := mqPut_ok m1 (hN.ext x1) (decodeE_ext x1 db) (decodeE_ext x1 dx') b' t2 g2
  obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp k2q
  have hx7 : s4.store.Ext s5.store := x1.trans x2
  have hctx : s5.store.ctx = s₀.store.ctx.set m.q m.x' := by rw [hx7.ctx, st4]; rfl
  have hback : CtxOK (s5.store.withCtx s₀.store.ctx) s5.opened := by
    constructor
    · intro l z hl hz
      have hl' : s₀.store.ctx[l]? = some z := hl
      refine m7.names.entry l z ?_ hz
      rw [hctx, List.getElem?_set]
      split
      · rename_i e
        subst e
        rcases getD_of_ctx hG hq with h7 | h7
        · rw [hl', Option.getD_some] at h7; exact absurd h7 hz
        · rw [← h7]; exact hl'
      · exact hl'
    · exact hs.names.len
  have hst : s₂.store.withCtx (s₀.store.ctx.set m.q m.x') = s5.store := by rw [e6, ← hctx]; rfl
  refine ⟨by rw [e6, est]; exact m7.withCtx henv hback, ?_, s₀.store.ctx.set m.q m.x', _, _, by rw [hst]; exact decodeE_ext x2 da', by rw [hst]; exact db', (hq1 true).1, (hq1 true).2.1, fun e => (hq1 e).2.2⟩
  rw [e6, est]
  rw [st4] at hx7
  exact ⟨hx7.nodes, hx7.top, hx7.cap, rfl⟩

theorem movedH_core (henv : EnvWF env) {eager : Bool} {s₀ : RState} {d : Nat} {a b : H} {A B : Expr} {rest : RM Bool} (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE a = some A)
    (hb : s₀.store.decodeE b = some B) (hwa : WScoped d A) (hwb : WScoped d B)
    (hrest : ∀ s, KOKL P env fe s → s₀.store.Ext s.store → Runs P env fe s rest (fun _ v => isDefEqCore .verified eager env d A B = .ok v)) :
    Runs P env fe s₀ (movedH fe eager d a b rest) (fun _ v => isDefEqCore .verified eager env d A B = .ok v) := by
  intro r s' h
  unfold movedH at h
  obtain ⟨s, s1, h0, h'⟩ := RM.bind_ok.mp h
  clear h
  obtain ⟨rfl, rfl⟩ := get_eq h0
  clear h0
  split at h'
  · exact hrest _ hs (Store.Ext.refl _) r s' h'
  obtain ⟨o, s1, h1, r1⟩ := RM.bind_ok.mp h'
  cases o with
  | none =>
    obtain ⟨k1, est, -⟩ := (mqMove_ok h1).1.ok hs
    obtain ⟨k2, x2, q2⟩ := hrest s1 k1 (by rw [est]; exact Store.Ext.refl _) r s' r1
    exact ⟨k2, by rw [est] at x2; exact x2, q2⟩
  | some m =>
    obtain ⟨n, s2, h2, r2⟩ := RM.bind_ok.mp r1
    obtain ⟨k2, x2, G, A', B', da, db, wa, wb, heq⟩ := moved_sides henv hs ha hb hwa hwb h1 h2
    have hr : Runs P env fe s2 (mqRestH rest) (fun _ v => isDefEqCore .verified eager env d A B = .ok v) := by
      intro v t ht
      unfold mqRestH at ht
      obtain ⟨u, t1, g1, r3⟩ := RM.bind_ok.mp ht
      obtain ⟨w1, y1, -⟩ := (same_gate g1).ok k2
      obtain ⟨v', t2, g2, r4⟩ := RM.bind_ok.mp r3
      obtain ⟨w2, y2, q2⟩ := hrest t1 w1 (by rw [y1]; exact x2) v' t2 g2
      obtain ⟨u, t3, g3, r5⟩ := RM.bind_ok.mp r4
      obtain ⟨w3, y3, -⟩ := (same_gate g3).ok w2
      obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp r5
      exact ⟨w3, by rw [y3]; rw [y1] at y2; exact y2, q2⟩
    obtain ⟨k3, x3, q3⟩ := memoB_at henv k2 da db wa wb (fun v t ht => by rw [heq]; exact hr v t ht) r s' r2
    exact ⟨k3, x2.trans x3, by rw [← heq]; exact q3⟩

theorem movedBody_spec (henv : EnvWF env) {eager : Bool} {body : Nat → H → H → RM Bool} (hbody : BodySpecV P env fe body (isDefEqCore .verified eager env)) :
    BodySpecV P env fe (fun d a b => movedH fe eager d a b (body d a b)) (isDefEqCore .verified eager env) := by
  intro s₀ d a b A B hs ha hb hwa hwb
  exact triple_iff_run.mpr (movedH_core henv hs ha hb hwa hwb fun s ks x => triple_iff_run.mp (hbody s d a b A B ks (decodeE_ext x ha) (decodeE_ext x hb) hwa hwb))

end ConLecheX86.Link.Moved
