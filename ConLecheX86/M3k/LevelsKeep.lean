-- Follows con-agua (https://github.com/leanprover/con-agua, commit 1dece27ea7fc; Apache License 2.0: LICENSES/con-agua-LICENSE) in part.
module

public import ConLecheX86.M3k.Levels

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model

variable {P env : Env} {fe : EnvV}

/-- **A run that leaves the phase tables alone**: every successful run keeps `loc`, `lgen` and the pair table. Irreducible, so that the
walk below (`kl_tac`) never opens it as a function type. -/
@[irreducible] def KeepsL {α : Type} (c : RM α) : Prop :=
  ∀ s r s', c s = .ok (r, s') → s'.loc = s.loc ∧ s'.lgen = s.lgen ∧ s'.pairTab = s.pairTab

namespace KeepsL

theorem run {α : Type} {c : RM α} (hc : KeepsL c) {s s' : RState} {r : α} (h : c s = .ok (r, s')) :
    s'.loc = s.loc ∧ s'.lgen = s.lgen ∧ s'.pairTab = s.pairTab := by
  unfold KeepsL at hc
  exact hc s r s' h

theorem pure' {α : Type} (a : α) : KeepsL (pure a : RM α) := by
  unfold KeepsL
  intro s r s' h
  have e : (pure a : RM α) s = .ok (a, s) := rfl
  rw [e] at h
  cases h
  exact ⟨rfl, rfl, rfl⟩

theorem throw' {α : Type} (e : Stop) : KeepsL (throw e : RM α) := by
  unfold KeepsL
  intro s r s' h
  have e' : (throw e : RM α) s = .error e := rfl
  rw [e'] at h
  cases h

theorem get' : KeepsL (get : RM RState) := by
  unfold KeepsL
  intro s r s' h
  have e : (get : RM RState) s = .ok (s, s) := rfl
  rw [e] at h
  cases h
  exact ⟨rfl, rfl, rfl⟩

theorem bind' {α β : Type} {x : RM α} {f : α → RM β} (hx : KeepsL x) (hf : ∀ a, KeepsL (f a)) :
    KeepsL (x >>= f) := by
  unfold KeepsL
  intro s r s' h
  change StateT.bind x f s = _ at h
  simp only [StateT.bind] at h
  cases hx' : x s with
  | error e => rw [hx'] at h; cases h
  | ok p =>
    obtain ⟨a, s₁⟩ := p
    rw [hx'] at h
    obtain ⟨l1, g1, p1⟩ := hx.run hx'
    obtain ⟨l2, g2, p2⟩ := (hf a).run h
    exact ⟨l2.trans l1, g2.trans g1, p2.trans p1⟩

theorem modify' {f : RState → RState} (hf : ∀ s, (f s).loc = s.loc ∧ (f s).lgen = s.lgen ∧ (f s).pairTab = s.pairTab) :
    KeepsL (modify f : RM PUnit) := by
  unfold KeepsL
  intro s r s' h
  have e : (modify f : RM PUnit) s = .ok (⟨⟩, f s) := rfl
  rw [e] at h
  cases h
  exact hf s

end KeepsL

theorem internLH_keepsL (v : NodeL) : KeepsL (internLH v) := by
  unfold KeepsL
  intro s r s' h
  obtain ⟨st', -, rfl⟩ := internLH_ok h
  exact ⟨rfl, rfl, rfl⟩

/-- The walk over a `do` block: pure, throw, get, an intern, a write that leaves `loc` and `lgen`, binds,
matches and conditionals. What it leaves is a call of another level function. Every step unifies at
reducible transparency, so no definition is opened (a recursive one would be opened without end). A `match`
on the recursion's index (a constructor here) is split with an equation: the arms whose equation sets two
constructors equal are closed by `contradiction`, and `kl_eq` substitutes the one that matches. -/
local macro "kl_tac" : tactic => `(tactic| repeat' (first
  | contradiction
  | with_reducible exact KeepsL.pure' _
  | with_reducible exact KeepsL.throw' _
  | with_reducible exact KeepsL.get'
  | with_reducible exact internLH_keepsL _
  | (with_reducible refine KeepsL.modify' ?_; exact fun _ => ⟨rfl, rfl, rfl⟩)
  | with_reducible refine KeepsL.bind' ?_ fun _ => ?_
  | split
  | dsimp only))

/-- After `kl_tac`: the index equation of the matching arm (`succ l' = succ l''`), taken apart and
substituted, so that the induction hypothesis applies. -/
local macro "kl_eq" : tactic => `(tactic| all_goals (try (injections; subst_vars)))

theorem combiningLH_keepsL (la : Level) : ∀ a b, KeepsL (combiningLH la a b) := by
  induction la with
  | zero => intro a b; unfold combiningLH; kl_tac
  | param n => intro a b; unfold combiningLH; kl_tac
  | succ la' ih => intro a b; unfold combiningLH; kl_tac; kl_eq; all_goals exact ih _ _
  | max x y _ _ => intro a b; unfold combiningLH; kl_tac
  | imax x y _ _ => intro a b; unfold combiningLH; kl_tac

theorem simpCallLH_keepsL_of_walk {l : Level} {u : Handle} (hw : KeepsL (simpWalkLH l u)) :
    KeepsL (simpCallLH l u) := by
  unfold simpCallLH
  kl_tac
  all_goals exact hw

theorem simpLH_keepsL (l : Level) : ∀ u, KeepsL (simpCallLH l u) ∧ KeepsL (simpWalkLH l u) := by
  induction l with
  | zero =>
    intro u
    have hw : KeepsL (simpWalkLH .zero u) := by unfold simpWalkLH; kl_tac
    exact ⟨simpCallLH_keepsL_of_walk hw, hw⟩
  | param n =>
    intro u
    have hw : KeepsL (simpWalkLH (.param n) u) := by unfold simpWalkLH; kl_tac
    exact ⟨simpCallLH_keepsL_of_walk hw, hw⟩
  | succ l' ih =>
    intro u
    have hw : KeepsL (simpWalkLH (.succ l') u) := by
      unfold simpWalkLH; kl_tac; kl_eq; all_goals exact (ih _).2
    exact ⟨simpCallLH_keepsL_of_walk hw, hw⟩
  | max la lb iha ihb =>
    intro u
    have hw : KeepsL (simpWalkLH (.max la lb) u) := by
      unfold simpWalkLH; kl_tac; kl_eq
      all_goals first | exact (iha _).1 | exact (ihb _).1 | exact combiningLH_keepsL _ _ _
    exact ⟨simpCallLH_keepsL_of_walk hw, hw⟩
  | imax la lb iha ihb =>
    intro u
    have hw : KeepsL (simpWalkLH (.imax la lb) u) := by
      unfold simpWalkLH; kl_tac; kl_eq
      all_goals first | exact (iha _).1 | exact (ihb _).1 | exact combiningLH_keepsL _ _ _
    exact ⟨simpCallLH_keepsL_of_walk hw, hw⟩

theorem simplifyLH_keepsL (u : Handle) : KeepsL (simplifyLH u) := by
  unfold simplifyLH
  kl_tac
  all_goals exact (simpLH_keepsL _ _).1

theorem substSimpLH_keepsL (p z u : Handle) : KeepsL (substSimpLH p z u) := by
  unfold substSimpLH
  kl_tac
  all_goals exact simplifyLH_keepsL _

theorem leqCoreLH_keepsL (fuel : Nat) : ∀ l r diff, KeepsL (leqCoreLH fuel l r diff) := by
  induction fuel with
  | zero => intro l r diff; rw [leqCoreLH.eq_1]; exact KeepsL.pure' _
  | succ fuel ih =>
    have hb : ∀ q p l r diff, KeepsL (byCasesLH fuel q p l r diff) := by
      intro q p l r diff
      unfold byCasesLH
      kl_tac
      all_goals first | exact ih _ _ _ | exact substSimpLH_keepsL _ _ _
    have hi : ∀ l r vl vr diff, KeepsL (imaxRulesLH fuel l r vl vr diff) := by
      intro l r vl vr diff
      unfold imaxRulesLH
      kl_tac
      all_goals first | exact ih _ _ _ | exact hb _ _ _ _ _ | exact simplifyLH_keepsL _
    have hr : ∀ l r vl vr diff, KeepsL (restLH fuel l r vl vr diff) := by
      intro l r vl vr diff
      unfold restLH
      kl_tac
      all_goals first | exact ih _ _ _ | exact hi _ _ _ _ _
    intro l r diff
    rw [leqCoreLH.eq_2]
    kl_tac
    all_goals exact hr _ _ _ _ _

theorem leqSplitLH_keepsL (fuel : Nat) : ∀ l r, KeepsL (leqSplitLH fuel l r) := by
  induction fuel with
  | zero =>
    intro l r
    unfold leqSplitLH
    kl_tac
    all_goals exact leqCoreLH_keepsL _ _ _ _
  | succ fuel ih =>
    intro l r
    unfold leqSplitLH
    kl_tac
    kl_eq
    all_goals first | exact leqCoreLH_keepsL _ _ _ _ | exact ih _ _ | exact substSimpLH_keepsL _ _ _

theorem leqLH_keepsL (u v : Handle) : KeepsL (leqLH u v) := by
  unfold leqLH
  kl_tac
  all_goals first | exact simplifyLH_keepsL _ | exact leqSplitLH_keepsL _ _ _

theorem isEquivLH_keepsL (u v : Handle) : KeepsL (isEquivLH u v) := by
  unfold isEquivLH
  kl_tac
  all_goals first | exact simplifyLH_keepsL _ | exact leqSplitLH_keepsL _ _ _

theorem isEquivListLH_keepsL : ∀ (us vs : List Handle), KeepsL (isEquivListLH us vs)
  | [], [] => by unfold isEquivListLH; kl_tac
  | [], _ :: _ => by unfold isEquivListLH; kl_tac
  | _ :: _, [] => by unfold isEquivListLH; kl_tac
  | u :: us, v :: vs => by
    unfold isEquivListLH
    kl_tac
    all_goals first | exact isEquivLH_keepsL _ _ | exact isEquivListLH_keepsL us vs

/-! ## The `KOKL` forms -/

theorem KeepsL.frame {α : Type} {c : RM α} (hc : KeepsL c) {s s' : RState} {r : α}
    (h : KOKL P env fe s) (h' : KOK P env fe s') (hx : Store.Ext s.store s'.store)
    (hr : c s = .ok (r, s')) : KOKL P env fe s' :=
  have hl := hc.run hr
  h.frame h' hl.1 hl.2.1 hx hl.2.2

theorem KOKL.putEqv {s : RState} (h : KOKL P env fe s) {u v : Handle} {lu lv : Level} {b : Bool}
    (hu : s.store.decodeL u = some lu) (hv : s.store.decodeL v = some lv)
    (hb : Level.isEquiv lu lv = b) : KOKL P env fe (s.putEqv (u, v) b) :=
  h.frame (h.toKOK.putEqv hu hv hb) rfl rfl (Store.Ext.refl _)

theorem KOKL.putInst {s : RState} (h : KOKL P env fe s) {k : Handle} {vs : List Handle} {d : Nat}
    {r : Handle} {e : Expr} {es : List Expr} (hk : s.store.decodeE k = some e)
    (hvs : s.store.decodeList vs = some es) (hr : s.store.decodeE r = some (Expr.instantiateList e es d)) :
    KOKL P env fe { s with inst := s.inst.put (k, vs, d) r } :=
  h.frame (h.toKOK.putInst hk hvs hr) rfl rfl (Store.Ext.refl _)

theorem KOKL.putLsimp {s : RState} (h : KOKL P env fe s) {u v : Handle} {lu : Level}
    (hu : s.store.decodeL u = some lu) (hv : s.store.decodeL v = some (Level.simplify lu)) :
    KOKL P env fe { s with lsimp := s.lsimp.put u v } :=
  h.frame (h.toKOK.putLsimp hu hv) rfl rfl (Store.Ext.refl _)

theorem KOKL.putLnz {s : RState} (h : KOKL P env fe s) {u : Handle} {lu : Level} {b : Bool}
    (hu : s.store.decodeL u = some lu) (hb : b = Level.isNonZero lu) :
    KOKL P env fe { s with lnz := s.lnz.put u b } :=
  h.frame (h.toKOK.putLnz hu hb) rfl rfl (Store.Ext.refl _)

theorem simplifyLH_specL {s s' : RState} {u r : Handle} {lu : Level} (h : KOKL P env fe s)
    (hu : s.store.decodeL u = some lu) (hr : simplifyLH u s = .ok (r, s')) :
    KOKL P env fe s' ∧ Kept.Grows s.store s'.store ∧ s'.store.decodeL r = some (Level.simplify lu) := by
  obtain ⟨h', hg, hd⟩ := simplifyLH_spec h.toKOK hu hr
  exact ⟨(simplifyLH_keepsL u).frame h h' hg.ext hr, hg, hd⟩

theorem leqLH_specL {s s' : RState} {u v : Handle} {lu lv : Level} {o : Option Bool}
    (h : KOKL P env fe s) (hu : s.store.decodeL u = some lu) (hv : s.store.decodeL v = some lv)
    (hr : leqLH u v s = .ok (o, s')) :
    KOKL P env fe s' ∧ Kept.Grows s.store s'.store ∧ o = some (Level.leq lu lv) := by
  obtain ⟨h', hg, ho⟩ := leqLH_spec h.toKOK hu hv hr
  exact ⟨(leqLH_keepsL u v).frame h h' hg.ext hr, hg, ho⟩

theorem isEquivLH_specL {s s' : RState} {u v : Handle} {lu lv : Level} {r : Option Bool}
    (h : KOKL P env fe s) (hu : s.store.decodeL u = some lu) (hv : s.store.decodeL v = some lv)
    (hr : isEquivLH u v s = .ok (r, s')) :
    KOKL P env fe s' ∧ Kept.Grows s.store s'.store ∧ r = some (Level.isEquiv lu lv) := by
  obtain ⟨h', hg, hr'⟩ := isEquivLH_spec h.toKOK hu hv hr
  exact ⟨(isEquivLH_keepsL u v).frame h h' hg.ext hr, hg, hr'⟩

theorem isEquivLH_spec_extL {s s' : RState} {u v : Handle} {lu lv : Level} {r : Option Bool}
    (h : KOKL P env fe s) (hu : s.store.decodeL u = some lu) (hv : s.store.decodeL v = some lv)
    (hr : isEquivLH u v s = .ok (r, s')) :
    KOKL P env fe s' ∧ s.store.Ext s'.store ∧ r = some (Level.isEquiv lu lv) := by
  obtain ⟨h', hg, hr'⟩ := isEquivLH_specL h hu hv hr
  exact ⟨h', hg.ext, hr'⟩

theorem isEquivListLH_specL {us vs : List Handle} {lus lvs : List Level} {s s' : RState}
    {r : Option Bool} (h : KOKL P env fe s)
    (hu : us.mapM s.store.decodeL = some lus) (hv : vs.mapM s.store.decodeL = some lvs)
    (hr : isEquivListLH us vs s = .ok (r, s')) :
    KOKL P env fe s' ∧ Kept.Grows s.store s'.store ∧ r = some (Level.isEquivList lus lvs) := by
  obtain ⟨h', hg, hr'⟩ := isEquivListLH_spec h.toKOK hu hv hr
  exact ⟨(isEquivListLH_keepsL us vs).frame h h' hg.ext hr, hg, hr'⟩

end ConLecheX86.Link
