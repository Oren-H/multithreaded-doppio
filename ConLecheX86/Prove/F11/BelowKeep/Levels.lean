import ConLecheX86.Prove.F11.BelowKeep.Base
import ConLecheX86.Prove.F11.DgenDeclKeepB

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.BelowKeep

namespace ConLecheX86.Prove.F11.BelowKeep.Levels

/-! ## The walk steps, from the store the walk started at -/

theorem sI {st st' : Store} {v : Node} {h : Handle} {D : Store}
    (hr : st.intern v = some (h, st')) (hD : ExtTop D st) : ExtTop D st' :=
  hD.trans (intern_extTop hr)

theorem sLs {st st' : Store} {u h : Handle} {D : Store}
    (hr : st.mkLSucc u = some (h, st')) (hD : ExtTop D st) : ExtTop D st' := sI hr hD
theorem sLm {st st' : Store} {u v h : Handle} {D : Store}
    (hr : st.mkLMax u v = some (h, st')) (hD : ExtTop D st) : ExtTop D st' := sI hr hD
theorem sLi {st st' : Store} {u v h : Handle} {D : Store}
    (hr : st.mkLIMax u v = some (h, st')) (hD : ExtTop D st) : ExtTop D st' := sI hr hD
theorem sLl {st st' : Store} {us : List Handle} {h : Handle} {D : Store}
    (hr : st.internLs us = some (h, st')) (hD : ExtTop D st) : ExtTop D st' := sI hr hD

theorem wI {s s' : WS} {v : NodeE} {h : Handle} {D : Store}
    (hr : s.intern v = some (h, s')) (hD : ExtTop D s.st) : ExtTop D s'.st := by
  unfold WS.intern at hr
  cases hi : s.st.internE v with
  | none => rw [hi] at hr; cases hr
  | some q =>
    rw [hi] at hr
    obtain ⟨h1, st1⟩ := q
    cases hr
    exact sI hi hD

theorem wB {s s' : WS} {h : Handle} {o n : NodeE} {r : Handle} {D : Store}
    (hr : s.rebuild h o n = some (r, s')) (hD : ExtTop D s.st) : ExtTop D s'.st := by
  unfold WS.rebuild at hr
  split at hr
  · cases hr; exact hD
  · exact wI hr hD

theorem wR {s : WS} {h : Handle} {c : Nat} {r : Handle} {D : Store}
    (hD : ExtTop D s.st) : ExtTop D (s.record h c r).st := hD

/-- `withMemo`: a memo hit keeps the walk state's store; a miss is the descent's, then a memo write. -/
theorem wM {p : MemoPolicy} {h : Handle} {c : Nat} {s s' : WS} {desc : WS → Option (Handle × WS)}
    {r : Handle} {D : Store}
    (hr : withMemo p h c s desc = some (r, s')) (hD : ExtTop D s.st)
    (hd : ∀ r1 s1, desc s = some (r1, s1) → ExtTop D s1.st) : ExtTop D s'.st := by
  unfold withMemo at hr
  split at hr
  · split at hr
    · cases hr; exact hD
    · cases hdsc : desc s with
      | none => rw [hdsc] at hr; cases hr
      | some q =>
        rw [hdsc] at hr
        obtain ⟨r1, s1⟩ := q
        cases hr
        exact hd _ s1 hdsc
  · exact hd _ _ hr

set_option hygiene false in
scoped macro "dkX_walk" : tactic => `(tactic| (
  repeat' (first
    | (refine wM hr hD ?_; intro _ _ hr; try dsimp only at hr)
    | (cases hr; done)
    | (split at hr))
  all_goals (try cases hr)
  all_goals (first | assumption | solve_by_elim (maxDepth := 24) only [*, wI, wB, wR, sI, sLs, sLm, sLi, sLl])))

/-! ## The level walks extend the store -/

theorem substLW_extD (ks us : List Handle) : ∀ (h : Handle) (st : Store) (r : Handle) (st' : Store)
    (D : Store), substLW st ks us h = some (r, st') → ExtTop D st → ExtTop D st' := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
  have ih' : ∀ {m st r st' D}, substLW st ks us m = some (r, st') → m < h → ExtTop D st → ExtTop D st' :=
    fun hr hm hD => ih _ hm _ _ _ _ hr hD
  intro st r st' D hr hD
  rw [substLW] at hr
  dkX_walk

theorem substLsW_extD (ks us : List Handle) : ∀ (l : List Handle) (st : Store) (r : List Handle)
    (st' : Store) (D : Store), substLsW ks us st l = some (r, st') → ExtTop D st → ExtTop D st' := by
  intro l
  induction l with
  | nil => intro st r st' D hr hD; rw [substLsW] at hr; cases hr; exact hD
  | cons v vs ih =>
    have ih' : ∀ {st r st' D}, substLsW ks us st vs = some (r, st') → ExtTop D st → ExtTop D st' :=
      fun hr hD => ih _ _ _ _ hr hD
    have hv : ∀ {h st r st' D}, substLW st ks us h = some (r, st') → ExtTop D st → ExtTop D st' :=
      fun hr hD => substLW_extD ks us _ _ _ _ _ hr hD
    intro st r st' D hr hD
    rw [substLsW] at hr
    dkX_walk

theorem substLsNodeW_extD {st st' : Store} {ks us : List Handle} {ush r : Handle} {D : Store}
    (hr : substLsNodeW st ks us ush = some (r, st')) (hD : ExtTop D st) : ExtTop D st' := by
  have hl : ∀ {st r st' D} {l : List Handle}, substLsW ks us st l = some (r, st') → ExtTop D st →
      ExtTop D st' :=
    fun hr hD => substLsW_extD ks us _ _ _ _ _ hr hD
  unfold substLsNodeW at hr
  dkX_walk

theorem instLP_extD (p : MemoPolicy) (ks us : List Handle) : ∀ (h : Handle),
    (∀ (s : WS) (r : Handle) (s' : WS) (D : Store),
      instLPGo p ks us h s = some (r, s') → ExtTop D s.st → ExtTop D s'.st) ∧
    (∀ (s : WS) (r : Handle) (s' : WS) (D : Store),
      instLPEnter p ks us h s = some (r, s') → ExtTop D s.st → ExtTop D s'.st) := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
  have ih' : ∀ {m s r s' D}, instLPEnter p ks us m s = some (r, s') → m < h → ExtTop D s.st →
      ExtTop D s'.st :=
    fun hr hm hD => (ih _ hm).2 _ _ _ _ hr hD
  have hl : ∀ {h st r st' D}, substLW st ks us h = some (r, st') → ExtTop D st → ExtTop D st' :=
    fun hr hD => substLW_extD ks us _ _ _ _ _ hr hD
  have hn : ∀ {ush st r st' D}, substLsNodeW st ks us ush = some (r, st') → ExtTop D st →
      ExtTop D st' :=
    fun hr hD => substLsNodeW_extD hr hD
  have hgo : ∀ (s : WS) (r : Handle) (s' : WS) (D : Store),
      instLPGo p ks us h s = some (r, s') → ExtTop D s.st → ExtTop D s'.st := by
    intro s r s' D hr hD
    rw [instLPGo] at hr
    dkX_walk
  refine ⟨hgo, ?_⟩
  intro s r s' D hr hD
  rw [instLPEnter] at hr
  split at hr
  · cases hr; exact hD
  · exact hgo _ _ _ _ hr hD

/-- `instLPW` (the level-parameter instantiation) extends the store. -/
theorem instLPW_ext {p : MemoPolicy} {st st' : Store} {ks us : List Handle} {e r : Handle}
    (hr : instLPW p st ks us e = some (r, st')) : ExtTop st st' := by
  unfold instLPW at hr
  repeat' (first | (cases hr; done) | (split at hr))
  all_goals (try cases hr)
  all_goals (first | exact ExtTop.refl _ |
    exact (instLP_extD p ks us e).1 _ _ _ _ (by assumption) (ExtTop.refl _))

/-- `substLW` (one level substituted) extends the store. -/
theorem substLW_ext {ks us : List Handle} {st st' : Store} {h r : Handle}
    (hr : substLW st ks us h = some (r, st')) : ExtTop st st' :=
  substLW_extD ks us h st r st' st hr (ExtTop.refl st)

/-- `substLsW` (a list of levels substituted) extends the store. -/
theorem substLsW_ext {ks us : List Handle} {st st' : Store} {l r : List Handle}
    (hr : substLsW ks us st l = some (r, st')) : ExtTop st st' :=
  substLsW_extD ks us l st r st' st hr (ExtTop.refl st)

/-! ## The predicate and its closure -/

/-- **A run of `m` extends the store** `st` reads off the state. -/
def DKX {σ α : Type} (st : σ → Store) (m : StateT σ (Except Exit) α) : Prop :=
  ∀ s v s', m s = .ok (v, s') → ExtTop (st s) (st s')

section Closure

variable {σ : Type} {st : σ → Store}

theorem DKX_pure {α : Type} (a : α) : DKX st (pure a : StateT σ (Except Exit) α) := by
  intro s v s' h
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  exact ExtTop.refl _

theorem DKX_bind {α β : Type} {x : StateT σ (Except Exit) α} {f : α → StateT σ (Except Exit) β}
    (hx : DKX st x) (hf : ∀ a, DKX st (f a)) : DKX st (x >>= f) := by
  intro s v s' h
  obtain ⟨a, s₁, h1, h2⟩ := DgenDeclKeepB.dkb_bind_ok h
  exact (hx _ _ _ h1).trans (hf a _ _ _ h2)

theorem DKX_throw {α : Type} (e : Exit) : DKX st (throw e : StateT σ (Except Exit) α) := by
  intro s v s' h
  cases h

theorem DKX_get : DKX st (get : StateT σ (Except Exit) σ) := by
  intro s v s' h
  simp only [get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  exact ExtTop.refl _

theorem DKX_modify {f : σ → σ} (hf : ∀ s, ExtTop (st s) (st (f s))) :
    DKX st (modify f : StateT σ (Except Exit) PUnit) := by
  intro s v s' h
  simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, Except.pure,
    Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  exact hf s

end Closure

/-- **The closure tactic** (`dkb` at `ExtTop`): `pure`, `bind`, `throw`, `get`, the case splits and `let`s,
then the leaf lemmas given in the list (tried by `exact`). -/
local syntax "dkx" ("[" term,* "]")? : tactic
local macro_rules
  | `(tactic| dkx) => `(tactic| dkx [])
  | `(tactic| dkx [$ts,*]) => do
    let mut alt ← `(Lean.Parser.Tactic.tacticSeq| fail "dkx: no rule")
    for t in ts.getElems.reverse do
      alt ← `(Lean.Parser.Tactic.tacticSeq| first | exact $t | $alt)
    `(tactic| repeat' (first
      | with_reducible exact DKX_pure _
      | with_reducible exact DKX_throw _
      | with_reducible exact DKX_get
      | with_reducible refine DKX_bind ?_ (fun _ => ?_)
      | dsimp only
      | split
      | $alt))

/-! ## M3k's level functions (`RM`, the state's own store) -/

section Lvl

local notation "DXR" => DKX (σ := RState) RState.store

theorem internLH_dkX (v : NodeL) : DXR (internLH v) := by
  intro s r s' h
  unfold internLH at h
  cases hi : s.store.intern (.l v) with
  | none =>
    simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, hi, throw, throwThe,
      MonadExceptOf.throw, Except.bind, pure, Except.pure] at h
    cases h
  | some p =>
    obtain ⟨a, st'⟩ := p
    simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, hi, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet, pure, StateT.pure, Except.pure, Except.bind] at h
    cases h
    exact intern_extTop hi

theorem modify_lsimp_dkX (f : RState → Memo Handle Handle) :
    DXR (modify fun s => { s with lsimp := f s } : RM PUnit) := DKX_modify (fun _ => ExtTop.refl _)

theorem modify_eqv_dkX (k : Handle × Handle) (b : Bool) :
    DXR (modify fun s => s.putEqv k b : RM PUnit) := DKX_modify (fun _ => ExtTop.refl _)

theorem combiningLH_dkX : ∀ (la : ConLeche.Level) (a b : Handle), DXR (combiningLH la a b) := by
  intro la
  induction la with
  | succ la' ih =>
    intro a b
    rw [combiningLH]
    dkx [ih _ _, internLH_dkX _]
  | _ =>
    intro a b
    rw [combiningLH]
    dkx [internLH_dkX _]

theorem simp_dkX : ∀ (l : ConLeche.Level) (u : Handle), DXR (simpWalkLH l u) ∧ DXR (simpCallLH l u) := by
  intro l
  induction l with
  | zero =>
    intro u
    have hw : DXR (simpWalkLH (.zero) u) := by
      rw [simpWalkLH.eq_def]
      refine DKX_bind DKX_get (fun s => ?_)
      cases s.store.viewL? u with
      | none => dkx
      | some x => cases x <;> dkx [internLH_dkX _]
    refine ⟨hw, ?_⟩
    rw [simpCallLH.eq_def]
    dkx [hw, modify_lsimp_dkX _]
  | param n =>
    intro u
    have hw : DXR (simpWalkLH (.param n) u) := by
      rw [simpWalkLH.eq_def]
      refine DKX_bind DKX_get (fun s => ?_)
      cases s.store.viewL? u with
      | none => dkx
      | some x => cases x <;> dkx [internLH_dkX _]
    refine ⟨hw, ?_⟩
    rw [simpCallLH.eq_def]
    dkx [hw, modify_lsimp_dkX _]
  | succ l' ih =>
    intro u
    have hw : DXR (simpWalkLH (.succ l') u) := by
      rw [simpWalkLH.eq_def]
      refine DKX_bind DKX_get (fun s => ?_)
      cases s.store.viewL? u with
      | none => dkx
      | some x => cases x <;> dkx [(ih _).1, internLH_dkX _]
    refine ⟨hw, ?_⟩
    rw [simpCallLH.eq_def]
    dkx [hw, modify_lsimp_dkX _]
  | max la lb iha ihb =>
    intro u
    have hw : DXR (simpWalkLH (.max la lb) u) := by
      rw [simpWalkLH.eq_def]
      refine DKX_bind DKX_get (fun s => ?_)
      cases s.store.viewL? u with
      | none => dkx
      | some x => cases x <;> dkx [(iha _).2, (ihb _).2, combiningLH_dkX _ _ _]
    refine ⟨hw, ?_⟩
    rw [simpCallLH.eq_def]
    dkx [hw, modify_lsimp_dkX _]
  | imax la lb iha ihb =>
    intro u
    have hw : DXR (simpWalkLH (.imax la lb) u) := by
      rw [simpWalkLH.eq_def]
      refine DKX_bind DKX_get (fun s => ?_)
      cases s.store.viewL? u with
      | none => dkx
      | some x => cases x <;> dkx [(iha _).2, (ihb _).2, combiningLH_dkX _ _ _, internLH_dkX _]
    refine ⟨hw, ?_⟩
    rw [simpCallLH.eq_def]
    dkx [hw, modify_lsimp_dkX _]

theorem simplifyLH_dkX (u : Handle) : DXR (simplifyLH u) := by
  unfold simplifyLH
  dkx [(simp_dkX _ _).2]

theorem substSimpLH_dkX (p z u : Handle) : DXR (substSimpLH p z u) := by
  intro s r s' h
  unfold substSimpLH at h
  cases hi : substLW s.store [p] [z] u with
  | none =>
    simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, hi, throw, throwThe,
      MonadExceptOf.throw, Except.bind, pure, Except.pure] at h
    cases h
  | some q =>
    obtain ⟨a, st'⟩ := q
    simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, hi, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet, pure, Except.pure, Except.bind] at h
    exact (substLW_ext hi).trans (simplifyLH_dkX _ _ _ _ h)

theorem leq_dkX : ∀ (n : Nat), (∀ l r d, DXR (leqCoreLH n l r d)) := by
  intro n
  induction n with
  | zero =>
    intro l r d
    rw [leqCoreLH.eq_def]
    dkx
  | succ n ih =>
    have hb : ∀ q p l r d, DXR (byCasesLH n q p l r d) := by
      intro q p l r d
      rw [byCasesLH.eq_def]
      dkx [internLH_dkX _, substSimpLH_dkX _ _ _, ih _ _ _]
    have hi : ∀ l r vl vr d, DXR (imaxRulesLH n l r vl vr d) := by
      intro l r vl vr d
      rw [imaxRulesLH.eq_def]
      dkx [hb _ _ _ _ _, internLH_dkX _, simplifyLH_dkX _, ih _ _ _]
    have hr : ∀ l r vl vr d, DXR (restLH n l r vl vr d) := by
      intro l r vl vr d
      rw [restLH.eq_def]
      dkx [ih _ _ _, hi _ _ _ _ _]
    intro l r d
    rw [leqCoreLH.eq_def]
    dkx [hr _ _ _ _ _]

theorem leqSplit_dkX : ∀ (n : Nat) (l r : Handle), DXR (leqSplitLH n l r) := by
  intro n
  induction n with
  | zero =>
    intro l r
    rw [leqSplitLH.eq_def]
    dkx [leq_dkX _ _ _ _]
  | succ n ih =>
    intro l r
    rw [leqSplitLH.eq_def]
    dkx [leq_dkX _ _ _ _, internLH_dkX _, substSimpLH_dkX _ _ _, ih _ _]

theorem isEquivLH_dkX (u v : Handle) : DXR (isEquivLH u v) := by
  unfold isEquivLH
  dkx [simplifyLH_dkX _, leqSplit_dkX _ _ _, modify_eqv_dkX _ _]

end Lvl

end ConLecheX86.Prove.F11.BelowKeep.Levels
