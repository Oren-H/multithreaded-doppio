import ConLecheX86.F2.Flush.Below.Intern2Below
import ConLecheX86.Prove.F11.BelowKeep.Levels

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.BelowKeep

namespace ConLecheX86.F2.Prove.F11.BelowKeep.Levels

open ConLecheX86.Prove.F11.BelowKeep.Levels (DKX DKX_pure DKX_bind DKX_throw DKX_get DKX_modify)

/-! ## The walk steps, from the store the walk started at -/

theorem sI {st st' : Store} {v : Node} {h : Handle} {D : Store}
    (hr : st.internC2 v = some (h, st')) (hD : ExtTop D st) : ExtTop D st' :=
  hD.trans (ConLecheX86.F2.Prove.F11.BelowKeep.internC2_extTop hr)

theorem sI2 {st st' : Store} {v : Node} {h : Handle} {D : Store}
    (hr : st.intern2 v = some (h, st')) (hD : ExtTop D st) : ExtTop D st' :=
  hD.trans (ConLecheX86.F2.Prove.F11.BelowKeep.intern2_extTop hr)

theorem sLs {st st' : Store} {u h : Handle} {D : Store}
    (hr : st.mkLSucc2 u = some (h, st')) (hD : ExtTop D st) : ExtTop D st' := sI2 hr hD
theorem sLm {st st' : Store} {u v h : Handle} {D : Store}
    (hr : st.mkLMax2 u v = some (h, st')) (hD : ExtTop D st) : ExtTop D st' := sI2 hr hD
theorem sLi {st st' : Store} {u v h : Handle} {D : Store}
    (hr : st.mkLIMax2 u v = some (h, st')) (hD : ExtTop D st) : ExtTop D st' := sI2 hr hD
theorem sLl {st st' : Store} {us : List Handle} {h : Handle} {D : Store}
    (hr : st.internLsC2 us = some (h, st')) (hD : ExtTop D st) : ExtTop D st' := sI hr hD

theorem wI {s s' : WS} {v : NodeE} {h : Handle} {D : Store}
    (hr : s.internF2 v = some (h, s')) (hD : ExtTop D s.st) : ExtTop D s'.st := by
  unfold WS.internF2 at hr
  cases hi : s.st.internE2 v with
  | none => rw [hi] at hr; cases hr
  | some q =>
    rw [hi] at hr
    obtain ⟨h1, st1⟩ := q
    cases hr
    exact sI2 hi hD

theorem wB {s s' : WS} {h : Handle} {o n : NodeE} {r : Handle} {D : Store}
    (hr : s.rebuildF2 h o n = some (r, s')) (hD : ExtTop D s.st) : ExtTop D s'.st := by
  unfold WS.rebuildF2 at hr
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
local macro "dkX_walk" : tactic => `(tactic| (
  repeat' (first
    | (refine wM hr hD ?_; intro _ _ hr; try dsimp only at hr)
    | (cases hr; done)
    | (split at hr))
  all_goals (try cases hr)
  all_goals (first | assumption | solve_by_elim (maxDepth := 24) only [*, wI, wB, wR, sI, sI2, sLs, sLm, sLi, sLl])))

theorem wIT {s s' : ILPS} {v : NodeE} {h : Handle} {D : Store}
    (hr : s.internF2 v = some (h, s')) (hD : ExtTop D s.st) : ExtTop D s'.st := by
  unfold ILPS.internF2 at hr
  cases hi : s.st.internE2 v with
  | none => rw [hi] at hr; cases hr
  | some q =>
    rw [hi] at hr
    obtain ⟨h1, st1⟩ := q
    cases hr
    exact sI2 hi hD

/-- `ilpOut`, the arm's end: the table write keeps the store of the arm's answer. -/
theorem wOT {h : Handle} {x : Option (Handle × ILPS)} {r : Handle} {s' : ILPS} {D : Store}
    (hr : ilpOut h x = some (r, s')) (hd : ∀ r1 s1, x = some (r1, s1) → ExtTop D s1.st) :
    ExtTop D s'.st := by
  cases x with
  | none => cases hr
  | some q =>
    obtain ⟨r1, s1⟩ := q
    cases hr
    exact hd r s1 rfl

set_option hygiene false in
local macro "dkX_walkT" : tactic => `(tactic| (
  repeat' (first
    | (refine wOT hr ?_; intro _ _ hr; try dsimp only at hr)
    | (cases hr; done)
    | (split at hr))
  all_goals (try cases hr)
  all_goals (first | assumption | solve_by_elim (maxDepth := 24) only [*, wIT, sI, sI2, sLs, sLm, sLi, sLl])))

/-! ## The level walks extend the store -/

theorem substLW_extD (ks us : List Handle) : ∀ (h : Handle) (st : Store) (r : Handle) (st' : Store)
    (D : Store), substLWF2 st ks us h = some (r, st') → ExtTop D st → ExtTop D st' := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
  have ih' : ∀ {m st r st' D}, substLWF2 st ks us m = some (r, st') → m < h → ExtTop D st → ExtTop D st' :=
    fun hr hm hD => ih _ hm _ _ _ _ hr hD
  intro st r st' D hr hD
  rw [substLWF2] at hr
  dkX_walk

/-- `substLWF2` (one level substituted) extends the store. -/
theorem substLW_ext {ks us : List Handle} {st st' : Store} {h r : Handle}
    (hr : substLWF2 st ks us h = some (r, st')) : ExtTop st st' :=
  substLW_extD ks us h st r st' st hr (ExtTop.refl st)

/-! ## The predicate and its closure -/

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

theorem internLH_dkX (v : NodeL) : DXR (internLHF2 v) := by
  intro s r s' h
  unfold internLHF2 at h
  cases hi : s.store.intern2 (.l v) with
  | none =>
    simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, hi, throw, throwThe,
      MonadExceptOf.throw, Except.bind, pure, Except.pure] at h
    cases h
  | some p =>
    obtain ⟨a, st'⟩ := p
    simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, hi, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet, pure, StateT.pure, Except.pure, Except.bind] at h
    cases h
    exact ConLecheX86.F2.Prove.F11.BelowKeep.intern2_extTop hi

theorem modify_lsimp_dkX (f : RState → Memo Handle Handle) :
    DXR (modify fun s => { s with lsimp := f s } : RM PUnit) := DKX_modify (fun _ => ExtTop.refl _)

theorem modify_eqv_dkX (k : Handle × Handle) (b : Bool) :
    DXR (modify fun s => s.putEqv k b : RM PUnit) := DKX_modify (fun _ => ExtTop.refl _)

theorem combiningLH_dkX : ∀ (la : ConLeche.Level) (a b : Handle), DXR (combiningLHF2 la a b) := by
  intro la
  induction la with
  | succ la' ih =>
    intro a b
    rw [combiningLHF2]
    dkx [ih _ _, internLH_dkX _]
  | _ =>
    intro a b
    rw [combiningLHF2]
    dkx [internLH_dkX _]

theorem simp_dkX : ∀ (l : ConLeche.Level) (u : Handle), DXR (simpWalkLHF2 l u) ∧ DXR (simpCallLHF2 l u) := by
  intro l
  induction l with
  | zero =>
    intro u
    have hw : DXR (simpWalkLHF2 (.zero) u) := by
      rw [simpWalkLHF2.eq_def]
      refine DKX_bind DKX_get (fun s => ?_)
      cases s.store.viewL? u with
      | none => dkx
      | some x => cases x <;> dkx [internLH_dkX _]
    refine ⟨hw, ?_⟩
    rw [simpCallLHF2.eq_def]
    dkx [hw, modify_lsimp_dkX _]
  | param n =>
    intro u
    have hw : DXR (simpWalkLHF2 (.param n) u) := by
      rw [simpWalkLHF2.eq_def]
      refine DKX_bind DKX_get (fun s => ?_)
      cases s.store.viewL? u with
      | none => dkx
      | some x => cases x <;> dkx [internLH_dkX _]
    refine ⟨hw, ?_⟩
    rw [simpCallLHF2.eq_def]
    dkx [hw, modify_lsimp_dkX _]
  | succ l' ih =>
    intro u
    have hw : DXR (simpWalkLHF2 (.succ l') u) := by
      rw [simpWalkLHF2.eq_def]
      refine DKX_bind DKX_get (fun s => ?_)
      cases s.store.viewL? u with
      | none => dkx
      | some x => cases x <;> dkx [(ih _).1, internLH_dkX _]
    refine ⟨hw, ?_⟩
    rw [simpCallLHF2.eq_def]
    dkx [hw, modify_lsimp_dkX _]
  | max la lb iha ihb =>
    intro u
    have hw : DXR (simpWalkLHF2 (.max la lb) u) := by
      rw [simpWalkLHF2.eq_def]
      refine DKX_bind DKX_get (fun s => ?_)
      cases s.store.viewL? u with
      | none => dkx
      | some x => cases x <;> dkx [(iha _).2, (ihb _).2, combiningLH_dkX _ _ _]
    refine ⟨hw, ?_⟩
    rw [simpCallLHF2.eq_def]
    dkx [hw, modify_lsimp_dkX _]
  | imax la lb iha ihb =>
    intro u
    have hw : DXR (simpWalkLHF2 (.imax la lb) u) := by
      rw [simpWalkLHF2.eq_def]
      refine DKX_bind DKX_get (fun s => ?_)
      cases s.store.viewL? u with
      | none => dkx
      | some x => cases x <;> dkx [(iha _).2, (ihb _).2, combiningLH_dkX _ _ _, internLH_dkX _]
    refine ⟨hw, ?_⟩
    rw [simpCallLHF2.eq_def]
    dkx [hw, modify_lsimp_dkX _]

theorem simplifyLH_dkX (u : Handle) : DXR (simplifyLHF2 u) := by
  unfold simplifyLHF2
  dkx [(simp_dkX _ _).2]

theorem substSimpLH_dkX (p z u : Handle) : DXR (substSimpLHF2 p z u) := by
  intro s r s' h
  unfold substSimpLHF2 at h
  cases hi : substLWF2 s.store [p] [z] u with
  | none =>
    simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, hi, throw, throwThe,
      MonadExceptOf.throw, Except.bind, pure, Except.pure] at h
    cases h
  | some q =>
    obtain ⟨a, st'⟩ := q
    simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, hi, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet, pure, Except.pure, Except.bind] at h
    exact (substLW_ext hi).trans (simplifyLH_dkX _ _ _ _ h)

theorem leq_dkX : ∀ (n : Nat), (∀ l r d, DXR (leqCoreLHF2 n l r d)) := by
  intro n
  induction n with
  | zero =>
    intro l r d
    rw [leqCoreLHF2.eq_def]
    dkx
  | succ n ih =>
    have hb : ∀ q p l r d, DXR (byCasesLHF2 n q p l r d) := by
      intro q p l r d
      rw [byCasesLHF2.eq_def]
      dkx [internLH_dkX _, substSimpLH_dkX _ _ _, ih _ _ _]
    have hi : ∀ l r vl vr d, DXR (imaxRulesLHF2 n l r vl vr d) := by
      intro l r vl vr d
      rw [imaxRulesLHF2.eq_def]
      dkx [hb _ _ _ _ _, internLH_dkX _, simplifyLH_dkX _, ih _ _ _]
    have hr : ∀ l r vl vr d, DXR (restLHF2 n l r vl vr d) := by
      intro l r vl vr d
      rw [restLHF2.eq_def]
      dkx [ih _ _ _, hi _ _ _ _ _]
    intro l r d
    rw [leqCoreLHF2.eq_def]
    dkx [hr _ _ _ _ _]

theorem leqSplit_dkX : ∀ (n : Nat) (l r : Handle), DXR (leqSplitLHF2 n l r) := by
  intro n
  induction n with
  | zero =>
    intro l r
    rw [leqSplitLHF2.eq_def]
    dkx [leq_dkX _ _ _ _]
  | succ n ih =>
    intro l r
    rw [leqSplitLHF2.eq_def]
    dkx [leq_dkX _ _ _ _, internLH_dkX _, substSimpLH_dkX _ _ _, ih _ _]

theorem isEquivLH_dkX (u v : Handle) : DXR (isEquivLHF2 u v) := by
  unfold isEquivLHF2
  dkx [simplifyLH_dkX _, leqSplit_dkX _ _ _, modify_eqv_dkX _ _]

end Lvl

end ConLecheX86.F2.Prove.F11.BelowKeep.Levels
