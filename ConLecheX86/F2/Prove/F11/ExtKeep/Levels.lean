import ConLecheX86.Prove.F11.ExtKeep.Levels
import ConLecheX86.Prove.F11.ExtKeep.Base
import ConLecheX86.F2.Prove.F11.ExtKeep.Base
import ConLecheX86.Prove.F11.DgenDeclKeepB
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.Env.InstallQuotCode
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Spine
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Store2

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.ExtKeep
open_if_ns ConLecheX86.F2.Prove.F11.ExtKeep

namespace ConLecheX86.F2.Prove.F11.ExtKeep.Levels
open_if_ns ConLecheX86.Prove.F11.ExtKeep.Levels
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

/-! ## The walk steps, from the store the walk started at -/

theorem sI {st st' : Store} {v : Node} {h : Handle} {D : Store}
    (hr : st.internC2 v = some (h, st')) (hD : ExtTop D st) : ExtTop D st' :=
  hD.trans (intern_extTopC2 hr)

/-- `sI` over the find-first `intern2`: the level makers `mkLSucc2` / `mkLMax2` / `mkLIMax2` call
`Store.internL2`, i.e. `intern2` (a level node is never a chunk). -/
theorem sI2 {st st' : Store} {v : Node} {h : Handle} {D : Store}
    (hr : st.intern2 v = some (h, st')) (hD : ExtTop D st) : ExtTop D st' :=
  hD.trans (intern_extTop hr)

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
    exact sI2 (v := .e _) hi hD

theorem wB {s s' : WS} {h : Handle} {o n : NodeE} {r : Handle} {D : Store}
    (hr : s.rebuildF2 h o n = some (r, s')) (hD : ExtTop D s.st) : ExtTop D s'.st := by
  unfold WS.rebuildF2 at hr
  split at hr
  · cases hr; exact hD
  · exact wI hr hD

theorem wIlps {s s' : ILPS} {v : NodeE} {h : Handle} {D : Store}
    (hr : s.internF2 v = some (h, s')) (hD : ExtTop D s.st) : ExtTop D s'.st := by
  unfold ILPS.internF2 at hr
  split at hr
  · rename_i h1 st1 hi
    cases hr
    first | exact sI2 hi hD | exact sI hi hD
  · cases hr

/-- `ilpOut`, the arm's end: the table write keeps the store of the arm's answer. -/
theorem wOut {h : Handle} {x : Option (Handle × ILPS)} {r : Handle} {s' : ILPS} {D : Store}
    (hr : ilpOut h x = some (r, s')) (hd : ∀ r1 s1, x = some (r1, s1) → ExtTop D s1.st) :
    ExtTop D s'.st := by
  cases x with
  | none => cases hr
  | some q =>
    obtain ⟨r1, s1⟩ := q
    cases hr
    exact hd r s1 rfl

set_option hygiene false in
local macro "dkX_walk2" : tactic => `(tactic| (
  repeat' (first
    | (refine wOut hr ?_; intro _ _ hr; try dsimp only at hr)
    | (cases hr; done)
    | (split at hr))
  all_goals (try cases hr)
  all_goals (first | assumption |
    solve_by_elim (maxDepth := 24) only [*, wIlps, wI, sI, sI2, sLs, sLm, sLi, sLl])))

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

theorem substLsW_extD (ks us : List Handle) : ∀ (l : List Handle) (st : Store) (r : List Handle)
    (st' : Store) (D : Store), substLsWF2 ks us st l = some (r, st') → ExtTop D st → ExtTop D st' := by
  intro l
  induction l with
  | nil => intro st r st' D hr hD; rw [substLsWF2] at hr; cases hr; exact hD
  | cons v vs ih =>
    have ih' : ∀ {st r st' D}, substLsWF2 ks us st vs = some (r, st') → ExtTop D st → ExtTop D st' :=
      fun hr hD => ih _ _ _ _ hr hD
    have hv : ∀ {h st r st' D}, substLWF2 st ks us h = some (r, st') → ExtTop D st → ExtTop D st' :=
      fun hr hD => substLW_extD ks us _ _ _ _ _ hr hD
    intro st r st' D hr hD
    rw [substLsWF2] at hr
    dkX_walk

theorem substLsNodeW_extD {st st' : Store} {ks us : List Handle} {ush r : Handle} {D : Store}
    (hr : substLsNodeWMkF2 st ks us ush = some (r, st')) (hD : ExtTop D st) : ExtTop D st' := by
  have hl : ∀ {st r st' D} {l : List Handle}, substLsWF2 ks us st l = some (r, st') → ExtTop D st →
      ExtTop D st' :=
    fun hr hD => substLsW_extD ks us _ _ _ _ _ hr hD
  unfold substLsNodeWMkF2 at hr
  dkX_walk2

theorem instLP_extD (ks us : List Handle) : ∀ (h : Handle),
    (∀ (s : ILPS) (r : Handle) (s' : ILPS) (D : Store),
      instLPGoTF2 ks us h s = some (r, s') → ExtTop D s.st → ExtTop D s'.st) ∧
    (∀ (s : ILPS) (r : Handle) (s' : ILPS) (D : Store),
      instLPEnterTF2 ks us h s = some (r, s') → ExtTop D s.st → ExtTop D s'.st) := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
  have ih' : ∀ {m s r s' D}, instLPEnterTF2 ks us m s = some (r, s') → m < h → ExtTop D s.st →
      ExtTop D s'.st :=
    fun hr hm hD => (ih _ hm).2 _ _ _ _ hr hD
  have hl : ∀ {h st r st' D}, substLWF2 st ks us h = some (r, st') → ExtTop D st → ExtTop D st' :=
    fun hr hD => substLW_extD ks us _ _ _ _ _ hr hD
  have hn : ∀ {ush st r st' D}, substLsNodeWMkF2 st ks us ush = some (r, st') → ExtTop D st →
      ExtTop D st' :=
    fun hr hD => substLsNodeW_extD hr hD
  have hgo : ∀ (s : ILPS) (r : Handle) (s' : ILPS) (D : Store),
      instLPGoTF2 ks us h s = some (r, s') → ExtTop D s.st → ExtTop D s'.st := by
    intro s r s' D hr hD
    rw [instLPGoTF2] at hr
    dkX_walk2
  refine ⟨hgo, ?_⟩
  intro s r s' D hr hD
  rw [instLPEnterTF2] at hr
  split at hr
  · cases hr; exact hD
  · exact hgo _ _ _ _ hr hD

theorem instLPW_ext {p : MemoPolicy} {st st' : Store} {ks us : List Handle} {e r : Handle}
    (hr : instLPWTF2 p st ks us e = some (r, st')) : ExtTop st st' := by
  unfold instLPWTF2 at hr
  repeat' (first | (cases hr; done) | (split at hr))
  all_goals (try cases hr)
  all_goals (first | exact ExtTop.refl _ |
    exact (instLP_extD ks us e).1 _ _ _ _ (by assumption) (ExtTop.refl _))

/-- `substLW` (one level substituted) extends the store. -/
theorem substLW_ext {ks us : List Handle} {st st' : Store} {h r : Handle}
    (hr : substLWF2 st ks us h = some (r, st')) : ExtTop st st' :=
  substLW_extD ks us h st r st' st hr (ExtTop.refl st)

/-- `substLsW` (a list of levels substituted) extends the store. -/
theorem substLsW_ext {ks us : List Handle} {st st' : Store} {l r : List Handle}
    (hr : substLsWF2 ks us st l = some (r, st')) : ExtTop st st' :=
  substLsW_extD ks us l st r st' st hr (ExtTop.refl st)

/-! ## The predicate and its closure -/

section Closure

variable {σ : Type} {st : σ → Store}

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
    exact intern_extTop hi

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

end ConLecheX86.F2.Prove.F11.ExtKeep.Levels
