import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Spine
import ConLecheX86.Prove.F11.Strict.Record
import ConLecheX86.F2.Prove.F11.Strict.Walks
import ConLecheX86.F2.Prove.F11.Strict.Infer

set_option autoImplicit false

open ConLecheX86.Prove.F11.Strict ConLecheX86.F2.Prove.F11.Strict ConLecheX86.F2.Prove.F11.Strict.Knot ConLecheX86.F2.Prove.F11.Strict.Walks
open ConLecheX86.Prove.F11.EnvKeepRead (DeclFlags)
open ConLecheX86.Prove.F11.OpenRun (bind_run)
open ConLecheX86.F2.Prove.F11.EnvKeepRead (intern_flags2 internC2_declFlags)
open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Prove.F11.Strict.Levels

variable {dd : Nat}

section Closure

variable {σ : Type} {st : σ → Store}

end Closure

section Lvl

theorem internLH_st (v : NodeL) : St dd (internLHF2 v) := Knot.st_internLH v

theorem combiningLH_st : ∀ (la : ConLeche.Level) (a b : Handle), St dd (combiningLHF2 la a b) := by
  intro la
  induction la with
  | succ la' ih =>
    intro a b
    rw [combiningLHF2]
    (repeat' (first | with_reducible exact st_pure _ | with_reducible exact st_throw _ | with_reducible refine st_get_bind ?_ (fun _ => ?_) | exact fun _ => rfl | with_reducible refine st_bind ?_ (fun _ => ?_) | dsimp only | split | exact ih _ _ | exact internLH_st _))
  | _ =>
    intro a b
    rw [combiningLHF2]
    (repeat' (first | with_reducible exact st_pure _ | with_reducible exact st_throw _ | with_reducible refine st_get_bind ?_ (fun _ => ?_) | exact fun _ => rfl | with_reducible refine st_bind ?_ (fun _ => ?_) | dsimp only | split | exact internLH_st _))

theorem simp_st : ∀ (l : ConLeche.Level) (u : Handle), St dd (simpWalkLHF2 l u) ∧ St dd (simpCallLHF2 l u) := by
  intro l
  induction l with
  | zero =>
    intro u
    have hw : St dd (simpWalkLHF2 (.zero) u) := by
      rw [simpWalkLHF2.eq_def]
      refine st_get_bind (fun _ => rfl) (fun s => ?_)
      cases s.store.viewL? u with
      | none => (repeat' (first | with_reducible exact st_pure _ | with_reducible exact st_throw _ | with_reducible refine st_get_bind ?_ (fun _ => ?_) | exact fun _ => rfl | with_reducible refine st_bind ?_ (fun _ => ?_) | dsimp only | split))
      | some x => cases x <;> (repeat' (first | with_reducible exact st_pure _ | with_reducible exact st_throw _ | with_reducible refine st_get_bind ?_ (fun _ => ?_) | exact fun _ => rfl | with_reducible refine st_bind ?_ (fun _ => ?_) | dsimp only | split | exact internLH_st _))
    refine ⟨hw, ?_⟩
    rw [simpCallLHF2.eq_def]
    (repeat' (first | with_reducible exact st_pure _ | with_reducible exact st_throw _ | with_reducible refine st_get_bind ?_ (fun _ => ?_) | exact fun _ => rfl | with_reducible refine st_bind ?_ (fun _ => ?_) | dsimp only | split | exact hw | exact modify_lsimp_st _ (fun _ => rfl)))
  | param n =>
    intro u
    have hw : St dd (simpWalkLHF2 (.param n) u) := by
      rw [simpWalkLHF2.eq_def]
      refine st_get_bind (fun _ => rfl) (fun s => ?_)
      cases s.store.viewL? u with
      | none => (repeat' (first | with_reducible exact st_pure _ | with_reducible exact st_throw _ | with_reducible refine st_get_bind ?_ (fun _ => ?_) | exact fun _ => rfl | with_reducible refine st_bind ?_ (fun _ => ?_) | dsimp only | split))
      | some x => cases x <;> (repeat' (first | with_reducible exact st_pure _ | with_reducible exact st_throw _ | with_reducible refine st_get_bind ?_ (fun _ => ?_) | exact fun _ => rfl | with_reducible refine st_bind ?_ (fun _ => ?_) | dsimp only | split | exact internLH_st _))
    refine ⟨hw, ?_⟩
    rw [simpCallLHF2.eq_def]
    (repeat' (first | with_reducible exact st_pure _ | with_reducible exact st_throw _ | with_reducible refine st_get_bind ?_ (fun _ => ?_) | exact fun _ => rfl | with_reducible refine st_bind ?_ (fun _ => ?_) | dsimp only | split | exact hw | exact modify_lsimp_st _ (fun _ => rfl)))
  | succ l' ih =>
    intro u
    have hw : St dd (simpWalkLHF2 (.succ l') u) := by
      rw [simpWalkLHF2.eq_def]
      refine st_get_bind (fun _ => rfl) (fun s => ?_)
      cases s.store.viewL? u with
      | none => (repeat' (first | with_reducible exact st_pure _ | with_reducible exact st_throw _ | with_reducible refine st_get_bind ?_ (fun _ => ?_) | exact fun _ => rfl | with_reducible refine st_bind ?_ (fun _ => ?_) | dsimp only | split))
      | some x => cases x <;> (repeat' (first | with_reducible exact st_pure _ | with_reducible exact st_throw _ | with_reducible refine st_get_bind ?_ (fun _ => ?_) | exact fun _ => rfl | with_reducible refine st_bind ?_ (fun _ => ?_) | dsimp only | split | exact (ih _).1 | exact internLH_st _))
    refine ⟨hw, ?_⟩
    rw [simpCallLHF2.eq_def]
    (repeat' (first | with_reducible exact st_pure _ | with_reducible exact st_throw _ | with_reducible refine st_get_bind ?_ (fun _ => ?_) | exact fun _ => rfl | with_reducible refine st_bind ?_ (fun _ => ?_) | dsimp only | split | exact hw | exact modify_lsimp_st _ (fun _ => rfl)))
  | max la lb iha ihb =>
    intro u
    have hw : St dd (simpWalkLHF2 (.max la lb) u) := by
      rw [simpWalkLHF2.eq_def]
      refine st_get_bind (fun _ => rfl) (fun s => ?_)
      cases s.store.viewL? u with
      | none => (repeat' (first | with_reducible exact st_pure _ | with_reducible exact st_throw _ | with_reducible refine st_get_bind ?_ (fun _ => ?_) | exact fun _ => rfl | with_reducible refine st_bind ?_ (fun _ => ?_) | dsimp only | split))
      | some x => cases x <;> (repeat' (first | with_reducible exact st_pure _ | with_reducible exact st_throw _ | with_reducible refine st_get_bind ?_ (fun _ => ?_) | exact fun _ => rfl | with_reducible refine st_bind ?_ (fun _ => ?_) | dsimp only | split | exact (iha _).2 | exact (ihb _).2 | exact combiningLH_st _ _ _))
    refine ⟨hw, ?_⟩
    rw [simpCallLHF2.eq_def]
    (repeat' (first | with_reducible exact st_pure _ | with_reducible exact st_throw _ | with_reducible refine st_get_bind ?_ (fun _ => ?_) | exact fun _ => rfl | with_reducible refine st_bind ?_ (fun _ => ?_) | dsimp only | split | exact hw | exact modify_lsimp_st _ (fun _ => rfl)))
  | imax la lb iha ihb =>
    intro u
    have hw : St dd (simpWalkLHF2 (.imax la lb) u) := by
      rw [simpWalkLHF2.eq_def]
      refine st_get_bind (fun _ => rfl) (fun s => ?_)
      cases s.store.viewL? u with
      | none => (repeat' (first | with_reducible exact st_pure _ | with_reducible exact st_throw _ | with_reducible refine st_get_bind ?_ (fun _ => ?_) | exact fun _ => rfl | with_reducible refine st_bind ?_ (fun _ => ?_) | dsimp only | split))
      | some x => cases x <;> (repeat' (first | with_reducible exact st_pure _ | with_reducible exact st_throw _ | with_reducible refine st_get_bind ?_ (fun _ => ?_) | exact fun _ => rfl | with_reducible refine st_bind ?_ (fun _ => ?_) | dsimp only | split | exact (iha _).2 | exact (ihb _).2 | exact combiningLH_st _ _ _ | exact internLH_st _))
    refine ⟨hw, ?_⟩
    rw [simpCallLHF2.eq_def]
    (repeat' (first | with_reducible exact st_pure _ | with_reducible exact st_throw _ | with_reducible refine st_get_bind ?_ (fun _ => ?_) | exact fun _ => rfl | with_reducible refine st_bind ?_ (fun _ => ?_) | dsimp only | split | exact hw | exact modify_lsimp_st _ (fun _ => rfl)))

theorem simplifyLH_st (u : Handle) : St dd (simplifyLHF2 u) := by
  unfold simplifyLHF2
  (repeat' (first | with_reducible exact st_pure _ | with_reducible exact st_throw _ | with_reducible refine st_get_bind ?_ (fun _ => ?_) | exact fun _ => rfl | with_reducible refine st_bind ?_ (fun _ => ?_) | dsimp only | split | exact (simp_st _ _).2))

theorem substSimpLH_st (p z u : Handle) : St dd (substSimpLHF2 p z u) := by
  have key : ∀ s, substSimpLHF2 p z u s = match substLWF2 s.store [p] [z] u with
      | some q => simplifyLHF2 q.1 { s with store := q.2 }
      | none => .error .exhausted := fun s => by
    unfold substSimpLHF2
    rw [bind_run (show (get : RM RState) s = .ok (s, s) from rfl)]
    cases substLWF2 s.store [p] [z] u <;> rfl
  intro s s' r hs h
  rw [key] at h
  cases hq : substLWF2 s.store [p] [z] u with
  | none => rw [hq] at h; exact nomatch h
  | some q =>
    rw [hq] at h
    have c : q.2.ctx = s.store.ctx := DeclFlags.ctx (substLW_ext hq)
    obtain ⟨k, t⟩ := simplifyLH_st q.1 { s with store := q.2 } s' r hs h
    refine ⟨⟨k.strict, k.opened, k.lows⟩, fun hl => ?_⟩
    obtain ⟨e, x⟩ := t (by show q.2.ctx.length ≤ dd; rw [c]; exact hl)
    refine ⟨?_, x.trans c⟩
    rw [key]
    show (match substLWF2 s.store [p] [z] u with | some q => simplifyLHF2 q.1 { up s with store := q.2 } | none => .error .exhausted) = _
    rw [hq]; exact e

theorem leq_st : ∀ (n : Nat), (∀ l r d, St dd (leqCoreLHF2 n l r d)) := by
  intro n
  induction n with
  | zero =>
    intro l r d
    rw [leqCoreLHF2.eq_def]
    (repeat' (first | with_reducible exact st_pure _ | with_reducible exact st_throw _ | with_reducible refine st_get_bind ?_ (fun _ => ?_) | exact fun _ => rfl | with_reducible refine st_bind ?_ (fun _ => ?_) | dsimp only | split))
  | succ n ih =>
    have hb : ∀ q p l r d, St dd (byCasesLHF2 n q p l r d) := by
      intro q p l r d
      rw [byCasesLHF2.eq_def]
      (repeat' (first | with_reducible exact st_pure _ | with_reducible exact st_throw _ | with_reducible refine st_get_bind ?_ (fun _ => ?_) | exact fun _ => rfl | with_reducible refine st_bind ?_ (fun _ => ?_) | dsimp only | split | exact internLH_st _ | exact substSimpLH_st _ _ _ | exact ih _ _ _))
    have hi : ∀ l r vl vr d, St dd (imaxRulesLHF2 n l r vl vr d) := by
      intro l r vl vr d
      rw [imaxRulesLHF2.eq_def]
      (repeat' (first | with_reducible exact st_pure _ | with_reducible exact st_throw _ | with_reducible refine st_get_bind ?_ (fun _ => ?_) | exact fun _ => rfl | with_reducible refine st_bind ?_ (fun _ => ?_) | dsimp only | split | exact hb _ _ _ _ _ | exact internLH_st _ | exact simplifyLH_st _ | exact ih _ _ _))
    have hr : ∀ l r vl vr d, St dd (restLHF2 n l r vl vr d) := by
      intro l r vl vr d
      rw [restLHF2.eq_def]
      (repeat' (first | with_reducible exact st_pure _ | with_reducible exact st_throw _ | with_reducible refine st_get_bind ?_ (fun _ => ?_) | exact fun _ => rfl | with_reducible refine st_bind ?_ (fun _ => ?_) | dsimp only | split | exact ih _ _ _ | exact hi _ _ _ _ _))
    intro l r d
    rw [leqCoreLHF2.eq_def]
    (repeat' (first | with_reducible exact st_pure _ | with_reducible exact st_throw _ | with_reducible refine st_get_bind ?_ (fun _ => ?_) | exact fun _ => rfl | with_reducible refine st_bind ?_ (fun _ => ?_) | dsimp only | split | exact hr _ _ _ _ _))

theorem leqSplit_st : ∀ (n : Nat) (l r : Handle), St dd (leqSplitLHF2 n l r) := by
  intro n
  induction n with
  | zero =>
    intro l r
    rw [leqSplitLHF2.eq_def]
    (repeat' (first | with_reducible exact st_pure _ | with_reducible exact st_throw _ | with_reducible refine st_get_bind ?_ (fun _ => ?_) | exact fun _ => rfl | with_reducible refine st_bind ?_ (fun _ => ?_) | dsimp only | split | exact leq_st _ _ _ _))
  | succ n ih =>
    intro l r
    rw [leqSplitLHF2.eq_def]
    (repeat' (first | with_reducible exact st_pure _ | with_reducible exact st_throw _ | with_reducible refine st_get_bind ?_ (fun _ => ?_) | exact fun _ => rfl | with_reducible refine st_bind ?_ (fun _ => ?_) | dsimp only | split | exact leq_st _ _ _ _ | exact internLH_st _ | exact substSimpLH_st _ _ _ | exact ih _ _))

theorem isEquivLH_st (u v : Handle) : St dd (isEquivLHF2 u v) := by
  unfold isEquivLHF2
  (repeat' (first | with_reducible exact st_pure _ | with_reducible exact st_throw _ | with_reducible refine st_get_bind ?_ (fun _ => ?_) | exact fun _ => rfl | with_reducible refine st_bind ?_ (fun _ => ?_) | dsimp only | split | exact simplifyLH_st _ | exact leqSplit_st _ _ _ | exact modify_eqv_st _ _))

end Lvl

end ConLecheX86.F2.Prove.F11.Strict.Levels
