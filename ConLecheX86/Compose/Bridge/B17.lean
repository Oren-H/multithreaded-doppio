import ConLecheX86.Prove.F11.StreamForm
import ConLecheX86.Prove.F11.StreamClosedK
import ConLecheX86.Prove.F11.G0.Contracts
import ConLecheX86.Prove.F11.DreadRead
import ConLecheX86.Compose.Bridge.Room

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11

namespace ConLecheX86.Compose.Bridge.B17

/-! ## The model: the body of `stripPis` is a live node -/

section Model

open ConLecheX86.Prove.F11.WalkPureAux ConLecheX86.Prove.F11.Dread

variable {σ : Type} [I : IndCtx σ]

omit I in
/-- `pure none` never answers `some`. -/
theorem run_none_ne {s s' : σ} {r : List Handle × Handle} :
    (pure none : AM σ (Option (List Handle × Handle))).run s ≠ .ok (some r, s') := by
  intro h; cases h

/-- **The body of `stripPis` is a live node**: on a well-formed store, a run of `stripPis n h` from a live node
`h` that answers `some r` keeps the state and `r.2` is a live node. -/
theorem stripPis_live {s : σ} (hwf : (IndCtx.store s).WF) : ∀ (n : Nat) (h : Handle)
    (r : List Handle × Handle) (s' : σ), LiveE (IndCtx.store s) h →
    (stripPis (σ := σ) n h).run s = .ok (some r, s') → LiveE (IndCtx.store s) r.2 ∧ s' = s
  | 0, h, r, s', hl, hrun => by
    have e : (stripPis (σ := σ) 0 h).run s = .ok (some ([], h), s) := rfl
    rw [e] at hrun
    cases hrun
    exact ⟨hl, rfl⟩
  | n + 1, h, r, s', hl, hrun => by
    obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hl
    have hk := kids hwf hv
    rw [stripPis.eq_2, StateT.run_bind, tagOf_run hv, ok_bind] at hrun
    cases w with
    | forallE t b =>
      simp only [tagE, beq_self_eq_true, ↓reduceIte] at hrun
      rw [StateT.run_bind, viewBind_run_pi hv, ok_bind] at hrun
      simp only [] at hrun
      rw [StateT.run_bind] at hrun
      cases hq : (stripPis (σ := σ) n b).run s with
      | error e => rw [hq] at hrun; cases hrun
      | ok q =>
        obtain ⟨o, s''⟩ := q
        rw [hq] at hrun
        cases o with
        | none => cases hrun
        | some p =>
          cases hrun
          obtain ⟨-, hb, -⟩ := hk
          obtain ⟨hl', rfl⟩ := stripPis_live hwf n b p s'' hb hq
          exact ⟨hl', rfl⟩
    | _ => exact absurd hrun run_none_ne

theorem viewBind_run_lam {s : σ} {h t b : Handle} (hv : (IndCtx.store s).viewE? h = some (.lam t b)) :
    (viewBind (σ := σ) h).run s = .ok (some (t, b), s) := by
  simp only [viewBind, getStore, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_ok, ok_bind]
  rw [hv]; rfl

/-- **The body of `stripLams` is a live node** (the λ twin of `stripPis_live`). -/
theorem stripLams_live {s : σ} (hwf : (IndCtx.store s).WF) : ∀ (n : Nat) (h : Handle)
    (r : List Handle × Handle) (s' : σ), LiveE (IndCtx.store s) h →
    (stripLams (σ := σ) n h).run s = .ok (some r, s') → LiveE (IndCtx.store s) r.2 ∧ s' = s
  | 0, h, r, s', hl, hrun => by
    have e : (stripLams (σ := σ) 0 h).run s = .ok (some ([], h), s) := rfl
    rw [e] at hrun
    cases hrun
    exact ⟨hl, rfl⟩
  | n + 1, h, r, s', hl, hrun => by
    obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hl
    have hk := kids hwf hv
    rw [stripLams.eq_2, StateT.run_bind, tagOf_run hv, ok_bind] at hrun
    cases w with
    | lam t b =>
      simp only [tagE, beq_self_eq_true, ↓reduceIte] at hrun
      rw [StateT.run_bind, viewBind_run_lam hv, ok_bind] at hrun
      simp only [] at hrun
      rw [StateT.run_bind] at hrun
      cases hq : (stripLams (σ := σ) n b).run s with
      | error e => rw [hq] at hrun; cases hrun
      | ok q =>
        obtain ⟨o, s''⟩ := q
        rw [hq] at hrun
        cases o with
        | none => cases hrun
        | some p =>
          cases hrun
          obtain ⟨-, hb, -⟩ := hk
          obtain ⟨hl', rfl⟩ := stripLams_live hwf n b p s'' hb hq
          exact ⟨hl', rfl⟩
    | _ => exact absurd hrun run_none_ne

end Model

/-! ## The frame: the knot's cells, the knot's words and the room besides the arena and the top word -/

theorem b17_ac (A TOP M SR KR KW R1 R3 FR : SepProp) :
    ((A ∗ TOP) ∗ M) ∗ ((SR ∗ KR) ∗ KW ∗ (R1 ∗ R3 ∗ FR)) =
      ((A ∗ SR) ∗ KR) ∗ KW ∗ (R1 ∗ TOP ∗ R3 ∗ FR) ∗ emp ∗ M := by
  simp only [emp_sepConj, sepConj_assoc]
  simp only [sepConj_comm, sepConj_left_comm]

/-! ## The bridge -/

variable [XHost]

end ConLecheX86.Compose.Bridge.B17
