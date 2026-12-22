import ConLecheX86.Prove.F11.DreadRead
import ConLecheX86.M4b.GenRec

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind

namespace ConLecheX86.Prove.F11.G4.P6

open ConLecheX86.Prove.F11.Dread (fvarTyP fvarTypeD_run)

variable {σ : Type} [IndCtx σ]

/-- **The binders of live handles are a read**: `fvarTypeD` of each, the state unchanged. -/
theorem binders_run (g : ClassGen) (s : σ) : ∀ (xs : List Handle),
    (∀ x ∈ xs, ((IndCtx.store s).viewE? x).isSome) →
    (xs.mapM g.binder).run s = .ok (xs.map (fvarTyP (IndCtx.store s)), s)
  | [], _ => rfl
  | x :: xs, h => by
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (h x (List.mem_cons_self ..))
    rw [List.mapM_cons, StateT.run_bind]
    rw [show (g.binder x).run s = (fvarTypeD (σ := σ) x).run s from rfl, fvarTypeD_run hw]
    show (do let bs ← (xs.mapM g.binder).run s; _) = _
    rw [binders_run g s xs (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    rfl

/-- A motive slot. -/
def isMot : ClassSlot → Bool
  | .motive _ => true
  | _ => false

/-- **The motive count** grows by one at a motive slot. -/
theorem motCount_succ (sls : List ClassSlot) (n : Nat) (hn : n < sls.length) :
    ((sls.take (n + 1)).filter isMot).length =
      ((sls.take n).filter isMot).length + (if isMot sls[n] then 1 else 0) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hn]
  simp only [Option.toList_some, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
  split <;> simp_all

/-- `find?` by name: the first constructor with the name. -/
theorem find_at (xs : List ClassCtor) (C j : Nat) (hj : j < xs.length)
    (hb : ∀ i (hi : i < j), (xs[i]'(Nat.lt_trans hi hj)).cv.name ≠ C) (he : xs[j].cv.name = C) :
    xs.find? (·.cv.name == C) = some xs[j] := by
  induction xs generalizing j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons x xs ih =>
    cases j with
    | zero => simp only [List.getElem_cons_zero] at he; simp [he]
    | succ j =>
      have h0 := hb 0 (Nat.succ_pos _)
      simp only [List.getElem_cons_zero] at h0
      rw [List.find?_cons_of_neg (by simpa using h0)]
      exact ih j (by simpa using hj) (fun i hi => by simpa using hb (i + 1) (by omega)) (by simpa using he)

theorem find_none (xs : List ClassCtor) (C : Nat) (hb : ∀ i (hi : i < xs.length), xs[i].cv.name ≠ C) :
    xs.find? (·.cv.name == C) = none := by
  rw [List.find?_eq_none]
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  simpa using hb i hi

end ConLecheX86.Prove.F11.G4.P6
