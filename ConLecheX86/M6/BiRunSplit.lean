module

public import ConLecheX86.M6.BiGhost

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Builtin

theorem runSteps_append (strs : List UInt8) :
    ∀ (ws₁ ws₂ : List Nat) (r : BiSt),
      runSteps strs (ws₁ ++ ws₂) r = (runSteps strs ws₁ r).bind (runSteps strs ws₂)
  | [], ws₂, r => by simp [runSteps]
  | w :: ws₁, ws₂, r => by
    simp only [List.cons_append, runSteps, Option.bind_eq_bind]
    cases stepH strs r (decStep w) with
    | none => rfl
    | some r' => exact runSteps_append strs ws₁ ws₂ r'

theorem runG_append (strs : List UInt8) :
    ∀ (ws₁ ws₂ : List Nat) (g : BG),
      runG strs (ws₁ ++ ws₂) g = (runG strs ws₁ g).bind (runG strs ws₂)
  | [], ws₂, g => by simp [runG]
  | w :: ws₁, ws₂, g => by
    simp only [List.cons_append, runG, Option.bind_eq_bind]
    cases stepG strs g (decStep w) with
    | none => rfl
    | some g' => exact runG_append strs ws₁ ws₂ g'

theorem take_succ_eq {ws : List Nat} {k : Nat} (hk : k < ws.length) :
    ws.take (k + 1) = ws.take k ++ [ws[k]] := by
  rw [List.take_succ, List.getElem?_eq_getElem hk]
  rfl

theorem runSteps_take_succ {strs : List UInt8} {ws : List Nat} {k : Nat} (hk : k < ws.length) (r : BiSt) :
    runSteps strs (ws.take (k + 1)) r =
      (runSteps strs (ws.take k) r).bind fun r' => stepH strs r' (decStep ws[k]) := by
  rw [take_succ_eq hk, runSteps_append]
  cases runSteps strs (ws.take k) r with
  | none => rfl
  | some r' =>
    simp only [Option.bind_some, runSteps, Option.bind_eq_bind]
    cases stepH strs r' (decStep ws[k]) <;> rfl

/-- **One more step of the ghost run.** -/
theorem runG_take_succ {strs : List UInt8} {ws : List Nat} {k : Nat} (hk : k < ws.length) (g : BG) :
    runG strs (ws.take (k + 1)) g =
      (runG strs (ws.take k) g).bind fun g' => stepG strs g' (decStep ws[k]) := by
  rw [take_succ_eq hk, runG_append]
  cases runG strs (ws.take k) g with
  | none => rfl
  | some g' =>
    simp only [Option.bind_some, runG, Option.bind_eq_bind]
    cases stepG strs g' (decStep ws[k]) <;> rfl

/-- A successful model run succeeded on every prefix and at every step. -/
theorem runSteps_prefix {strs : List UInt8} {ws : List Nat} {r r' : BiSt}
    (h : runSteps strs ws r = some r') {k : Nat} (hk : k < ws.length) :
    ∃ rk rk', runSteps strs (ws.take k) r = some rk ∧ stepH strs rk (decStep ws[k]) = some rk' ∧
      runSteps strs (ws.take (k + 1)) r = some rk' := by
  have hsplit : ws = ws.take (k + 1) ++ ws.drop (k + 1) := (List.take_append_drop _ _).symm
  rw [hsplit, runSteps_append] at h
  rw [runSteps_take_succ hk] at h ⊢
  cases h1 : runSteps strs (ws.take k) r with
  | none => rw [h1] at h; cases h
  | some rk =>
    rw [h1] at h
    simp only [Option.bind_some] at h ⊢
    cases h2 : stepH strs rk (decStep ws[k]) with
    | none => rw [h2] at h; cases h
    | some rk' => exact ⟨rk, rk', rfl, h2, rfl⟩

/-- A successful ghost run succeeded on every prefix and at every step. -/
theorem runG_prefix {strs : List UInt8} {ws : List Nat} {g g' : BG}
    (h : runG strs ws g = some g') {k : Nat} (hk : k < ws.length) :
    ∃ gk gk', runG strs (ws.take k) g = some gk ∧ stepG strs gk (decStep ws[k]) = some gk' ∧
      runG strs (ws.take (k + 1)) g = some gk' := by
  have hsplit : ws = ws.take (k + 1) ++ ws.drop (k + 1) := (List.take_append_drop _ _).symm
  rw [hsplit, runG_append] at h
  rw [runG_take_succ hk] at h ⊢
  cases h1 : runG strs (ws.take k) g with
  | none => rw [h1] at h; cases h
  | some gk =>
    rw [h1] at h
    simp only [Option.bind_some] at h ⊢
    cases h2 : stepG strs gk (decStep ws[k]) with
    | none => rw [h2] at h; cases h
    | some gk' => exact ⟨gk, gk', rfl, h2, rfl⟩

/-- **The pinned table's ghost run succeeds at every step** (from `biTable_ok`). -/
theorem biTable_steps {k : Nat} (hk : k < biSteps.length) :
    ∃ gk gk', runG biStrs (biSteps.take k) ⟨emptyG, []⟩ = some gk ∧
      stepG biStrs gk (decStep biSteps[k]) = some gk' := by
  have hT := biTable_ok
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hT
  obtain ⟨g, hg, -⟩ := hT
  obtain ⟨gk, gk', h1, h2, -⟩ := runG_prefix hg hk
  exact ⟨gk, gk', h1, h2⟩

end ConLecheX86.Link
