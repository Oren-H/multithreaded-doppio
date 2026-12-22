module

public import ConLecheX86.M2.Facts

public section

namespace ConLecheX86.Link.Kept

open ConLeche ConLeche.Verify ConLecheX86.Model

theorem envExt_refl {E : Env} (hS : StoredFactsT E) : EnvExtT E E :=
  ⟨fun _ _ h => h, fun _ _ => rfl, hS⟩

theorem envExt_trans {E₁ E₂ E₃ : Env} (h₁ : EnvExtT E₁ E₂) (h₂ : EnvExtT E₂ E₃) : EnvExtT E₁ E₃ :=
  ⟨fun n ci h => h₂.find n ci (h₁.find n ci h),
   fun T hT => by
     have hT₂ : (E₂.find? T).isSome = true := by rw [ExtT.EnvExt.find_of_isSome h₁ hT]; exact hT
     rw [h₂.table T hT₂, h₁.table T hT],
   h₁.facts⟩

/-- **Fresh names and fresh tables extend the environment** (each temporary environment of a
block's check is of this form over the prefix). -/
theorem envExt_pushDelta {E : Env} {L : List ConstantInfo} {Q : List ProjTable}
    (hS : StoredFactsT E) (hL : ∀ c ∈ L, E.find? c.name = none)
    (hQ : ∀ t ∈ Q, E.find? t.structName = none) : EnvExtT E (E.pushDelta L Q) := by
  have hf : ∀ n ci, E.find? n = some ci → (E.pushDelta L Q).find? n = some ci := by
    intro n ci h
    rw [find?_pushDelta_of_not (fun c hc he => by rw [← he, hL c hc] at h; exact nomatch h)]
    exact h
  refine ⟨hf, fun T hT => ?_, hS⟩
  have hfT : (E.pushDelta L Q).find? T = E.find? T := by
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hT
    rw [hci]; exact hf T ci hci
  have hQ' : ∀ t ∈ Q, t.structName ≠ T := by
    intro t ht he; rw [← he, hQ t ht] at hT; exact nomatch hT
  unfold Env.findTable?
  rw [hfT]
  split
  · simp only [Env.pushDelta, List.find?_append]
    rw [List.find?_eq_none.mpr (fun t ht he => hQ' t (List.mem_reverse.mp ht) (by simpa using he))]
    rfl
  · next hn => exact absurd hT hn

/-- **Entry-point form for any extension**: a result made at `E` on a key resolving at `E` is the
result at `T`, errors included. -/
theorem kept_of_ext {E T : Env} (hx : EnvExtT E T) (mode : CheckMode) (eager : Bool) :
    KRT E (pureFns mode eager T) (pureFns mode eager E) :=
  knot_extT mode hx eager

end ConLecheX86.Link.Kept
