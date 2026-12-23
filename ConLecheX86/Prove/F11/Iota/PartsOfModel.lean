import ConLecheX86.Prove.F11.Iota.PartsOfForms
import ConLecheX86.Prove.F11.G0.StripModel
import ConLecheX86.Prove.F11.G4T.MajorOfModel
import ConLecheX86.Prove.F5.Spine

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Iota.PartsOf

open ConLecheX86.Prove.F11

variable (T : TierI)

/-! ## The run cut at the strip -/

/-! ## The loop over the field domains -/

/-! ## The loop over the indices -/

/-! ## The rest -/

/-! ## The strip -/

open ConLecheX86.Prove.F11.G0.StripModel in
theorem stripP_facts {st : Store} (hwf : st.WF) : ∀ (k : Nat) {h : Handle}, LiveE st h →
    ∀ {tys : List Handle} {b : Handle}, stripP st 7 k h = some (tys, b) →
      tys.length = k ∧ LiveE st b ∧ ∀ t ∈ tys, LiveE st t
  | 0, h, hh, tys, b, hp => by
    simp only [stripP, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    exact ⟨rfl, hh, by simp⟩
  | k + 1, h, hh, tys, b, hp => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (show (st.viewE? h).isSome = true from hh)
    cases hb : bindT 7 v with
    | none => rw [stripP_ne hv hb] at hp; cases hp
    | some tb =>
      obtain ⟨t, b'⟩ := tb
      rw [stripP_bind hv hb] at hp
      have hk2 : (st.viewE? t).isSome = true ∧ (st.viewE? b').isSome = true := by
        rcases bindT_some hb with rfl | rfl
        · exact ⟨(ConLecheX86.Prove.F11.echild2 hwf hv (Or.inr (Or.inl rfl))).1,
            (ConLecheX86.Prove.F11.echild2 hwf hv (Or.inr (Or.inl rfl))).2.1⟩
        · exact ⟨(ConLecheX86.Prove.F11.echild2 hwf hv (Or.inr (Or.inr rfl))).1,
            (ConLecheX86.Prove.F11.echild2 hwf hv (Or.inr (Or.inr rfl))).2.1⟩
      cases hq : stripP st 7 k b' with
      | none => rw [hq] at hp; cases hp
      | some q =>
        rw [hq] at hp
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl⟩ := hp
        obtain ⟨h1, h2, h3⟩ := stripP_facts hwf k (h := b') hk2.2 (tys := q.1) (b := q.2) (by rw [hq])
        refine ⟨by simp [h1], h2, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hk2.1
        · exact h3 x hx

/-! ## The spine -/

open ConLecheX86.Prove.F5.Spine (appFnS_app appFnS_other appArgsAccS_app appArgsAccS_other numArgsS_app
  numArgsS_other app_kids)

/-- On a live node of a well-formed store the three spine readers answer. -/
theorem spine_some {st : Store} (hwf : st.WF) : ∀ (N : Nat) {h : Handle}, h < N → LiveE st h →
    ∀ (n : Nat) (acc : List Handle), (∃ k, Red.numArgsS st h n = some k) ∧
      (∃ r, Red.appArgsAccS st h acc = some r) ∧ ∃ f, Red.appFnS st h = some f
  | 0, _, hh, _, _, _ => absurd hh (Nat.not_lt_zero _)
  | N + 1, h, hh, hl, n, acc => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (show (st.viewE? h).isSome = true from hl)
    by_cases hap : ∃ f a, v = .app f a
    · obtain ⟨f, a, rfl⟩ := hap
      obtain ⟨hf, -, hfl, -⟩ := app_kids hwf hv
      obtain ⟨⟨k, hk⟩, ⟨r, hr⟩, ⟨g, hg⟩⟩ := spine_some hwf N (h := f) (by simp only [Handle] at *; omega) hfl
        (n + 1) (a :: acc)
      exact ⟨⟨k, by rw [numArgsS_app hv hf]; exact hk⟩, ⟨r, by rw [appArgsAccS_app hv hf]; exact hr⟩,
        ⟨g, by rw [appFnS_app hv hf]; exact hg⟩⟩
    · have hna : ∀ f a, v ≠ .app f a := fun f a e => hap ⟨f, a, e⟩
      exact ⟨⟨n, numArgsS_other hv hna n⟩, ⟨acc, appArgsAccS_other hv hna acc⟩, ⟨h, appFnS_other hv hna⟩⟩

end ConLecheX86.Prove.F11.Iota.PartsOf
