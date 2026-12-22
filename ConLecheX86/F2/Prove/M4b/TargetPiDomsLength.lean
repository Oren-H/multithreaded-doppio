import ConLecheX86.M4b.RecCheck
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Link.Ind
open_if_ns ConLecheX86.Link ConLecheX86.Link.Ind

/-- The `StateT`/`Except` bind inverted: an accepting composite is two accepting halves. -/
private theorem stBindOk {σ ε α β : Type} {m : StateT σ (Except ε) α} {f : α → StateT σ (Except ε) β}
    {s s' : σ} {v : β} (h : (m >>= f) s = .ok (v, s')) :
    ∃ a s1, m s = .ok (a, s1) ∧ f a s1 = .ok (v, s') := by
  simp only [bind, StateT.bind, Except.bind] at h
  split at h
  · cases h
  · rename_i p hp
    exact ⟨p.1, p.2, hp, h⟩

/-- **`targetPiDomsWith xs e` answers `some ds` only with one domain per handle of `xs`**: an
accepting run that answers a list of domains returns exactly `|xs|` of them. -/
theorem targetPiDomsWith_length {σ : Type} [IndCtx σ] :
    ∀ (xs : List Handle) (e : Handle) (s s' : σ) (ds : List Handle),
      targetPiDomsWithF2 xs e s = .ok (some ds, s') → ds.length = xs.length
  | [], _, _, _, _, h => by
    simp only [targetPiDomsWithF2, Pure.pure, StateT.pure] at h
    cases h; rfl
  | _ :: xs, _, _, _, _, h => by
    rw [targetPiDomsWithF2.eq_2] at h
    obtain ⟨_, _, -, h⟩ := stBindOk h
    split at h
    · obtain ⟨_, _, -, h⟩ := stBindOk h
      split at h
      · simp only [failDanglingE, ConLecheX86.Model.Ind.fail, throw, throwThe,
          MonadExceptOf.throw] at h
        cases h
      · obtain ⟨_, _, -, h⟩ := stBindOk h
        obtain ⟨_, _, ho, h⟩ := stBindOk h
        split at h
        · simp only [Pure.pure, StateT.pure] at h
          cases h
          simp only [List.length_cons, targetPiDomsWith_length xs _ _ _ _ ho]
        · simp only [Pure.pure, StateT.pure] at h
          cases h
    · simp only [Pure.pure, StateT.pure] at h
      cases h

end ConLecheX86.F2.Link.Ind
