import ConLecheX86.F2.Prove.F11.Iota.PartsAtModel
import ConLecheX86.F2.Prove.F11.G4.P4MajorsModel
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Iota.PA
open_if_ns ConLecheX86.F2.Prove.F11

variable (T : TierI)

/-- `spine_len`'s model: the store unchanged, the count is the arguments' (`getAppArgs`). -/
theorem spineLen_ok {σ σ' : RState} (hwf : σ.store.WF) {e : Handle} {n : Nat} {hd : Handle}
    (h : (do
      let h ← @getAppFn RState T.I coreWalkFuel e
      let as ← @getAppArgs RState T.I coreWalkFuel e
      pure (as.length, h) : RM (Nat × Handle)) σ = .ok ((n, hd), σ')) :
    σ' = σ ∧ ∃ args, @getAppArgs RState T.I coreWalkFuel e σ = .ok (args, σ) ∧ args.length = n ∧
      ∀ a ∈ args, LiveE σ.store a := by
  cases h1 : @getAppFn RState T.I coreWalkFuel e σ with
  | error err => rw [RM.bind_err h1] at h; cases h
  | ok p =>
    obtain ⟨f, σ1⟩ := p
    have e1 := G4.P4.getAppFn_inv T coreWalkFuel h1
    subst σ1
    rw [RM.bind_ok h1] at h
    cases h2 : @getAppArgs RState T.I coreWalkFuel e σ with
    | error err => rw [RM.bind_err h2] at h; cases h
    | ok q =>
      obtain ⟨as, σ2⟩ := q
      obtain ⟨e2, hl⟩ := G4.P4.getAppArgs_inv T hwf coreWalkFuel h2
      subst σ2
      rw [RM.bind_ok h2] at h
      change Except.ok ((as.length, f), σ) = Except.ok ((n, hd), σ') at h
      cases h
      exact ⟨rfl, as, rfl, rfl, hl⟩

end ConLecheX86.F2.Prove.F11.Iota.PA
