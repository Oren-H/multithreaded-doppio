import ConLecheX86.Prove.F10.FrMainPure

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Prove.Store
open ConLecheX86.Prove.F10.FrMain (BiFlags)

namespace ConLecheX86.Compose.Supply.PartFlags

/-- **Every flagged name is live, from the well-known table alone.** `flagOf n ≠ 0` means `WkN.all` holds an
entry whose name is `n` (`flagOf` answers `0` otherwise), and `WKOK`'s `names` field decodes that entry's handle
to its name. No run, no store step, no table fact takes part. -/
theorem live_of_flagOf {st : Store} {wk : WK} (h : ConLecheX86.Link.WKOK st wk) {n : Name}
    (hn : ConLecheX86.Link.flagOf n ≠ 0) : ∃ hh : Handle, st.decodeN hh = some n := by
  unfold ConLecheX86.Link.flagOf at hn
  cases hfind : WkN.all.find? (fun k => k.name == n) with
  | none => rw [hfind] at hn; exact absurd rfl hn
  | some k =>
    have hk : k.name = n := by
      have hp := List.find?_some hfind
      simpa using hp
    exact ⟨wk.names.get k, by rw [← hk]; exact h.names k⟩

/-- **The ghost run of the pinned table succeeds**, from `biTable_ok`: the eleventh conjunct of `BiInit.ArgsOK` for a call whose table is the pinned one. -/
theorem runG_isSome : (ConLecheX86.Link.runG biStrs biSteps
    ⟨ConLecheX86.Link.emptyG, []⟩).isSome := by
  have h := ConLecheX86.Link.biTable_ok
  cases hr : ConLecheX86.Link.runG biStrs biSteps
      ⟨ConLecheX86.Link.emptyG, []⟩ with
  | none => rw [hr] at h; simp at h
  | some g => simp

end ConLecheX86.Compose.Supply.PartFlags
