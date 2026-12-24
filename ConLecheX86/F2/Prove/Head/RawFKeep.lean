import ConLecheX86.F2.Prove.Head.RawF
import ConLecheX86.F2.Prove.Head.LrHKeep
import ConLecheX86.F2.Prove.F11.ExtKeep.HeadTyRaw

open Kraken.X64

open ConLecheX86.Model
open ConLecheX86.Prove.F11.EnvKeepRead ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.ExtKeep ConLecheX86.Prove.F11.ExtKeep.Knot
open ConLecheX86.F2.Prove.F7.Infer.Body.App (rawMtH)

namespace ConLecheX86.F2.Prove.Head

/-- **The match changes nothing.** -/
theorem kStateSame_rawMtH (fe : EnvV) (hd dom : Handle) (acc : Array Handle) (ta : Handle) : KStateSame (rawMtH fe hd dom acc ta) := by
  intro σ σ' r h
  unfold rawMtH at h
  split at h
  · split at h <;> (cases h; rfl)
  · cases h; rfl

/-- **The functions of the walk only let the store grow.** -/
theorem rawKeepX_rawF : ConLecheX86.F2.Prove.F11.ExtKeep.Infer.RawKeepX rawF where
  first := fun fe h => kExtKeep_of_stateSame (kStateSame_constTyFirst fe h)
  mark := fun h => kExtKeep_markConstTy h
  lr := fun fe h t acc => kExtKeep_lrH fe h t acc
  mt := fun fe h dom acc ta => kExtKeep_of_stateSame (kStateSame_rawMtH fe h dom acc ta)

end ConLecheX86.F2.Prove.Head
