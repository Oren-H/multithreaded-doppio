import ConLecheX86.Prove.F7.Infer.Sig
import ConLecheX86.M3b.Runs
import ConLecheX86.M3a.RedBase
import ConLecheX86.M1.LinkInternAux
import ConLecheX86.M4a.WkBase
import ConLecheX86.M4a.Names

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F7.Infer.Body.LitEq

/-- A store function that returns the store unchanged: `runW` returns its value and the state unchanged. -/
theorem le_runW_hit {α : Type} {f : Store → Option (α × Store)} {σ : RState} {a : α}
    (hf : f σ.store = some (a, σ.store)) : Red.runW f σ = .ok (a, σ) := by
  delta Red.runW
  rw [RM.bind_ok (show (get : RM RState) σ = .ok (σ, σ) from rfl)]
  show (match f σ.store with
    | some (a, st') => ((set { σ with store := st' } : RM PUnit) >>= fun _ => (pure a : RM α))
    | none => (throw Stop.exhausted : RM α)) σ = _
  rw [hf]
  rfl

end ConLecheX86.Prove.F7.Infer.Body.LitEq
