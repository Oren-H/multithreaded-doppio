-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLecheX86.Prove.F11.G4.P6Spec
import ConLecheX86.Prove.F11.G4.P6Model
open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.Prove.F11.G4.Part144.Mt

variable {σ : Type} [IndCtx σ]

/-! ## The recursive fields -/

/-- The model's `recs`: the recursive fields of `x` among the first `n`, in field order. -/
def recsUpto (x : ClassCtor) (n : Nat) : List (Nat × Nat × Nat) :=
  (List.range n).filterMap fun i =>
    match x.kinds.getD i .ordinary with
    | .recursive t tele => some (i, t, tele)
    | .ordinary => none

/-- The model's own list (`minorTy`'s `recs`). -/
abbrev recsOf (x : ClassCtor) : List (Nat × Nat × Nat) := recsUpto x x.nF

/-- One field at a time: a recursive field adds its entry, an ordinary field adds nothing. -/
theorem recsUpto_succ (x : ClassCtor) (n : Nat) :
    recsUpto x (n + 1) = recsUpto x n ++
      (match x.kinds.getD n .ordinary with
       | .recursive t tele => [(n, t, tele)]
       | .ordinary => []) := by
  unfold recsUpto
  rw [List.range_succ, List.filterMap_append]
  congr 1
  simp only [List.getD_eq_getElem?_getD, List.filterMap_cons, List.filterMap_nil]
  cases h : x.kinds[n]?.getD ClassField.ordinary <;> simp [h]

/-! ## The two equations of `ihsGo` -/

end ConLecheX86.Prove.F11.G4.Part144.Mt

namespace ConLecheX86.Prove.F11.G4.Part144.Mt

variable {σ : Type} [IndCtx σ]

/-! ## The model's steps -/

/-! ## The conclusion's invariant -/

/-! ## The field loop's invariant -/

end ConLecheX86.Prove.F11.G4.Part144.Mt
