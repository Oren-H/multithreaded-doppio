-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M4b.BlockShape
public import ConLecheX86.M4b.Shim

@[expose] public section

namespace ConLecheX86.Model.Ind

open ConLecheX86.Model

variable {σ : Type} [IndCtx σ]

open ConLeche

def blockLargeElimAllowed (p : BlockShape) (nested : Bool) : AM σ Bool := do
  let l ← readLevelM p.resSort
  if Level.isNeverZero l then pure true
  else
    let n := p.numCtors
    if nested then pure false
    else pure (p.large && p.k == 1 && (n == 0 || n == 1))

end ConLecheX86.Model.Ind
