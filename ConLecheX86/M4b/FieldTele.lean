-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
module

public import ConLecheX86.M4b.Shim

@[expose] public section

namespace ConLecheX86.Model.Ind

open ConLecheX86.Model

variable {σ : Type} [IndCtx σ]

open ConLeche

def piBinders : Nat → Handle → AM σ (List Handle × Handle)
  | 0, _ => fail (.internal "fuel exhausted: piBinders")
  | fuel + 1, h => do
    if (← tagOf h) == ETag.forallE then
      match ← viewBind h with
      | none => failDanglingE
      | some (ty, b) => do
        let (bs, e) ← piBinders fuel b
        pure (ty :: bs, e)
    else pure ([], h)

end ConLecheX86.Model.Ind
