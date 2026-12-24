module

public import ConLecheX86.F2.Models.Fused

@[expose] public section

namespace ConLecheX86.Model.M3c

open ConLeche ConLecheX86.Model

/-- The value of a projection function, read off its node: the number of lambdas, and the structure name and the field number of the projection under them. The
count `fuel` is above the node's number. -/
def projFnGo : Nat → Nat → H → RM (Option (Nat × H × Nat))
  | 0, _, _ => throw .exhausted
  | fuel + 1, n, v => do
    match ← viewE v with
    | .lam _ b => projFnGo fuel (n + 1) b
    | .proj sn i e =>
      match ← viewE e with
      | .bvar 0 => pure (some (n, sn, i))
      | _ => pure none
    | _ => pure none

/-- The value of a projection function. -/
def projFnH (v : H) : RM (Option (Nat × H × Nat)) := projFnGo (v + 1) 0 v

end ConLecheX86.Model.M3c
