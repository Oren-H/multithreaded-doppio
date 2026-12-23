-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M3c.Defeq

@[expose] public section

namespace ConLecheX86.Model.M3c

open ConLeche ConLeche.Cached

section Bodies

variable (k : KnotH) (fe : EnvV)

def propIrrelSH (depth : Nat) (a b : H) : RM Bool := do
  let pa ← proofPWLH fe a
  if notPWO pa then
    pure false
  else
  let pb ← proofPWLH fe b
  if notPWO pb then
    pure false
  else if isPWO pa && isPWO pb then
    pure true
  else
  let ta ← k.inferIO depth a
  let tta ← k.inferIO depth ta
  let wtta ← k.whnf depth tta
  match ← viewE wtta with
  | .sort uT => do
    let z ← levelZeroH
    let okA ← liftFueledH (← isEquivLH uT z)
    let tb ← k.inferIO depth b
    let ttb ← k.inferIO depth tb
    let wttb ← k.whnf depth ttb
    match ← viewE wttb with
    | .sort vT => do
      let z ← levelZeroH
      let okB ← liftFueledH (← isEquivLH vT z)
      pure (okA && okB)
    | _ => pure false
  | _ => pure false

end Bodies

end ConLecheX86.Model.M3c
