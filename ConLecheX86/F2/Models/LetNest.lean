module

public import ConLecheX86.F2.Models.Strict

@[expose] public section

namespace ConLecheX86.Model

open ConLeche
open ConLeche.Cached (peelFuel)

/-- The end of the nest: the body with all values put in, inferred. -/
def inferLetsLeafH (k : KnotH) (d : Nat) (t : H) (vs : Array H) : RM H := do
  let ob ← instListRevH t vs
  k.infer d ob

def inferLetsH (k : KnotH) (d : Nat) : Nat → H → Array H → RM H
  | fuel + 1, t, vs => do
    match ← viewE t with
    | .letE ty v b => do
      let tyo ← instListRevH ty vs
      let tty ← k.infer d tyo
      let _ ← ensureSortH k d tty
      let vo ← instListRevH v vs
      let tv ← k.infer d vo
      unless ← k.defeq d tv tyo do
        failE (.invalid "let value type mismatch")
      inferLetsH k d fuel b (vs.push vo)
    | _ => inferLetsLeafH k d t vs
  | 0, t, vs => inferLetsLeafH k d t vs

/-- **`infer_body` at a let, full grade**: the checks of the let, then the nest below it when there is one. -/
def inferLetH (k : KnotH) (d : Nat) (ty v b : H) : RM H := do
  let tty ← k.infer d ty
  let _ ← ensureSortH k d tty
  let tv ← k.infer d v
  unless ← k.defeq d tv ty do
    failE (.invalid "let value type mismatch")
  match ← viewE b with
  | .letE _ _ _ => inferLetsH k d peelFuel b #[v]
  | _ => do
    let ob ← inst1H b v
    k.infer d ob

end ConLecheX86.Model
