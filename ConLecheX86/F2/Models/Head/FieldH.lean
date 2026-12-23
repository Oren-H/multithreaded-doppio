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

variable (k : KnotH) (fe : EnvV)

/-- **The field of one structure** (`proj_field_of`): `none` where the head of `f` is no definition of the environment's table (a name without a
declaration number, which a constant of the overlay is too, is not looked up); `some none` where no field is taken. -/
def projFieldOfH (depth : Nat) (f sn : H) (i : Nat) : RM (Option (Option H)) := do
  let hd ← Red.appFn f
  match ← viewE hd with
  | .const n _ => do
    if (← get).store.declOf n = 0 then pure none else
      match ← findC fe n with
      | some (.defnInfo _ _ _) => do
        let p ← mkProjH sn i f
        let w ← k.whnfCore false depth p
        pure (some (if w = p then none else some w))
      | _ => pure none
  | _ => pure none

/-- The head of a structure is a definition of the environment's table (`proj_field_def`): it is read, nothing is asked. -/
def projFieldDefH (fe : EnvV) (f : H) : RM Bool := do
  let hd ← Red.appFn f
  match ← viewE hd with
  | .const n _ => do
    if (← get).store.declOf n = 0 then pure false else
      match ← findC fe n with
      | some (.defnInfo _ _ _) => pure true
      | _ => pure false
  | _ => pure false

/-- The arguments behind the two fields, made alternately. -/
def mkApp2H : H → H → List (H × H) → RM (H × H)
  | p, q, [] => pure (p, q)
  | p, q, (x, y) :: r => do
    let p' ← Red.mkApp p x
    let q' ← Red.mkApp q y
    mkApp2H p' q' r

/-- The comparison goes on with the two fields. -/
def projFieldTwoH (depth : Nat) (w w' : H) (xy : List (H × H)) : RM Bool := do
  let (p, q) ← mkApp2H w w' xy
  let a ← k.whnfCore false depth p
  let b ← k.whnfCore false depth q
  if a = b then pure true else k.defeq depth a b

/-- The arguments that differ are asked, the first one first. -/
def askPairsH (depth : Nat) : List (H × H) → RM Bool
  | [] => pure true
  | (x, y) :: r => do
    if x = y then askPairsH depth r else
      if ← k.defeq depth x y then askPairsH depth r else pure false

/-- **`proj_field`.** -/
def projFieldH (depth : Nat) (a b v : H) : RM (Option Bool) := do
  match ← projFnH v with
  | none => pure none
  | some (n, sn, i) =>
    let ha ← Red.appFn a
    let hb ← Red.appFn b
    let as ← Red.appArgs a
    let bs ← Red.appArgs b
    if ha = hb ∧ as.length = bs.length ∧ n < as.length ∧ as.length ≤ n + 16 then
      match as.drop (n - 1), bs.drop (n - 1) with
      | f :: xs, g :: ys => do
        if f = g ∧ xs = ys then pure none else
        if !(← projFieldDefH fe g) then pure none else
        match ← projFieldOfH k fe depth f sn i with
        | none => pure none
        | some wf =>
          if f = g then
            if xs = ys then pure (some true) else
              match wf with
              | some w => do let r ← projFieldTwoH k depth w w (xs.zip ys); pure (some r)
              | none => if ← askPairsH k depth (xs.zip ys) then pure (some true) else pure none
          else
            match wf with
            | none => pure none
            | some w =>
              match ← projFieldOfH k fe depth g sn i with
              | some (some w') => do let r ← projFieldTwoH k depth w w' (xs.zip ys); pure (some r)
              | _ => pure none
      | _, _ => pure none
    else pure none

end ConLecheX86.Model.M3c
