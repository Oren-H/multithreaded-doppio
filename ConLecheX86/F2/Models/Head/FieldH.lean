module

public import ConLecheX86.F2.Models.Head.MaskH

@[expose] public section

namespace ConLecheX86.Model.M3c

open ConLeche ConLecheX86.Model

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

def askRowH (depth : Nat) (xy : List (H × H)) : List Nat → RM Bool
  | [] => pure true
  | j :: r =>
    match xy[j]? with
    | none => throw .exhausted
    | some (x, y) => do
      if x = y then askRowH depth xy r else
        if ← k.defeq depth x y then askRowH depth xy r else pure false

def projFieldMaskH (eager : Bool) (depth : Nat) (w : H) (xy : List (H × H)) : RM Bool := do
  if eager || !fe.ovl.isEmpty then projFieldTwoH k depth w w xy else
    match ConLecheX86.Link.rowR (← ConLecheX86.Link.Head.projMaskH fe w xy.length) with
    | none => projFieldTwoH k depth w w xy
    | some r => if ← askRowH k depth xy r then pure true else projFieldTwoH k depth w w xy

/-- **`proj_field`.** -/
def projFieldH (eager : Bool) (depth : Nat) (a b v : H) : RM (Option Bool) := do
  match ← projFnH v with
  | none => pure none
  | some (n, sn, i) =>
    let ha ← Red.appFn a
    let hb ← Red.appFn b
    let as ← Red.appArgs a
    let bs ← Red.appArgs b
    if ha = hb ∧ as.length = bs.length ∧ n < as.length ∧ as.length ≤ n + 16 then
      if (← ConLecheX86.Link.Head.lbrM a) ≠ 0 then pure none else
      if (← ConLecheX86.Link.Head.lbrM b) ≠ 0 then pure none else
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
              | some w => do let r ← projFieldMaskH k fe eager depth w (xs.zip ys); pure (some r)
              | none => if ← askPairsH k depth (xs.zip ys) then pure (some true) else pure none
          else
            match wf with
            | none => pure none
            | some w =>
              match ← projFieldOfH k fe depth g sn i with
              | some (some w') => do
                let r ← (if w = w' ∧ xs ≠ ys then projFieldMaskH k fe eager depth w (xs.zip ys) else projFieldTwoH k depth w w' (xs.zip ys))
                pure (some r)
              | _ => pure none
      | _, _ => pure none
    else pure none

end ConLecheX86.Model.M3c
