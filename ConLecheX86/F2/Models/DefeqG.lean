-- Follows con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE) in part.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module
public import ConLecheX86.M3c.Defeq

@[expose] public section

namespace ConLecheX86.Model.M3c

open ConLeche ConLeche.Cached

section Bodies

variable (eager : Bool) (k : KnotH) (fe : EnvV)
variable (PI : Nat → H → H → RM Bool) (LDS : Nat → H → H → RM DeltaStepH)

/-- `lazyDeltaReductionI`: the offset test, the Nat fold of `a` then `b` (under
`eager` or with both sides free of free variables), then one lazy-delta step; CoreC's own loop fuel. -/
def lazyDeltaReductionGH (depth : Nat) : Nat → H → H → RM LazyResH
  | 0, _, _ => throw .exhausted
  | n + 1, a, b => do
    match ← defeqOffsetH k fe depth a b with
    | some v => pure (.verdict v)
    | none =>
    let fa ← hasFvarH a
    let fb ← hasFvarH b
    let fold := eager || (!fa && !fb)
    match ← (if fold then reduceNatH k fe depth a else pure none) with
    | some a₂ => do
      let v ← k.defeq depth a₂ b
      pure (.verdict v)
    | none =>
    match ← (if fold then reduceNatH k fe depth b else pure none) with
    | some b₂ => do
      let v ← k.defeq depth a b₂
      pure (.verdict v)
    | none =>
    match ← LDS depth a b with
    | .cont a' b' => lazyDeltaReductionGH depth n a' b'
    | .eq => pure (.verdict true)
    | .diff => pure (.verdict false)
    | .unknown => pure (.unknown a b)

/-- `lazyDeltaProjReductionI`. -/
def lazyDeltaProjReductionGH (depth : Nat) (sn : H) (i : Nat) : Nat → H → H → RM Bool
  | 0, _, _ => throw .exhausted
  | n + 1, a, b => do
    match ← LDS depth a b with
    | .cont a' b' => lazyDeltaProjReductionGH depth sn i n a' b'
    | .eq => pure true
    | .diff | .unknown =>
      match ← reduceProjCoreH fe sn i a with
      | some x =>
        match ← reduceProjCoreH fe sn i b with
        | some y => k.defeq depth x y
        | none => k.defeq depth a b
      | none => k.defeq depth a b

/-- `defeqProjPairI`: two projections at the same slot. -/
def defeqProjPairGH (depth : Nat) (a b : H) : RM Bool := do
  match ← viewE a, ← viewE b with
  | .proj s₁ i₁ e₁, .proj s₂ i₂ e₂ =>
    if s₁ == s₂ && i₁ == i₂ then
      lazyDeltaProjReductionGH k fe LDS depth s₁ i₁ defeqLoopFuel e₁ e₂
    else pure false
  | _, _ => pure false
/-- `defeqLazyI`. -/
def defeqLazyGH (depth : Nat) (a b : H) : RM Bool := do
  match ← quickDefEqH k depth a b with
  | some v => pure v
  | none =>
  if ← PI depth a b then pure true else
  let a' ← k.whnfCore true depth a
  let b' ← k.whnfCore true depth b
  match ← quickDefEqH k depth a' b' with
  | some v => pure v
  | none =>
  match ← lazyDeltaReductionGH eager k fe LDS depth defeqLoopFuel a' b' with
  | .verdict v => pure v
  | .unknown a₁ b₁ =>
  if ← defeqProjPairGH k fe LDS depth a₁ b₁ then pure true else
  if !(← headIsProjH a₁) && !(← headIsProjH b₁) then
    defeqStuckH eager k fe depth a₁ b₁ else do
  let a₂ ← k.whnfCore false depth a₁
  let b₂ ← k.whnfCore false depth b₁
  if a₂ == a₁ && b₂ == b₁ then defeqStuckH eager k fe depth a₁ b₁
  else k.defeq depth a₂ b₂

/-- `defeqBodyI`: identity, the constructor shortcut with the RIGHT side as the
target first, then the left, else the lazy procedure. -/
def defeqBodyGH (depth : Nat) (a b : H) : RM Bool := do
  if a == b then pure true else
  match ← ctorTargetForH fe eager a b with
  | some c => do
    let w ← k.whnf depth a
    match ← ctorHeadAgainstH fe c w with
    | some true => defeqLazyGH eager k fe PI LDS depth w b
    | some false => pure false
    | none => defeqLazyGH eager k fe PI LDS depth a b
  | none =>
  match ← ctorTargetForH fe eager b a with
  | some c => do
    let w ← k.whnf depth b
    match ← ctorHeadAgainstH fe c w with
    | some true => defeqLazyGH eager k fe PI LDS depth a w
    | some false => pure false
    | none => defeqLazyGH eager k fe PI LDS depth a b
  | none => defeqLazyGH eager k fe PI LDS depth a b

end Bodies

def defeqBodyBG (PI : Bool → KnotH → Nat → H → H → RM Bool) (LDS : Bool → KnotH → Nat → H → H → RM DeltaStepH)
    (fe : EnvV) : Bool → KnotH → Nat → H → H → RM Bool :=
  fun eager k => defeqBodyGH eager k fe (PI eager k) (LDS eager k)

end ConLecheX86.Model.M3c
