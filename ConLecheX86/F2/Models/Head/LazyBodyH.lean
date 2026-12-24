-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module
public import ConLecheX86.F2.Models.Head.LazyH

@[expose] public section

namespace ConLecheX86.Model.M3c

open ConLeche ConLeche.Cached

section Bodies

variable (eager : Bool) (k : KnotH) (fe : EnvV)
variable (PI : Nat → H → H → RM Bool) (LDS : Nat → H → H → RM DeltaStepH) (LR : Nat → H → H → RM LazyResH) (DL : Nat → H → H → RM Bool)

/-- **`defeqLazyGH` with the loop `LR`.** -/
def defeqLazyLH (depth : Nat) (a b : H) : RM Bool := do
  match ← quickDefEqH k depth a b with
  | some v => pure v
  | none =>
  if ← PI depth a b then pure true else
  let a' ← k.whnfCore true depth a
  let b' ← k.whnfCore true depth b
  match ← quickDefEqH k depth a' b' with
  | some v => pure v
  | none =>
  match ← LR depth a' b' with
  | .verdict v => pure v
  | .unknown a₁ b₁ =>
  if ← defeqProjPairGH k fe LDS depth a₁ b₁ then pure true else
  if !(← headIsProjH a₁) && !(← headIsProjH b₁) then
    defeqStuckH eager k fe depth a₁ b₁ else do
  let a₂ ← k.whnfCore false depth a₁
  let b₂ ← k.whnfCore false depth b₁
  if a₂ == a₁ && b₂ == b₁ then defeqStuckH eager k fe depth a₁ b₁
  else k.defeq depth a₂ b₂

/-- **`defeqBodyLH` with a lazy procedure `DL`.** -/
def defeqBodyLH (depth : Nat) (a b : H) : RM Bool := do
  if a == b then pure true else
  match ← ctorTargetForH fe eager a b with
  | some c => do
    let w ← k.whnf depth a
    match ← ctorHeadAgainstH fe c w with
    | some true => DL depth w b
    | some false => pure false
    | none => DL depth a b
  | none =>
  match ← ctorTargetForH fe eager b a with
  | some c => do
    let w ← k.whnf depth b
    match ← ctorHeadAgainstH fe c w with
    | some true => DL depth a w
    | some false => pure false
    | none => DL depth a b
  | none => DL depth a b

end Bodies

/-- The body, its functions given per flag and level record. -/
def defeqBodyLB (PI : Bool → KnotH → Nat → H → H → RM Bool) (LDS : Bool → KnotH → Nat → H → H → RM DeltaStepH) (LR : Bool → KnotH → Nat → H → H → RM LazyResH)
    (fe : EnvV) : Bool → KnotH → Nat → H → H → RM Bool :=
  fun eager k => defeqBodyLH eager k fe (defeqLazyLH eager k fe (PI eager k) (LDS eager k) (LR eager k))

/-- With the old loop it is the old body. -/
theorem defeqBodyLB_old (PI : Bool → KnotH → Nat → H → H → RM Bool) (LDS : Bool → KnotH → Nat → H → H → RM DeltaStepH) (fe : EnvV) :
    defeqBodyLB PI LDS (fun eager k depth a b => lazyDeltaReductionGH eager k fe (LDS eager k) depth defeqLoopFuel a b) fe = defeqBodyBG PI LDS fe := rfl

end ConLecheX86.Model.M3c
