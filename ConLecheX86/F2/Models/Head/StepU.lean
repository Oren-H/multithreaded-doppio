-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.F2.Models.Head.LazyH

@[expose] public section

namespace ConLecheX86.Model.M3c

open ConLeche ConLecheX86.Model

variable (eager : Bool) (k : KnotH) (fe : EnvV)
variable (UW : Nat → Option Nat → H → RM (Option (H × Nat)))

/-- **`lazy_delta_step`** over `UW`. -/
def lazyDeltaStepUH (depth : Nat) (a b : H) : RM DeltaStepH := do
  match ← unfoldableHeadH fe a, ← unfoldableHeadH fe b with
  | false, false => pure .unknown
  | true, false =>
    match ← Red.strOfListExpandH fe b a with
    | some b₂ => deltaQuickH k depth a b₂
    | none =>
    match ← tryUnfoldProjAppH k depth b with
    | some b₂ => deltaQuickH k depth a b₂
    | none =>
      match ← UW depth none a with
      | some (a₃, _) => deltaQuickH k depth a₃ b
      | none => pure .unknown
  | false, true =>
    match ← Red.strOfListExpandH fe a b with
    | some a₂ => deltaQuickH k depth a₂ b
    | none =>
    match ← tryUnfoldProjAppH k depth a with
    | some a₂ => deltaQuickH k depth a₂ b
    | none =>
      match ← UW depth none b with
      | some (b₃, _) => deltaQuickH k depth a b₃
      | none => pure .unknown
  | true, true => do
    let ha ← headHintH fe a
    let hb ← headHintH fe b
    if ReducibilityHint.lt hb ha then
      match ← UW depth none a with
      | some (a₃, _) => deltaQuickH k depth a₃ b
      | none => pure .unknown
    else if ReducibilityHint.lt ha hb then
      match ← UW depth none b with
      | some (b₃, _) => deltaQuickH k depth a b₃
      | none => pure .unknown
    else do
      let same ← sameConstHeadsH a b
      if ← (if ReducibilityHint.sameRegular ha hb && same then
          defeqSpineH eager k fe depth a b else pure false) then pure .eq
      else
        match ← UW depth none a with
        | none => pure .unknown
        | some (a₃, _) =>
          match ← UW depth none b with
          | none => pure .unknown
          | some (b₃, _) => deltaQuickH k depth a₃ b₃

end ConLecheX86.Model.M3c
