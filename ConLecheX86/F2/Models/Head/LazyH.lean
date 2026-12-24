-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.F2.Models.Head.FieldH
public import ConLecheX86.F2.Models.DefeqG

@[expose] public section

namespace ConLecheX86.Model.M3c

open ConLeche ConLecheX86.Model

/-- What one step of the loop gives: the pair to go on with, or the loop's answer, each with the number of rounds of con-leche's loop that it takes beyond the
step's own; or nothing to unfold. -/
inductive LazyStepH where
  | cont (a b : H) (j : Nat)
  | done (v : Bool) (j : Nat)
  | unknown

/-- The rank of a hint: what the text compares. -/
def hintRank : ReducibilityHint → Nat
  | .abbrev => 2 * 2 ^ 32
  | .regular h => 2 ^ 32 + h
  | _ => 1

/-- The names with an operation's number (8 to 27): con-leche's `natOpName`. -/
def codedNames : List WkN := [.natPredName, .natAddName, .natSubName, .natMulName, .natPowName, .natBeqName, .natBleName, .natDivName, .natModName, .natGcdName,
  .natLandName, .natLorName, .natXorName, .natShiftLeftName, .natShiftRightName, .byteArraySizeName, .byteArrayGetAsNatName, .uint8OfNatName, .stringOfListName,
  .charOfNatName]

/-- **A name's number is one of an operation's**: the test of two bits in the name's node. -/
def codedH (fe : EnvV) (n : H) : Bool := codedNames.any (wkIs fe n)

variable (eager : Bool) (k : KnotH) (fe : EnvV)
variable (UW : Nat → Option Nat → H → RM (Option (H × Nat)))
variable (coded : H → Bool)

/-- The quick test behind an unfolding. -/
def lazyQuickH (depth j : Nat) (a b : H) : RM LazyStepH := do
  match ← quickDefEqH k depth a b with
  | some v => pure (.done v j)
  | none => pure (.cont a b j)

/-- **The limit for unfolding one side again**, the other side being `o` with `r` in front: `r` where `o` is an application that none of the questions between
two unfoldings can answer, else `none`. -/
def limitH (r : Nat) (o : H) : RM (Option Nat) := do
  match ← viewE o with
  | .app _ _ => do
    match ← headViewH o with
    | .const n us => do
      if (wkIs fe n .natSuccName && (← levelsNilQH us)) || coded n then pure none else pure (some r)
    | _ => pure (some r)
  | _ => pure none

/-- The first side is unfolded. -/
def lazyUnfoldA (depth : Nat) (lim : Option Nat) (a b : H) : RM LazyStepH := do
  match ← UW depth lim a with
  | some (a', j) => lazyQuickH k depth j a' b
  | none => pure .unknown

/-- The second side is unfolded. -/
def lazyUnfoldB (depth : Nat) (lim : Option Nat) (a b : H) : RM LazyStepH := do
  match ← UW depth lim b with
  | some (b', j) => lazyQuickH k depth j a b'
  | none => pure .unknown

/-- **One step of `lazy_delta`.** -/
def lazyStepH (depth : Nat) (a b : H) : RM LazyStepH := do
  match ← unfoldableHeadH fe a, ← unfoldableHeadH fe b with
  | false, false => pure .unknown
  | true, false =>
    match ← Red.strOfListExpandH fe b a with
    | some b₂ => lazyQuickH k depth 0 a b₂
    | none =>
    match ← tryUnfoldProjAppH k depth b with
    | some b₂ => lazyQuickH k depth 0 a b₂
    | none => do lazyUnfoldA k UW depth (← limitH fe coded 0 b) a b
  | false, true =>
    match ← Red.strOfListExpandH fe a b with
    | some a₂ => lazyQuickH k depth 0 a₂ b
    | none =>
    match ← tryUnfoldProjAppH k depth a with
    | some a₂ => lazyQuickH k depth 0 a₂ b
    | none => do lazyUnfoldB k UW depth (← limitH fe coded 0 a) a b
  | true, true => do
    let ha ← headHintH fe a
    let hb ← headHintH fe b
    if ReducibilityHint.lt hb ha then do
      lazyUnfoldA k UW depth (← limitH fe coded (hintRank hb) b) a b
    else if ReducibilityHint.lt ha hb then do
      lazyUnfoldB k UW depth (← limitH fe coded (hintRank ha) a) a b
    else do
      let same ← sameConstHeadsH a b
      if ← (if ReducibilityHint.sameRegular ha hb && same then defeqSpineH eager k fe depth a b else pure false) then pure (.done true 0)
      else
        let ga ← Red.appFn a
        let gb ← Red.appFn b
        match ← (if ga = gb then headLamValueH fe ga else pure none) with
        | some v =>
          match ← projFieldH k fe eager depth a b v with
          | some r => pure (.done r 1)
          | none => both depth a b
        | none => both depth a b
where
  headLamValueH (fe : EnvV) (g : H) : RM (Option H) := do
    match ← viewE g with
    | .const n _ =>
      match ← findC fe n with
      | some (.defnInfo _ v _) =>
        match ← viewE v with
        | .lam _ _ => pure (some v)
        | _ => pure none
      | _ => pure none
    | _ => pure none
  /-- Both sides are unfolded, each once. -/
  both (depth : Nat) (a b : H) : RM LazyStepH := do
    match ← UW depth none a with
    | none => pure .unknown
    | some (a₃, _) =>
      match ← UW depth none b with
      | none => pure .unknown
      | some (b₃, _) => lazyQuickH k depth 0 a₃ b₃

/-- **`lazy_delta`**: the loop, its rounds lowered by every unfolding. -/
def lazyLoopH (depth : Nat) : Nat → H → H → RM LazyResH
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
    match ← lazyStepH eager k fe UW coded depth a b with
    | .cont a' b' j => if j ≤ n then lazyLoopH depth (n - j) a' b' else throw .exhausted
    | .done v j => if j ≤ n then pure (.verdict v) else throw .exhausted
    | .unknown => pure (.unknown a b)
termination_by n => n
decreasing_by omega

end ConLecheX86.Model.M3c
