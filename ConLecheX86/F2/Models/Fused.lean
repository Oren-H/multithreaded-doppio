-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module
public import ConLecheX86.M3c.Defeq

@[expose] public section

namespace ConLecheX86.Model.M3c

open ConLeche ConLeche.Cached

def fusedTermH (e v : H) (args : List H) : RM H := do
  match args with
  | [] => pure v
  | _ :: _ =>
    match ← viewE v with
    | .lam _ body => do
      let st ← betaPeelH e body 0 args.toArray 1
      match st with
      | .cont e' => pure e'
      | .done e' => pure e'
    | _ => Red.mkAppN v args

def askConstValH (fe : EnvV) (h : H) : RM H := do
  match ← probeConstVal h with
  | some v => pure v
  | none => asks (constValH fe h)

/-- **`unfold_whnf_c(e, d)`**: `none` (rax 0) exactly where
`unfoldDefinitionH` answers `none` (the same tests in the same order: the spine head a const, its
declaration a definition, the level counts equal); otherwise the cheap weak-head step (`whnf_core(·, 1, d)`,
the knot's `whnfCore true` slot, entered at its entry by a tail jump) of `fusedTermH v args`. No memo of
its own: the const cache through `constValH` (`const_val_at`), the store's intern table through
`betaPeelH`/`Red.mkAppN`, and what the cheap weak-head step does. -/
def unfoldWhnfCH (k : KnotH) (fe : EnvV) (depth : Nat) (e : H) : RM (Option H) := do
  let hd ← Red.appFn e
  match ← viewE hd with
  | .const n us =>
    match ← findC fe n with
    | some (.defnInfo cv _ _) =>
      if (← lsLen us) = cv.lps.length then do
        let v ← constValH fe hd
        let args ← Red.appArgs e
        let a ← fusedTermH e v args
        let r ← k.whnfCore true depth a
        pure (some r)
      else pure none
    | _ => pure none
  | _ => pure none

/-- **The unfolding of `whnf`'s loop** (`whnf_core_ua`'s first half): `unfoldDefinitionH`'s tests in the same order, and
for a definition the term `fusedTermH v args`: where the value is a lambda, the peel's term and not `v a1 .. ak`. -/
def unfoldFusedH (fe : EnvV) (e : H) : RM (Option H) := do
  let hd ← Red.appFn e
  match ← viewE hd with
  | .const n us =>
    match ← findC fe n with
    | some (.defnInfo cv _ _) =>
      if (← lsLen us) = cv.lps.length then do
        let v ← askConstValH fe hd
        let args ← Red.appArgs e
        let a ← fusedTermH e v args
        pure (some a)
      else pure none
    | _ => pure none
  | _ => pure none

/-- `whnfLoopH` with the fused unfolding: the loop goes on with the peel's term. -/
def whnfLoopFH (k : KnotH) (fe : EnvV) (depth : Nat) : Nat → H → RM H
  | 0, _ => throw .exhausted
  | n + 1, e => do
    let e₁ ← k.whnfCore false depth e
    match ← reduceNatH k fe depth e₁ with
    | some e₂ =>
      if ← isLitH e₂ then pure e₂ else
        whnfLoopFH k fe depth n e₂
    | none =>
      match ← unfoldFusedH fe e₁ with
      | some e₂ => whnfLoopFH k fe depth n e₂
      | none => pure e₁

/-- The body of `whnf`: the loop with the fused unfolding at half of CoreC's fuel (`ownRounds`). -/
def whnfBodyFH (fe : EnvV) (_eager : Bool) (k : KnotH) : Nat → H → RM H :=
  fun depth e => whnfLoopFH k fe depth ConLecheX86.Link.RoundBudget.ownRounds e

section Bodies

variable (eager : Bool) (k : KnotH) (fe : EnvV)

def lazyDeltaStepFH (depth : Nat) (a b : H) : RM DeltaStepH := do
  match ← unfoldableHeadH fe a, ← unfoldableHeadH fe b with
  | false, false => pure .unknown
  | true, false =>
    match ← Red.strOfListExpandH fe b a with
    | some b₂ => deltaQuickH k depth a b₂
    | none =>
    match ← tryUnfoldProjAppH k depth b with
    | some b₂ => deltaQuickH k depth a b₂
    | none =>
      match ← unfoldWhnfCH k fe depth a with
      | some a₃ => deltaQuickH k depth a₃ b
      | none => pure .unknown
  | false, true =>
    match ← Red.strOfListExpandH fe a b with
    | some a₂ => deltaQuickH k depth a₂ b
    | none =>
    match ← tryUnfoldProjAppH k depth a with
    | some a₂ => deltaQuickH k depth a₂ b
    | none =>
      match ← unfoldWhnfCH k fe depth b with
      | some b₃ => deltaQuickH k depth a b₃
      | none => pure .unknown
  | true, true => do
    let ha ← headHintH fe a
    let hb ← headHintH fe b
    if ReducibilityHint.lt hb ha then
      match ← unfoldWhnfCH k fe depth a with
      | some a₃ => deltaQuickH k depth a₃ b
      | none => pure .unknown
    else if ReducibilityHint.lt ha hb then
      match ← unfoldWhnfCH k fe depth b with
      | some b₃ => deltaQuickH k depth a b₃
      | none => pure .unknown
    else do
      let same ← sameConstHeadsH a b
      if ← (if ReducibilityHint.sameRegular ha hb && same then
          defeqSpineH eager k fe depth a b else pure false) then pure .eq
      else
        match ← unfoldWhnfCH k fe depth a with
        | none => pure .unknown
        | some a₃ =>
          match ← unfoldWhnfCH k fe depth b with
          | none => pure .unknown
          | some b₃ => deltaQuickH k depth a₃ b₃

end Bodies

end ConLecheX86.Model.M3c
