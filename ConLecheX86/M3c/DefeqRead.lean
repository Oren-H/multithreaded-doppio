-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module
public import ConLecheX86.M3c.Whnf
public import ConLecheX86.M3c.PropRead

@[expose] public section

namespace ConLecheX86.Model.M3c

open ConLeche ConLeche.Cached

/-- con-leche `liftFueled`: an exhausted level comparison declines. -/
def liftFueledH {α : Type} : Option α → RM α
  | some a => pure a
  | none => throw .decline

/-- The head node of the spine, viewed. -/
@[inline] def headViewH (e : H) : RM NodeE := do viewE (← Red.appFn e)

/-- `headHintC`. -/
def headHintH (fe : EnvV) (e : H) : RM ReducibilityHint := do
  match ← headViewH e with
  | .const nm _ =>
    match ← findC fe nm with
    | some (.defnInfo _ _ hint) => pure hint
    | _ => pure .opaque
  | _ => pure .opaque

/-- `unfoldableHeadC`. -/
def unfoldableHeadH (fe : EnvV) (e : H) : RM Bool := do
  match ← headViewH e with
  | .const nm us =>
    match ← findC fe nm with
    | some (.defnInfo cv _ _) => pure ((← lsLen us) == cv.lps.length)
    | _ => pure false
  | _ => pure false

/-- `sameConstHeadsC`: two applications whose functions' spine heads are the same
constant name. -/
def sameConstHeadsH (a b : H) : RM Bool := do
  match ← viewE a, ← viewE b with
  | .app f₁ _, .app f₂ _ =>
    match ← headViewH f₁, ← headViewH f₂ with
    | .const n₁ _, .const n₂ _ => pure (n₁ == n₂)
    | _, _ => pure false
  | _, _ => pure false

/-- `etaCtorShapeC`. -/
def etaCtorShapeH (fe : EnvV) (e : H) : RM Bool := do
  match ← headViewH e with
  | .const c _ =>
    match ← findC fe c with
    | some (.ctorInfo _ cnP cnF _) => pure ((← Red.numArgs e) == cnP + cnF)
    | _ => pure false
  | _ => pure false

/-- `etaCtorPartialC`. -/
def etaCtorPartialH (fe : EnvV) (e : H) : RM (Option Nat) := do
  match ← headViewH e with
  | .const c _ =>
    match ← findC fe c with
    | some (.ctorInfo _ cnP cnF T) =>
      let n ← Red.numArgs e
      if n < cnP + cnF then
        match ← findC fe T with
        | some (.indInfo _ caps) =>
          match ← findTableC fe T with
          | some tbl =>
            if caps.eta = true ∧ tbl.ctor = c then pure (some (cnP + cnF - n)) else pure none
          | none => pure none
        | _ => pure none
      else pure none
    | _ => pure none
  | _ => pure none

def plainCtorH (fe : EnvV) (e : H) : RM Bool := do
  match ← headViewH e with
  | .const c us =>
    match fe.base.findH (← get).store c with
    | some (.ctorInfo cv cnP cnF T) =>
      if (← Red.numArgs e) = cnP + cnF ∧ (← lsLen us) = cv.lps.length then
        match fe.base.findH (← get).store T with
        | some (.indInfo _ caps) => pure (caps.neverZero && !caps.eta)
        | _ => pure false
      else pure false
    | _ => pure false
  | _ => pure false

/-- Both sides are such constructors: no pair for `stuckIrrel` (con-leche's six questions each answer no there). -/
def plainPairH (fe : EnvV) (a b : H) : RM Bool := do
  if ← plainCtorH fe a then plainCtorH fe b else pure false

/-- `recMajorEta`. -/
def recMajorEtaH (fe : EnvV) : List RecRuleH → RM Bool
  | [rl] => do
    match ← findC fe rl.ctor with
    | some (.ctorInfo _ _ _ T) =>
      match ← findC fe T with
      | some (.indInfo _ caps) => pure caps.eta
      | _ => pure false
    | _ => pure false
  | _ => pure false

/-- `recEtaPartialC`. -/
def recEtaPartialH (fe : EnvV) (e : H) : RM (Option Nat) := do
  match ← headViewH e with
  | .const c _ =>
    match ← findC fe c with
    | some (.recInfo _ mI _ isK rules) =>
      let n ← Red.numArgs e
      if n ≤ mI ∧ (isK = true ∨ (← recMajorEtaH fe rules) = true) then pure (some (mI + 1 - n))
      else pure none
    | _ => pure none
  | _ => pure none

/-- `Expr.ioNeutral`: the spine head is not a λ, a `let` or a `bvar`. -/
def ioNeutralH (e : H) : RM Bool := do
  match ← headViewH e with
  | .lam .. | .letE .. | .bvar _ => pure false
  | _ => pure true

/-- `Expr.isForallE`. -/
def isForallEH (e : H) : RM Bool := do
  match ← viewE e with
  | .forallE .. => pure true
  | _ => pure false

/-- `Expr.isNatZero`. -/
def isNatZeroH (fe : EnvV) (e : H) : RM Bool := do
  match ← viewE e with
  | .natLit 0 => pure true
  | .const c us =>
    if ← levelsNilQH us then pure (wkIs fe c .natZeroName) else pure false
  | _ => pure false

/-- `Expr.natPred?`: a nonzero literal's predecessor (a literal node, interned), or
`x` of `Nat.succ x` at no levels. -/
def natPredH? (fe : EnvV) (e : H) : RM (Option H) := do
  match ← viewE e with
  | .natLit (n + 1) => do
    let r ← mkNatLitH n
    pure (some r)
  | .app f x =>
    match ← viewE f with
    | .const c us =>
      if ← levelsNilQH us then
        if wkIs fe c .natSuccName then pure (some x) else pure none
      else pure none
    | _ => pure none
  | _ => pure none

/-- `Expr.headIsProj`. -/
def headIsProjH (e : H) : RM Bool := do
  match ← headViewH e with
  | .proj .. => pure true
  | _ => pure false

/-- `Expr.binderPair?`: two λs (`lam = true`) or two ∀s (`false`). -/
def binderPairH? (lam : Bool) (a b : H) : RM (Option (H × H × H × H)) := do
  match lam, ← viewE a, ← viewE b with
  | true, .lam t₁ b₁, .lam t₂ b₂ => pure (some (t₁, b₁, t₂, b₂))
  | false, .forallE t₁ b₁, .forallE t₂ b₂ => pure (some (t₁, b₁, t₂, b₂))
  | _, _, _ => pure none

/-- `ctorTargetC`. -/
def ctorTargetH (fe : EnvV) (e : H) : RM (Option H) := do
  if ← hasFvarH e then pure none else
  match ← headViewH e with
  | .const c _ =>
    match ← findC fe c with
    | some (.ctorInfo _ cnP cnF T) =>
      if !(wkIs fe T .natName) && (← Red.numArgs e) == cnP + cnF then
        match ← findC fe T with
        | some (.indInfo _ caps) =>
          if caps.neverZero && !caps.eta then pure (some c) else pure none
        | _ => pure none
      else pure none
    | _ => pure none
  | _ => pure none

/-- `ctorTargetForC`. -/
def ctorTargetForH (fe : EnvV) (eager : Bool) (o e : H) : RM (Option H) := do
  if eager || !(← hasFvarH o) then ctorTargetH fe e else pure none

/-- `ctorHeadAgainstC`. -/
def ctorHeadAgainstH (fe : EnvV) (c : H) (w : H) : RM (Option Bool) := do
  match ← headViewH w with
  | .const d _ =>
    if d == c then pure (some true) else
    match ← findC fe d with
    | some (.ctorInfo ..) => pure (some false)
    | _ => pure none
  | _ => pure none

/-- The `.proj T i b` nodes for the indices `is`, in order. -/
def projNodesH (T : H) (b : H) : List Nat → RM (List H)
  | [] => pure []
  | i :: rest => do
    let r ← mkProjH T i b
    let rs ← projNodesH T b rest
    pure (r :: rs)

end ConLecheX86.Model.M3c
