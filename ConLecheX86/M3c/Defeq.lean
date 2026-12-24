-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module
public import ConLecheX86.M3c.DefeqRead
public import ConLecheX86.M3a.CloseH

@[expose] public section

namespace ConLecheX86.Model.M3c

open ConLeche ConLeche.Cached

/-- `DeltaStep` on handles. -/
inductive DeltaStepH where
  | cont (a b : H)
  | eq
  | diff
  | unknown
  deriving DecidableEq, Repr, Inhabited

/-- `LazyRes` on handles. -/
inductive LazyResH where
  | verdict (v : Bool)
  | unknown (a b : H)
  deriving DecidableEq, Repr, Inhabited

section Bodies

variable (eager : Bool) (k : KnotH) (fe : EnvV)

/-- `defeqSpineI`: same constant head, same spine length, levels equivalent (an
exhausted comparison reads as `false` here, as CoreC), the arguments LAST TO FIRST. -/
def defeqSpineH (depth : Nat) (a b : H) : RM Bool := do
  match ← headViewH a with
  | .const n us =>
    match ← headViewH b with
    | .const n' us' => do
      let aargs ← Red.appArgs a
      let bargs ← Red.appArgs b
      if n = n' ∧ aargs.length = bargs.length then
        match ← isEquivLsH us us' with
        | some true => defEqListH fe eager k depth aargs.reverse bargs.reverse
        | _ => pure false
      else pure false
    | _ => pure false
  | _ => pure false

def propIrrelH (depth : Nat) (a b : H) : RM Bool := do
  let pa ← proofPWLH fe a
  let pb ← proofPWLH fe b
  if notPWO pa || notPWO pb then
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

/-- `structEtaCertWithI`. -/
def structEtaCertWithH (depth : Nat) (a b wtb : H) : RM Bool := do
  match ← headViewH a with
  | .const c us => do
    match ← findC fe c with
    | some (.ctorInfo cvc cnP cnF _) => do
      let aargs ← Red.appArgs a
      if aargs.length = cnP + cnF then
        match ← headViewH wtb with
        | .const T us' => do
          match ← findC fe T with
          | some (.indInfo cvT caps) => do
            match ← findTableC fe T with
            | some tbl => do
              let targs ← Red.appArgs wtb
              let nus' ← lsLen us'
              if caps.eta = true ∧ tbl.ctor = c ∧
                  targs.length = tbl.numParams ∧
                  nus' = cvT.lps.length ∧
                  cvc.lps = cvT.lps then do
                if ← liftFueledH (← isEquivLsH us us') then do
                  if ← defEqListH fe eager k depth (aargs.take tbl.numParams) targs then do
                    let projs ← M3c.projNodesH T b (List.range tbl.numFields)
                    defEqListH fe eager k depth (aargs.drop tbl.numParams) projs
                  else pure false
                else pure false
              else pure false
            | none => pure false
          | _ => pure false
        | _ => pure false
      else pure false
    | _ => pure false
  | _ => pure false

def structEtaFullH (depth : Nat) (a b : H) : RM Bool := do
  if ← etaCtorShapeH fe a then
    let tb ← k.inferIO depth b
    let wtb ← k.whnf depth tb
    structEtaCertWithH eager k fe depth a b wtb
  else pure false

/-- `structEtaExpandI`: open `n` binders of the type, applying both sides to the new
variable, then the full certificate under them. -/
def structEtaExpandH : Nat → Nat → H → H → H → RM Bool
  | 0, depth, a, b, _ => structEtaFullH eager k fe depth a b
  | n + 1, depth, a, b, t => do
    match ← viewE t with
    | .forallE dom body =>
      withOpen depth dom fun fv => do
        let body' ← Red.inst1 body fv
        let a' ← mkAppH a fv
        let b' ← mkAppH b fv
        structEtaExpandH n (depth + 1) a' b' body'
    | _ => pure false

/-- `structEtaCertI`. -/
def structEtaCertH (depth : Nat) (a b : H) : RM Bool := do
  if ← etaCtorShapeH fe a then structEtaFullH eager k fe depth a b else
  match ← etaCtorPartialH fe a with
  | some n =>
    if !(← ioNeutralH b) then pure false else do
    let ta ← k.inferIO depth a
    let tb ← k.inferIO depth b
    if ← k.defeq depth tb ta then structEtaExpandH eager k fe n depth a b ta
    else pure false
  | none => pure false

/-- `structUnitCertI`. -/
def structUnitCertH (depth : Nat) (a b : H) : RM Bool := do
  let ta ← k.inferIO depth a
  let wta ← k.whnf depth ta
  if (← isForallEH wta) && !(← ioNeutralH a) then pure false else
  if ← unitLikeLoopH fe eager k unitLikeFuel depth wta then do
    let tb ← k.inferIO depth b
    let wtb ← k.whnf depth tb
    if (← isForallEH wtb) && !(← ioNeutralH b) then pure false else
    k.defeq depth wta wtb
  else pure false

/-- `etaCertI`, at `.verified` (the body-type check is taken). -/
def etaCertH (depth : Nat) (ty₁ body₁ : H) (b : H) : RM Bool := do
  if !(← ioNeutralH b) then pure false else
  let tb ← k.inferIO depth b
  let wtb ← k.whnf depth tb
  match ← viewE wtb with
  | .forallE ty₂ cod₂ => do
    if ← k.defeq depth ty₂ ty₁ then
      withOpen depth ty₁ fun fv => do
        let b₁ ← Red.inst1 body₁ fv
        let ba ← mkAppH b fv
        unless ← k.defeq (depth + 1) b₁ ba do return false
        let t₁ ← k.infer (depth + 1) b₁
        let t₂ ← Red.inst1 cod₂ fv
        unless ← k.defeq (depth + 1) t₁ t₂ do return false
        pure true
    else pure false
  | _ => pure false

/-- `recEtaTeleI`, at `.verified` (the typing certificate is taken). -/
def recEtaTeleH : Nat → Nat → H → H → RM (Option H)
  | 0, depth, f, T => do
    match ← iotaRecAtH fe eager k depth f with
    | some e => do
      let te ← k.infer depth e
      if ← k.defeq depth te T then pure (some e)
      else pure none
    | none => pure none
  | n + 1, depth, f, T => do
    let w ← k.whnf depth T
    match ← viewE w with
    | .forallE dom body =>
      withOpen depth dom fun fv => do
        let body' ← Red.inst1 body fv
        let f' ← mkAppH f fv
        match ← recEtaTeleH n (depth + 1) f' body' with
        | some e => do
          let eAbs ← closeH depth [fv] e
          let r ← mkLamH dom eAbs
          pure (some r)
        | none => pure none
    | _ => pure none

/-- `recEtaCertI`. -/
def recEtaCertH (depth : Nat) (a b : H) : RM Bool := do
  if !(← ioNeutralH a) then pure false else
  match ← recEtaPartialH fe b with
  | some n => do
    let tb ← k.inferIO depth b
    match ← recEtaTeleH eager k fe n depth b tb with
    | some lam => k.defeq depth a lam
    | none => pure false
  | none => pure false

/-- `stuckIrrelI`: recursor η both ways, structure η both ways, unit-like, proof
irrelevance, in this order. Before them the machine's own question (`plainPairH`): two full constructors of plain families are no pair. -/
def stuckIrrelH (depth : Nat) (a b : H) : RM Bool := do
  if ← plainPairH fe a b then pure false
  else if ← recEtaCertH eager k fe depth a b then pure true
  else if ← recEtaCertH eager k fe depth b a then pure true
  else if ← structEtaCertH eager k fe depth a b then pure true
  else if ← structEtaCertH eager k fe depth b a then pure true
  else if ← structUnitCertH eager k fe depth a b then pure true
  else proofIrrelH fe eager k depth a b

/-- `defeqBindersInnerI`, at `.verified` (λ bodies' types compared). -/
def defeqBindersInnerH (lam : Bool) (depth : Nat) (b₁ b₂ : H) : RM Bool := do
  unless ← k.defeq (depth + 1) b₁ b₂ do return false
  if lam then do
    let t₁ ← k.infer (depth + 1) b₁
    let t₂ ← k.infer (depth + 1) b₂
    unless ← k.defeq (depth + 1) t₁ t₂ do return false
  pure true

/-- `defeqDomainI`: syntactically equal domains pass without opening. -/
def defeqDomainH (depth : Nat) (fvs : Array H) (ty₁ ty₂ dom₂ : H) : RM Bool :=
  if ty₁ == ty₂ then pure true else do
    let dom₁ ← Red.instRev ty₁ fvs
    k.defeq depth dom₁ dom₂

/-- `defeqBindersI`: the binder telescope, each variable taking the RIGHT domain and everything behind it asked under it; the
bodies compared once at the innermost level (or where `bindersFuel` runs out, as CoreC). -/
def defeqBindersH (lam : Bool) : Nat → Nat → Array H → H → H → H → H → RM Bool
  | fuel, depth, fvs, ty₁, body₁, ty₂, body₂ => do
    let dom₂ ← Red.instRev ty₂ fvs
    unless ← defeqDomainH k depth fvs ty₁ ty₂ dom₂ do return false
    withOpen depth dom₂ fun fv => do
      match fuel, ← binderPairH? lam body₁ body₂ with
      | fuel + 1, some (ty₁', body₁', ty₂', body₂') =>
        defeqBindersH lam fuel (depth + 1) (fvs.push fv) ty₁' body₁' ty₂' body₂'
      | _, _ => do
        let b₁ ← Red.instRev body₁ (fvs.push fv)
        let b₂ ← Red.instRev body₂ (fvs.push fv)
        defeqBindersInnerH k lam depth b₁ b₂

/-- `quickDefEqI`. -/
def quickDefEqH (depth : Nat) (a b : H) : RM (Option Bool) :=
  if a == b then pure (some true) else do
  match ← viewE a, ← viewE b with
  | .sort u, .sort v => do
    let ok ← liftFueledH (← isEquivLH u v)
    pure (some ok)
  | .natLit n₁, .natLit n₂ => pure (some (n₁ == n₂))
  | .strLit s₁, .strLit s₂ => pure (some (s₁ == s₂))
  | .natLit _, .strLit _ => pure (some false)
  | .strLit _, .natLit _ => pure (some false)
  | .forallE ty₁ body₁, .forallE ty₂ body₂ => do
    let ok ← defeqBindersH k false bindersFuel depth #[] ty₁ body₁ ty₂ body₂
    pure (some ok)
  | .lam ty₁ body₁, .lam ty₂ body₂ => do
    let ok ← defeqBindersH k true bindersFuel depth #[] ty₁ body₁ ty₂ body₂
    pure (some ok)
  | _, _ => pure none

/-- `defeqOffsetI`. -/
def defeqOffsetH (depth : Nat) (a b : H) : RM (Option Bool) := do
  if (← isNatZeroH fe a) && (← isNatZeroH fe b) then pure (some true) else
  if (← isLitH a) && (← isLitH b) then pure none else
  match ← natPredH? fe a, ← natPredH? fe b with
  | some x, some y => do
    let ok ← k.defeq depth x y
    pure (some ok)
  | _, _ => pure none

/-- `tryUnfoldProjAppI`: a projection-headed term through the FULL whnfCore. -/
def tryUnfoldProjAppH (depth : Nat) (e : H) : RM (Option H) := do
  if ← headIsProjH e then do
    let e' ← k.whnfCore false depth e
    if e' == e then pure none else pure (some e')
  else pure none

/-- `deltaQuickI`. -/
def deltaQuickH (depth : Nat) (a b : H) : RM DeltaStepH := do
  match ← quickDefEqH k depth a b with
  | some true => pure .eq
  | some false => pure .diff
  | none => pure (.cont a b)

/-- `lazyDeltaStepI`: which side unfolds, by the unfoldable heads and their hints;
with one side unfoldable, first the old string-literal rule on the other side (`strOfListExpand`), then a
projection application there; the same-head spine shortcut only at equal REGULAR hints. -/
def lazyDeltaStepH (depth : Nat) (a b : H) : RM DeltaStepH := do
  match ← unfoldableHeadH fe a, ← unfoldableHeadH fe b with
  | false, false => pure .unknown
  | true, false =>
    match ← Red.strOfListExpandH fe b a with
    | some b₂ => deltaQuickH k depth a b₂
    | none =>
    match ← tryUnfoldProjAppH k depth b with
    | some b₂ => deltaQuickH k depth a b₂
    | none =>
      match ← unfoldDefinitionH fe a with
      | some a₂ => do
        let a₃ ← k.whnfCore true depth a₂
        deltaQuickH k depth a₃ b
      | none => pure .unknown
  | false, true =>
    match ← Red.strOfListExpandH fe a b with
    | some a₂ => deltaQuickH k depth a₂ b
    | none =>
    match ← tryUnfoldProjAppH k depth a with
    | some a₂ => deltaQuickH k depth a₂ b
    | none =>
      match ← unfoldDefinitionH fe b with
      | some b₂ => do
        let b₃ ← k.whnfCore true depth b₂
        deltaQuickH k depth a b₃
      | none => pure .unknown
  | true, true => do
    let ha ← headHintH fe a
    let hb ← headHintH fe b
    if ReducibilityHint.lt hb ha then
      match ← unfoldDefinitionH fe a with
      | some a₂ => do
        let a₃ ← k.whnfCore true depth a₂
        deltaQuickH k depth a₃ b
      | none => pure .unknown
    else if ReducibilityHint.lt ha hb then
      match ← unfoldDefinitionH fe b with
      | some b₂ => do
        let b₃ ← k.whnfCore true depth b₂
        deltaQuickH k depth a b₃
      | none => pure .unknown
    else do
      let same ← sameConstHeadsH a b
      if ← (if ReducibilityHint.sameRegular ha hb && same then
          defeqSpineH eager k fe depth a b else pure false) then pure .eq
      else
        match ← unfoldDefinitionH fe a, ← unfoldDefinitionH fe b with
        | some a₂, some b₂ => do
          let a₃ ← k.whnfCore true depth a₂
          let b₃ ← k.whnfCore true depth b₂
          deltaQuickH k depth a₃ b₃
        | _, _ => pure .unknown

/-- `lazyDeltaReductionI`: the offset test, the Nat fold of `a` then `b` (under
`eager` or with both sides free of free variables), then one lazy-delta step; CoreC's own loop fuel. -/
def lazyDeltaReductionH (depth : Nat) : Nat → H → H → RM LazyResH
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
    match ← lazyDeltaStepH eager k fe depth a b with
    | .cont a' b' => lazyDeltaReductionH depth n a' b'
    | .eq => pure (.verdict true)
    | .diff => pure (.verdict false)
    | .unknown => pure (.unknown a b)

/-- `lazyDeltaProjReductionI`. -/
def lazyDeltaProjReductionH (depth : Nat) (sn : H) (i : Nat) : Nat → H → H → RM Bool
  | 0, _, _ => throw .exhausted
  | n + 1, a, b => do
    match ← lazyDeltaStepH eager k fe depth a b with
    | .cont a' b' => lazyDeltaProjReductionH depth sn i n a' b'
    | .eq => pure true
    | .diff | .unknown =>
      match ← reduceProjCoreH fe sn i a with
      | some x =>
        match ← reduceProjCoreH fe sn i b with
        | some y => k.defeq depth x y
        | none => k.defeq depth a b
      | none => k.defeq depth a b

/-- `defeqProjPairI`: two projections at the same slot. -/
def defeqProjPairH (depth : Nat) (a b : H) : RM Bool := do
  match ← viewE a, ← viewE b with
  | .proj s₁ i₁ e₁, .proj s₂ i₂ e₂ =>
    if s₁ == s₂ && i₁ == i₂ then
      lazyDeltaProjReductionH eager k fe depth s₁ i₁ defeqLoopFuel e₁ e₂
    else pure false
  | _, _ => pure false

/-- Are two variables' nodes one variable: a named one (its number counts binders of its type) by its node, a block's own by its number. -/
def sameVar (a b : H) (i j : Nat) : Bool := if i < 2 ^ 29 then i == j else a == b

/-- `defeqStuckI`: the arms in CoreC's order; every failing arm ends in `stuckIrrelH`. -/
def defeqStuckH (depth : Nat) (a b : H) : RM Bool := do
  match ← viewE a, ← viewE b with
  | .fvar i _, .fvar j _ =>
    if sameVar a b i j then pure true
    else stuckIrrelH eager k fe depth a b
  | .const n us, .const n' us' =>
    if n = n' then do
      if ← liftFueledH (← isEquivLsH us us') then
        pure true
      else stuckIrrelH eager k fe depth a b
    else stuckIrrelH eager k fe depth a b
  | .app _ _, .app _ _ => do
    let as₁ ← Red.appArgs a
    let as₂ ← Red.appArgs b
    if as₁.length = as₂.length then do
      let h₁ ← Red.appFn a
      let h₂ ← Red.appFn b
      if ← k.defeq depth h₁ h₂ then do
        if ← defEqListH fe eager k depth as₁ as₂ then pure true
        else stuckIrrelH eager k fe depth a b
      else stuckIrrelH eager k fe depth a b
    else stuckIrrelH eager k fe depth a b
  | .lam ty₁ body₁, _ => do
    if ← etaCertH k depth ty₁ body₁ b then pure true
    else stuckIrrelH eager k fe depth a b
  | _, .lam ty₂ body₂ => do
    if ← etaCertH k depth ty₂ body₂ a then pure true
    else stuckIrrelH eager k fe depth a b
  | _, _ => stuckIrrelH eager k fe depth a b

/-- `defeqLazyI`. -/
def defeqLazyH (depth : Nat) (a b : H) : RM Bool := do
  match ← quickDefEqH k depth a b with
  | some v => pure v
  | none =>
  if ← propIrrelH k fe depth a b then pure true else
  let a' ← k.whnfCore true depth a
  let b' ← k.whnfCore true depth b
  match ← quickDefEqH k depth a' b' with
  | some v => pure v
  | none =>
  match ← lazyDeltaReductionH eager k fe depth defeqLoopFuel a' b' with
  | .verdict v => pure v
  | .unknown a₁ b₁ =>
  if ← defeqProjPairH eager k fe depth a₁ b₁ then pure true else
  if !(← headIsProjH a₁) && !(← headIsProjH b₁) then
    defeqStuckH eager k fe depth a₁ b₁ else do
  let a₂ ← k.whnfCore false depth a₁
  let b₂ ← k.whnfCore false depth b₁
  if a₂ == a₁ && b₂ == b₁ then defeqStuckH eager k fe depth a₁ b₁
  else k.defeq depth a₂ b₂

/-- `defeqBodyI`: identity, the constructor shortcut with the RIGHT side as the
target first, then the left, else the lazy procedure. -/
def defeqBodyH (depth : Nat) (a b : H) : RM Bool := do
  if a == b then pure true else
  match ← ctorTargetForH fe eager a b with
  | some c => do
    let w ← k.whnf depth a
    match ← ctorHeadAgainstH fe c w with
    | some true => defeqLazyH eager k fe depth w b
    | some false => pure false
    | none => defeqLazyH eager k fe depth a b
  | none =>
  match ← ctorTargetForH fe eager b a with
  | some c => do
    let w ← k.whnf depth b
    match ← ctorHeadAgainstH fe c w with
    | some true => defeqLazyH eager k fe depth a w
    | some false => pure false
    | none => defeqLazyH eager k fe depth a b
  | none => defeqLazyH eager k fe depth a b

end Bodies

def defeqBodyB (fe : EnvV) : Bool → KnotH → Nat → H → H → RM Bool :=
  fun eager k => defeqBodyH eager k fe

end ConLecheX86.Model.M3c
