-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M3a.IotaOps
public import ConLecheX86.M3a.OpenH

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

namespace Red

/-- con-leche `liftFueled "level comparison"`: `none` (the level comparison's own fuel ran out) is
a decline. -/
@[inline] def fueled : Option Bool → RM Bool
  | some b => pure b
  | none => throw .decline

/-- The level `zero` (interned; con-leche's `Level.zero`). -/
@[inline] def zeroL : RM Handle := runW (·.mkLZero)

/-- `Expr.piResult` on handles (the body of a syntactic ∀ telescope; children are smaller handles
under `WF`). -/
def piResultS (st : Store) (h : Handle) : Option Handle :=
  match st.viewE? h with
  | some (.forallE _ b) => if b < h then piResultS st b else none
  | some _ => some h
  | none => none
termination_by h

end Red

open Red

/-- con-leche `defEqListI`: pairwise `defeq`, left to right, stopping at the
first `false`; lists of different lengths are not equal. -/
def defEqListH (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat) :
    List Handle → List Handle → RM Bool
  | [], [] => pure true
  | a :: as, b :: bs => do
    if ← k.defeq d a b then defEqListH fe eager k d as bs
    else pure false
  | _, _ => pure false

/-- con-leche `proofIrrelI`: both sides' io types' io types head-normalize to a
sort equivalent to `Prop` (the `a` side first, completely). -/
def proofIrrelH (_fe : EnvV) (_eager : Bool) (k : KnotH) (d : Nat) (a b : Handle) : RM Bool := do
  let ta ← k.inferIO d a
  let tta ← k.inferIO d ta
  let wtta ← k.whnf d tta
  match ← view wtta with
  | .sort uT => do
    let z ← zeroL
    let okA ← fueled (← isEquivLH uT z)
    let tb ← k.inferIO d b
    let ttb ← k.inferIO d tb
    let wttb ← k.whnf d ttb
    match ← view wttb with
    | .sort vT => do
      let z ← zeroL
      let okB ← fueled (← isEquivLH vT z)
      pure (okA && okB)
    | _ => pure false
  | _ => pure false

/-- con-leche `isPropTypeI`: `T`'s io type head-normalizes to a sort equivalent
to `Prop`. -/
def isPropTypeH (_fe : EnvV) (_eager : Bool) (k : KnotH) (d : Nat) (T : Handle) : RM Bool := do
  let tt ← k.inferIO d T
  let w ← k.whnf d tt
  match ← view w with
  | .sort u => do
    let z ← zeroL
    fueled (← isEquivLH u z)
  | _ => pure false

/-- con-leche `unitLikeShapeF fe w` on handles: `w` is an instance of a stored η
family (at its own number of levels, applied to exactly its table's parameters); the constructor's
type at the instance's levels, under the parameters' ∀s, the parameters substituted (one bulk
substitution), and the field count. The level instantiation is the walk `Red.instLPH`. -/
def unitLikeShapeH (fe : EnvV) (w : Handle) : RM (Option (Handle × Nat)) := do
  match ← view (← appFn w) with
  | .const S us =>
    match ← findC fe S with
    | some (.indInfo cvS caps) =>
      let nus ← lsLen us
      if caps.eta = true ∧ nus = cvS.lps.length then
        match ← findTable fe S with
        | some tbl =>
          let args ← appArgs w
          if args.length = tbl.numParams then
            match ← findC fe tbl.ctor with
            | some (.ctorInfo cvC _ _ _) => do
              let usL ← lsView us
              let ty ← instLPH cvC.lps usL cvC.type
              match peelPisS (← get).store tbl.numParams ty with
              | some body => do
                let tele ← instRev body args.toArray 0
                pure (some (tele, tbl.numFields))
              | none => pure none
            | _ => pure none
          else pure none
        | none => pure none
      else pure none
    | _ => pure none
  | _ => pure none

def unitLikeFieldsH (fe : EnvV) (eager : Bool) (k : KnotH) (ul : Nat → Handle → RM Bool) :
    Nat → Nat → Handle → RM Bool
  | 0, _, _ => pure true
  | n + 1, d, t => do
    match ← view t with
    | .forallE dom body =>
      if ← isPropTypeH fe eager k d dom then
        withOpen d dom fun fv => do
          let body' ← inst1 body fv
          unitLikeFieldsH fe eager k ul n (d + 1) body'
      else if ← ul d dom then
        withOpen d dom fun fv => do
          let body' ← inst1 body fv
          unitLikeFieldsH fe eager k ul n (d + 1) body'
      else pure false
    | _ => pure false

/-- con-leche `unitLikeStructI`: the shape, then the field loop. -/
def unitLikeStructH (fe : EnvV) (eager : Bool) (k : KnotH) (ul : Nat → Handle → RM Bool)
    (d : Nat) (w : Handle) : RM Bool := do
  match ← unitLikeShapeH fe w with
  | some (tele, n) => unitLikeFieldsH fe eager k ul n d tele
  | none => pure false

/-- **The kept answer of the unit-like test** for the type `T`, in the comparison's table under the pair `(T, T)`: asked before (the lasting entries), written behind. -/
def unitKeptH (fe : EnvV) (eager : Bool) (go : Nat → Handle → RM Bool) (d : Nat) (T : Handle) : RM Bool := do
  let s ← get
  match ((s.memos eager).defeq.get? (T, T)).or (s.getF eager false (T, T)) with
  | some r => pure r
  | none =>
    let r ← go d T
    putBM fe eager T T r
    pure r

/-- con-leche `unitLikeLoopI` without the kept answer at its door: is the type `T` unit-like (its head normal form a ∀ whose codomain, opened, is
unit-like, or an η family instance all of whose fields are propositions or unit-like); `fuel` bounds the nesting. Where it runs out con-leche answers `false`; here it is
an exit without a claim. -/
def unitLikeGoH (fe : EnvV) (eager : Bool) (k : KnotH) : Nat → Nat → Handle → RM Bool
  | 0, _, _ => throw .exhausted
  | fuel + 1, d, T => do
    let w ← k.whnf d T
    match ← view w with
    | .forallE dom body =>
      withOpen d dom fun fv => do
        let body' ← inst1 body fv
        unitLikeGoH fe eager k fuel (d + 1) body'
    | _ => unitLikeStructH fe eager k (unitKeptH fe eager (unitLikeGoH fe eager k fuel)) d w

/-- **The unit-like test**, its answers kept: at the type asked and at every field's type. -/
def unitLikeLoopH (fe : EnvV) (eager : Bool) (k : KnotH) (fuel : Nat) : Nat → Handle → RM Bool :=
  unitKeptH fe eager (unitLikeGoH fe eager k fuel)

/-- **con-leche `formerSortLoopI`**: `n` binders down, each reached by head
normalization and opened at a fresh variable, then a sort; its level (a level handle), or `none`. -/
def formerSortLoopH (k : KnotH) : Nat → Nat → Handle → RM (Option Handle)
  | d, 0, e => do
    let w ← k.whnf d e
    match ← view w with
    | .sort s => pure (some s)
    | _ => pure none
  | d, n + 1, e => do
    let w ← k.whnf d e
    match ← view w with
    | .forallE dom b =>
      withOpen d dom fun fv => do
        let b' ← inst1 b fv
        formerSortLoopH k (d + 1) n b'
    | _ => pure none

/-- **con-leche `formerResSort ty`** on handles: the sort the stored type
ends in (its level, a level handle), or `none`. -/
def formerResSortH (ty : Handle) : RM (Option Handle) := do
  let r ← readS (piResultS · ty)
  match ← view r with
  | .sort s => pure (some s)
  | _ => pure none

end ConLecheX86.Model
