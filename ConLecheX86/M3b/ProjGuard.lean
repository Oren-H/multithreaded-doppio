-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M3b.Ops
public import ConLecheX86.M3a.RM
public import ConLecheX86.M3a.OpenH

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

/-! ## The two loose-bvar tests (read only) -/

/-- CoreC `hasLooseBVarBXP` with `enterLBP`'s cutoff (:1510), on handles: does
`bvar i` occur loose in `h`? The cutoff on the header (`lbrCut`), then the node; a binder moves the index
up by one; an `fvar`'s type is not looked into. `none`: a dangling handle or a child not below its
parent (never under `WF`). -/
def looseBVarBS (st : Store) (h : Handle) (i : Nat) : Option Bool :=
  if lbrCut st h i then some false else
  match st.viewE? h with
  | some (.bvar j) => some (i == j)
  | some (.fvar ..) => some false
  | some (.sort _) => some false
  | some (.const ..) => some false
  | some (.natLit _) => some false
  | some (.strLit _) => some false
  | some (.app f a) =>
    if f < h then if a < h then
      match looseBVarBS st f i with
      | some true => some true
      | some false => looseBVarBS st a i
      | none => none
    else none else none
  | some (.lam ty b) =>
    if ty < h then if b < h then
      match looseBVarBS st ty i with
      | some true => some true
      | some false => looseBVarBS st b (i + 1)
      | none => none
    else none else none
  | some (.forallE ty b) =>
    if ty < h then if b < h then
      match looseBVarBS st ty i with
      | some true => some true
      | some false => looseBVarBS st b (i + 1)
      | none => none
    else none else none
  | some (.letE ty v b) =>
    if ty < h then if v < h then if b < h then
      match looseBVarBS st ty i with
      | some true => some true
      | some false =>
        match looseBVarBS st v i with
        | some true => some true
        | some false => looseBVarBS st b (i + 1)
        | none => none
      | none => none
    else none else none else none
  | some (.proj _ _ e) => if e < h then looseBVarBS st e i else none
  | none => none
termination_by h

/-- CoreC `Expr.hasLooseBVarBC i e`: the cutoff, then the walk. -/
@[inline] def hasLooseBVarBH (i : Nat) (e : H) : RM Bool := Red.readS (looseBVarBS · e i)

/-- CoreC `hasLooseBVarInXP w` with `enterLIP`'s cutoff (:1623), on handles: does a
loose `bvar` of index `d ..< d + w` occur in `h`? The cutoff on the header (`lbrCut`), then the node;
under a binder the window moves up by one. `none` as in `looseBVarBS`. -/
def looseBVarInS (st : Store) (w : Nat) (h : Handle) (d : Nat) : Option Bool :=
  if lbrCut st h d then some false else
  match st.viewE? h with
  | some (.bvar j) => some (decide (d ≤ j) && decide (j < d + w))
  | some (.fvar ..) => some false
  | some (.sort _) => some false
  | some (.const ..) => some false
  | some (.natLit _) => some false
  | some (.strLit _) => some false
  | some (.app f a) =>
    if f < h then if a < h then
      match looseBVarInS st w f d with
      | some true => some true
      | some false => looseBVarInS st w a d
      | none => none
    else none else none
  | some (.lam ty b) =>
    if ty < h then if b < h then
      match looseBVarInS st w ty d with
      | some true => some true
      | some false => looseBVarInS st w b (d + 1)
      | none => none
    else none else none
  | some (.forallE ty b) =>
    if ty < h then if b < h then
      match looseBVarInS st w ty d with
      | some true => some true
      | some false => looseBVarInS st w b (d + 1)
      | none => none
    else none else none
  | some (.letE ty v b) =>
    if ty < h then if v < h then if b < h then
      match looseBVarInS st w ty d with
      | some true => some true
      | some false =>
        match looseBVarInS st w v d with
        | some true => some true
        | some false => looseBVarInS st w b (d + 1)
        | none => none
      | none => none
    else none else none else none
  | some (.proj _ _ e) => if e < h then looseBVarInS st w e d else none
  | none => none
termination_by h

/-- CoreC `Expr.hasLooseBVarInC d w e`: an empty window asks nothing; otherwise the
cutoff, then the walk. -/
@[inline] def hasLooseBVarInH (d w : Nat) (e : H) : RM Bool :=
  if w = 0 then pure false else Red.readS (looseBVarInS · w e d)

/-- The reject of a telescope that binds too few parameters or fields. -/
def guardFewH {α : Type} : RM α := failE (.invalid "projection from a propositional structure must be a proposition")

def checkGuardRowsH (k : KnotH) (guardSort : Level) (d : Nat) : List H → RM Unit
  | [] => pure ()
  | dom :: rest => do
    let t ← k.inferIO d dom
    let w ← k.whnf d t
    match ← viewE w with
    | .sort u => do
      let uL ← levelOf u
      unless Level.zeroWhereZero guardSort uL do
        failE (.invalid "projection from a propositional structure must be a proposition")
      checkGuardRowsH k guardSort d rest
    | _ => failE (.invalid "expected a sort")

def openPisH (cont : List H → H → RM Unit) (acc : List H) : Nat → H → Nat → RM Unit
  | 0, e, _ => cont acc e
  | n + 1, e, d => do
    match ← viewE e with
    | .forallE dom body =>
      let t ← instListH dom acc
      withOpen d t fun fv => openPisH cont (fv :: acc) n body (d + 1)
    | _ => guardFewH

/-- CoreC `projGuardFastC k j e`, on the raw field telescope: `some` the projected
field's raw domain where no field's type up to the projected one, and nothing after it, mentions a field
before it (the read-only window test `hasLooseBVarInH 0 j`); `none` otherwise and where the telescope
binds too few fields. -/
def projGuardFastH : Nat → Nat → H → RM (Option H)
  | 0, j, e => do
    match ← viewE e with
    | .forallE dom _ => if ← hasLooseBVarInH 0 j e then pure none else pure (some dom)
    | _ => pure none
  | k + 1, j, e => do
    match ← viewE e with
    | .forallE dom body =>
      if ← hasLooseBVarInH 0 j dom then pure none else projGuardFastH k (j + 1) body
    | _ => pure none

def guardRowsH (cont : List H → RM Unit) (rows : List H) : Nat → Nat → H → RM Unit
  | 0, _, e => do
    match ← viewE e with
    | .forallE dom _ => cont (dom :: rows).reverse
    | _ => guardFewH
  | k + 1, d, e => do
    match ← viewE e with
    | .forallE dom body =>
      if ← hasLooseBVarBH 0 body then
        withOpen d dom fun fv => do
          let b ← inst1H body fv
          guardRowsH cont (dom :: rows) k (d + 1) b
      else guardRowsH cont rows k (d + 1) body
    | _ => guardFewH

/-- **con-leche's `projGuardRowsC nP idx cty` and `checkGuardRowsI` on handles**, from the depth `D`: the
parameters opened with the residual left raw (`openPisH`); where the fast case answers (`projGuardFastH`), the one row is the projected field's
domain with its parameters substituted (`instListH dom acc idx`); otherwise the residual is substituted (`instListH r acc`) and its fields stepped
(`guardRowsH`). All rows are asked at the depth `D + nP + idx`. -/
def projGuardH (k : KnotH) (guardSort : Level) (D nP idx : Nat) (cty : H) : RM Unit :=
  openPisH (fun acc r => do
    match ← projGuardFastH idx 0 r with
    | some dom =>
      let t ← instListH dom acc idx
      checkGuardRowsH k guardSort (D + nP + idx) [t]
    | none =>
      let r' ← instListH r acc
      guardRowsH (checkGuardRowsH k guardSort (D + nP + idx)) [] idx (D + nP) r') [] nP cty D

end ConLecheX86.Model
