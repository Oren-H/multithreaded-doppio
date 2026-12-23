-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M3b.Ops
public import ConLecheX86.M3a.RM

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

/-! ## The opening of the parameters, the fast case, the field loop -/

def openPisRawGoH (acc : List H) : Nat → H → Nat → RM (Option (List H × List H × H))
  | 0, e, _ => pure (some ([], acc, e))
  | n + 1, e, i => do
    match ← viewE e with
    | .forallE dom body =>
      let t ← instListH dom acc
      let fv ← mkE (.fvar i t)
      match ← openPisRawGoH (fv :: acc) n body (i + 1) with
      | some (fvs, acc', r) => pure (some (fv :: fvs, acc', r))
      | none => pure none
    | _ => pure none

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

/-- CoreC `projGuardRowsGoC k d e`: the field loop. A field the rest of the
telescope uses (`hasLooseBVarBH 0`) is a row and is opened at its free variable (`mkE (.fvar d dom)`,
`inst1H`); one it does not use is stepped over; the projected field's domain is the last row. `none`
where the telescope binds too few fields. -/
def projGuardRowsGoH : Nat → Nat → H → RM (Option (List (Nat × H)))
  | 0, d, e => do
    match ← viewE e with
    | .forallE dom _ => pure (some [(d, dom)])
    | _ => pure none
  | k + 1, d, e => do
    match ← viewE e with
    | .forallE dom body =>
      if ← hasLooseBVarBH 0 body then
        let fv ← mkE (.fvar d dom)
        let b ← inst1H body fv
        match ← projGuardRowsGoH k (d + 1) b with
        | some rows => pure (some ((d, dom) :: rows))
        | none => pure none
      else projGuardRowsGoH k (d + 1) body
    | _ => pure none

/-- **con-leche's `projGuardRowsC nP idx cty` on handles**: the parameters opened
with the residual left raw (`openPisRawGoH`); where the fast case answers (`projGuardFastH`), the one
row is the projected field's domain with its parameters substituted (`instListH dom acc idx`);
otherwise the residual is substituted (`instListH r acc`) and its fields stepped
(`projGuardRowsGoH`). -/
def projGuardRowsH (nP idx : Nat) (cty : H) : RM (Option (List (Nat × H))) := do
  match ← openPisRawGoH [] nP cty 0 with
  | some (_, acc, r) =>
    match ← projGuardFastH idx 0 r with
    | some dom =>
      let t ← instListH dom acc idx
      pure (some [(nP + idx, t)])
    | none =>
      let r' ← instListH r acc
      projGuardRowsGoH idx nP r'
  | none => pure none

end ConLecheX86.Model
