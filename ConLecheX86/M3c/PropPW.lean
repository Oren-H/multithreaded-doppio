-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M3b.Ops
public import ConLecheX86.M3a.SubstL
public import ConLecheX86.M3a.RedBase

@[expose] public section

namespace ConLecheX86.Model.M3c

open ConLeche ConLeche.Cached

/-- The decoded level of a level handle, or give up. -/
def decLH (u : H) : RM Level := do
  match (← get).store.decodeL u with
  | some l => pure l
  | none => throw .exhausted

/-- The decoded level list of a level-list handle, or give up. -/
def decLsH (us : H) : RM (List Level) := do
  match (← get).store.decodeLs us with
  | some l => pure l
  | none => throw .exhausted

/-- The decoded names of a list of name handles, or give up. -/
def decNsH (ns : List H) : RM (List Name) := do
  match (← get).store.decNs ns with
  | some l => pure l
  | none => throw .exhausted

/-- `lamProj?`: the body of a λ-telescope that is one bound variable. -/
def lamProjH? (k : Nat) (h : H) : RM (Option (Nat × Nat)) := do
  match ← viewE h with
  | .lam _ b => if b < h then lamProjH? (k + 1) b else throw .exhausted
  | .bvar j => pure (if j < k then some (k, j) else none)
  | _ => pure none
termination_by h

/-- The spine head and the arguments, by M3a's walks. -/
@[inline] def spineH (e : H) : RM (H × List H) := do
  pure (← Red.appFn e, ← Red.appArgs e)

/-- `unwrapIdDefs`: unfold identity-like wrappers at the head, `fuel` times at most. -/
def unwrapIdDefsH (fe : EnvV) : Nat → H → RM H
  | 0, e => pure e
  | fuel + 1, e => do
    let hd ← Red.appFn e
    match ← viewE hd with
    | .const c _ =>
      match ← findC fe c with
      | some (.defnInfo _ v _) =>
        match ← lamProjH? 0 v with
        | some (k, j) => do
          let args ← Red.appArgs e
          if k ≤ args.length && args.length == k then
            unwrapIdDefsH fe fuel (args.getD (k - 1 - j) e)
          else pure e
        | none => pure e
      | _ => pure e
    | _ => pure e

/-- `peelPisW`: peel `k` syntactic ∀s through identity-like wrappers. -/
def peelPisWH (fe : EnvV) : Nat → H → RM (Option H)
  | 0, e => do pure (some (← unwrapIdDefsH fe 4 e))
  | k + 1, e => do
    match ← viewE e with
    | .forallE _ b => peelPisWH fe k b
    | _ =>
      let e' ← unwrapIdDefsH fe 4 e
      match ← viewE e' with
      | .forallE _ b => peelPisWH fe k b
      | _ => pure none

/-- `Expr.binderDom`: the domain of the `k`-th syntactic ∀ binder of a telescope. -/
def binderDomH : Nat → H → RM (Option H)
  | 0, e => do
    match ← viewE e with
    | .forallE A _ => pure (some A)
    | _ => pure none
  | k + 1, e => do
    match ← viewE e with
    | .forallE _ b => binderDomH k b
    | _ => pure none

/-- The level datum the text carries (`prop_pw.s`, "THE BRIDGE"): `never`, or a residual sort's level
handle `u` with the substitutions met on the way, in the order the text applies them (inner first). A
substitution is the const's level-parameter name handles and its level-argument handles. -/
inductive PWDatum where
  | never
  | lvl (u : H) (subs : List (List H × List H))

def PWDatum.addSub : PWDatum → List H × List H → PWDatum
  | .never, _ => .never
  | .lvl u subs, s => .lvl u (subs ++ [s])

/-- `residualPW`, datum form: a `Sort u` residual gives `u`'s handle. -/
def residualLH : Option H → RM (Option H)
  | some h => do
    match ← viewE h with
    | .sort u => pure (some u)
    | _ => pure none
  | none => pure none

/-- `headTypePW`, datum form: the const arm carries the inner substitution. -/
def headTypePWLH (fe : EnvV) (root : H) (d : Nat) (hd : H) (n : Nat) : RM (Option PWDatum) := do
  match ← viewE hd with
  | .const I us =>
    match ← findC fe I with
    | some ci =>
      let cv := ci.cv
      if (← lsLen us) = cv.lps.length then do
        match ← residualLH (← peelPisWH fe n cv.type) with
        | some u => pure (some (.lvl u [(cv.lps, ← Red.lsView us)]))
        | none => pure none
      else pure none
    | none => pure none
  | .fvar _ ty => do
    match ← residualLH (← peelPisWH fe n ty) with
    | some u => pure (some (.lvl u []))
    | none => pure none
  | .bvar i =>
    if i < d then
      match ← binderDomH (d - 1 - i) root with
      | some D => do
        match ← residualLH (← peelPisWH fe n D) with
        | some u => pure (some (.lvl u []))
        | none => pure none
      | none => pure none
    else pure none
  | _ => pure none

/-- `typeSortPWGo`, datum form. -/
def typeSortPWGoLH (fe : EnvV) (root : H) (h : H) (d : Nat) : RM (Option PWDatum) := do
  match ← viewE h with
  | .forallE _ b => if b < h then typeSortPWGoLH fe root b (d + 1) else throw .exhausted
  | .sort _ => pure (some .never)
  | _ => headTypePWLH fe root d (← Red.appFn h) (← Red.numArgs h)
termination_by h

/-- `typeSortPW`, datum form. -/
def typeSortPWLH (fe : EnvV) (T : H) : RM (Option PWDatum) := typeSortPWGoLH fe T T 0

/-- `headProofPW`, datum form: the const arm adds the outer substitution; the proj arm
marks the datum (`true`: con-leche keeps it only if it is `never`, decided after the substitutions, as the
text's proj mode does). A table body missing at a field index below `numFields` (con-leche reads `default`
there) gives up. -/
def headProofPWLH (fe : EnvV) (hd : H) : RM (Option (PWDatum × Bool)) := do
  match ← viewE hd with
  | .const c us =>
    match ← findC fe c with
    | some ci =>
      let cv := ci.cv
      if (← lsLen us) = cv.lps.length then do
        match ← typeSortPWLH fe cv.type with
        | some dt => pure (some (dt.addSub (cv.lps, ← Red.lsView us), false))
        | none => pure none
      else pure none
    | none => pure none
  | .fvar _ ty => do
    match ← typeSortPWLH fe ty with
    | some dt => pure (some (dt, false))
    | none => pure none
  | .sort _ | .forallE .. | .natLit _ | .strLit _ => pure (some (.never, false))
  | .proj S i _ =>
    match ← findTableC fe S with
    | some tbl =>
      if i < tbl.numFields then
        match tbl.bodies[i]? with
        | some body =>
          match ← typeSortPWLH fe body with
          | some dt => pure (some (dt, true))
          | none => pure none
        | none => throw .decline
      else pure none
    | none => pure none
  | _ => pure none

/-- `proofPW`'s walk, datum form: through λ and `let` bodies and application functions
to the head. -/
def proofPWGoLH (fe : EnvV) (h : H) : RM (Option (PWDatum × Bool)) := do
  match ← viewE h with
  | .lam _ b => if b < h then proofPWGoLH fe b else throw .exhausted
  | .letE _ _ b => if b < h then proofPWGoLH fe b else throw .exhausted
  | .app f _ => if f < h then proofPWGoLH fe f else throw .exhausted
  | _ => headProofPWLH fe h
termination_by h

/-- The substitutions of a datum, inner first, each by `lvl_subst` (`Red.substLH`). -/
def substAllLH : List (List H × List H) → H → RM H
  | [], u => pure u
  | (ks, us) :: rest, u => do substAllLH rest (← Red.substLH ks us u)

/-- Is a datum of class 2 (`ifAllZero` of a nonempty list)? Only then does the text substitute. -/
def PropWhen.isClass2 : PropWhen → Bool
  | .ifAllZero (_ :: _) => true
  | _ => false

/-- The class step of the text (`prop_pw__res_sort`, `prop_pw__c2`): a `never` datum is `never`; a level
datum reads the class of `zeronessOf u`, and only class 2 runs the substitutions (`lvl_subst`, inner first)
and reads the class of the result. -/
def pwOfDatumH : PWDatum → RM PropWhen
  | .never => pure .never
  | .lvl u subs => do
    let z := Level.zeronessOf (← decLH u)
    if PropWhen.isClass2 z then
      pure (Level.zeronessOf (← decLH (← substAllLH subs u)))
    else pure z

/-- con-leche `proofPW` on handles, in the text's form (`prop_pw.s`): the walk, then the class step
(`pwOfDatumH`); the proj mode keeps a `never` datum only. One call per `prop_pw` call of the text. -/
def proofPWLH (fe : EnvV) (a : H) : RM (Option PropWhen) := do
  match ← proofPWGoLH fe a with
  | none => pure none
  | some (dt, proj) =>
    let pw ← pwOfDatumH dt
    pure (if proj then (if pw.isNever then some pw else none) else some pw)

/-- `notProofFast` on `proofPW`'s answer. -/
@[inline] def notPWO : Option PropWhen → Bool
  | some pw => !pw.isProp
  | none => false

/-- `isProofFast` on `proofPW`'s answer. -/
@[inline] def isPWO : Option PropWhen → Bool
  | some pw => pw.isProp
  | none => false

end ConLecheX86.Model.M3c
