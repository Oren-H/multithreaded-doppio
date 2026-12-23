-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.F2.Models.Strict
public import ConLecheX86.F2.Models.LetNest

@[expose] public section

namespace ConLecheX86.Model

open ConLeche
open ConLeche.Cached (peelFuel)

/-- The walk over the wanted type's arrows beside the binders' types (oldest first): the arrow's body, or `none` where a node is not an
arrow or a domain is not the binder's type by handle. -/
def lamWalkH : H → List H → RM (Option H)
  | p, [] => pure (some p)
  | p, ty :: rest => do
    match ← viewE p with
    | .forallE t b => if t = ty then lamWalkH b rest else pure none
    | _ => pure none

/-- The end of the arm without a wanted type (or where it does not help): the body's type closed over the binders. -/
def lamCloseWH (d : Nat) (n : Nat) (fvs : Array H) (stk : List H) (bt : H) : RM (H × Bool) := do
  let cur ← abstractRangeH bt d n
  let v ← inferLamsOutSH d fvs stk (n - 1) cur
  pure (v, false)

/-- The comparison with the arrow's body `p`: by the match, by handle after the build, by the comparison. -/
def lamWantH (k : KnotH) (d : Nat) (P : H) (n : Nat) (fvs : Array H) (stk : List H) (bt p : H) : RM (H × Bool) := do
  if ← domMatchCallH p fvs bt then pure (P, false)
  else
    let p' ← instListRevH p fvs
    if bt = p' then pure (P, false)
    else if ← k.defeq (d + n) bt p' then pure (P, true)
    else lamCloseWH d n fvs stk bt

/-- No loose variable, by the headers' range fields. -/
def noLooseH (a b : H) : RM Bool := do
  let s ← get
  pure (s.store.lbr a == 0 && s.store.lbr b == 0)

/-- The arm after the body's type `bt`. -/
def lamLeafTailWH (k : KnotH) (d : Nat) (P : H) (n : Nat) (fvs : Array H) (stk : List H) (bt : H) : RM (H × Bool) := do
  if P = 0 then lamCloseWH d n fvs stk bt
  else
    if ← noLooseH P bt then
      match ← lamWalkH P stk.reverse with
      | none => lamCloseWH d n fvs stk bt
      | some p => lamWantH k d P n fvs stk bt p
    else lamCloseWH d n fvs stk bt

/-- The leaf of the telescope with the wanted type `P`. -/
def inferLamsLeafWH (k : KnotH) (d : Nat) (P : H) (t : H) (n : Nat) (fvs : Array H) (stk : List H) : RM (H × Bool) := do
  let ob ← instListRevH t fvs
  let bt ← k.infer (d + n) ob
  lamLeafTailWH k d P n fvs stk bt

/-- The telescope `inferLamsSH` with the wanted leaf at its end. -/
def inferLamsWH (k : KnotH) (d : Nat) (P : H) : Nat → H → Nat → Array H → List H → RM (H × Bool)
  | fuel + 1, t, n, fvs, stk => do
    match ← viewE t with
    | .lam ty body => do
      let tyo ← instListRevH ty fvs
      let tty ← k.infer (d + n) tyo
      let wtty ← k.whnf (d + n) tty
      match ← viewE wtty with
      | .sort _ => do
        let fv ← mkE (.fvar (d + n) tyo)
        inferLamsWH k d P fuel body (n + 1) (fvs.push fv) (ty :: stk)
      | _ => failE (.invalid "expected a sort")
    | _ => inferLamsLeafWH k d P t n fvs stk
  | 0, t, n, fvs, stk => inferLamsLeafWH k d P t n fvs stk

/-- **`infer_body` at a lambda with the wanted type `P`** (`0`: none). The flag says that `P` is another term than the lambda's type,
accepted by the comparison. -/
def inferLamWH (k : KnotH) (d : Nat) (P : H) (e : H) : RM (H × Bool) := do
  match ← viewE e with
  | .lam ty body => do
    let tty ← k.infer d ty
    let wtty ← k.whnf d tty
    match ← viewE wtty with
    | .sort _ => do
      let fv ← mkE (.fvar d ty)
      inferLamsWH k d P peelFuel body 1 #[fv] [ty]
    | _ => failE (.invalid "expected a sort")
  | _ => failE (.invalid "expected a lambda")

/-- Is the argument a lambda without a lasting kept type (`probe`), and the domain an arrow? -/
def lamArgH (probe : H → RM (Option H)) (dom a : H) : RM Bool := do
  match ← viewE a with
  | .lam _ _ => do
    match ← probe a with
    | some _ => pure false
    | none => do
      match ← viewE dom with
      | .forallE _ _ => pure true
      | _ => pure false
  | _ => pure false

/-- The spine walk `inferSpineDH` with the lambda's case: `on` says that the tower keeps the plain way (not the eager one). -/
def inferSpineWH (on : Bool) (probe : H → RM (Option H)) (put : H → H → RM Unit) (bodyW : Nat → H → H → RM (H × Bool))
    (k : KnotH) (fe : EnvV) (depth : Nat) : H → Array H → List H → RM H
  | ty, acc, [] => instListRevH ty acc
  | ty, acc, a :: rest => do
    match ← viewE ty with
    | .forallE dom body => do
      if ← (if on then lamArgH probe dom a else pure false) then
        let dom' ← instListRevH dom acc
        let r ← bodyW depth dom' a
        if r.1 = dom' then
          if r.2 then pure () else put a r.1
          inferSpineWH on probe put bodyW k fe depth body (acc.push a) rest
        else
          put a r.1
          unless ← defeqArgH k fe depth a r.1 dom' do
            failE (.invalid "application type mismatch")
          inferSpineWH on probe put bodyW k fe depth body (acc.push a) rest
      else
        let ta ← k.infer depth a
        if ← domMatchH dom acc ta then
          inferSpineWH on probe put bodyW k fe depth body (acc.push a) rest
        else
          let dom' ← instListRevH dom acc
          unless ← defeqArgH k fe depth a ta dom' do
            failE (.invalid "application type mismatch")
          inferSpineWH on probe put bodyW k fe depth body (acc.push a) rest
    | _ => do
      let ty' ← instListRevH ty acc
      let w ← k.whnf depth ty'
      match ← viewE w with
      | .forallE dom body => do
        let ta ← k.infer depth a
        unless ← defeqArgH k fe depth a ta dom do
          failE (.invalid "application type mismatch")
        inferSpineWH on probe put bodyW k fe depth body #[a] rest
      | _ => failE (.invalid "function expected")

/-- The lasting kept type of a handle in the tower `eager` (the table's entry or the node's word; not the phase's). -/
def keptTypeH (eager : Bool) (a : H) : RM (Option H) := do
  let s ← get
  pure (((s.memos eager).get .infer).get? a)

/-- **The full-grade inference body with the lambda's case**: at an application the spine walk `inferSpineWH` with the lasting kept types, the
put of the infer slot and `inferLamWH` at the same knot; at a let the nest `inferLetH`; every other node is `inferBodySH`'s. -/
def inferBodyWH (eager : Bool) (k : KnotH) (fe : EnvV) (depth : Nat) (e : H) : RM H := do
  match ← viewE e with
  | .app _ _ => do
    let h ← getAppFnH e
    let args ← getAppArgsH e
    let tf ← k.infer depth h
    inferSpineWH (!eager) (keptTypeH eager) (putUM fe eager .infer) (fun d W a => inferLamWH k d W a) k fe depth tf #[] args
  | .letE ty v b => inferLetH k depth ty v b
  | _ => inferBodySH k fe depth e

/-- The body in M3k's form (`Bodies.infer`). -/
def inferSWB (fe : EnvV) : Bool → KnotH → Nat → H → RM H := fun eager k d e => inferBodyWH eager k fe d e

end ConLecheX86.Model
