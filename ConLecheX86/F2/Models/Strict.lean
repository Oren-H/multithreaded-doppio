-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M3b.Infer
public import ConLecheX86.Hand.Models.DomMatch

@[expose] public section

namespace ConLecheX86.Model

open ConLeche
open ConLeche.Cached (natSizeBytes natNumeralTooBig peelFuel)

/-- The text's short-path test on the raw domain `a` at binder level
`j`: F_FVAR clear, range16 not saturated, range16 ≤ j. -/
@[inline] def strictCutS (st : Store) (a : H) (j : Nat) : Bool := fvCut st a && lbrCut st a j

/-- The closed domain of binder `j`: the raw domain `a` itself on the short path; else
the type of the fvar `fvs[j]`, abstracted over the range. -/
def lamDomSH (d : Nat) (fvs : Array H) (a : H) (j : Nat) : RM H := do
  if strictCutS (← get).store a j then pure a
  else
    match fvs[j]? with
    | some fv => do
      match ← viewE fv with
      | .fvar _ tyo => abstractRangeH tyo d j
      | _ => throw .exhausted
    | none => throw .exhausted

def inferLamsOutSH (d : Nat) (fvs : Array H) : List H → Nat → H → RM H
  | [], _j, cur => pure cur
  | a :: rest, j, cur => do
    let tyAbs ← lamDomSH d fvs a j
    let node ← mkE (.forallE tyAbs cur)
    inferLamsOutSH d fvs rest (j - 1) node

def inferLamsLeafSH (k : KnotH) (d : Nat) (t : H) (n : Nat) (fvs : Array H) (stk : List H) : RM H := do
  let ob ← instListRevH t fvs
  let bt ← k.infer (d + n) ob
  let cur ← abstractRangeH bt d n
  inferLamsOutSH d fvs stk (n - 1) cur

def inferLamsSH (k : KnotH) (d : Nat) : Nat → H → Nat → Array H → List H → RM H
  | fuel + 1, t, n, fvs, stk => do
    match ← viewE t with
    | .lam ty body => do
      let tyo ← instListRevH ty fvs
      let tty ← k.infer (d + n) tyo
      let wtty ← k.whnf (d + n) tty
      match ← viewE wtty with
      | .sort _ => do
        let fv ← mkE (.fvar (d + n) tyo)
        inferLamsSH k d fuel body (n + 1) (fvs.push fv) (ty :: stk)
      | _ => failE (.invalid "expected a sort")
    | _ => inferLamsLeafSH k d t n fvs stk
  | 0, t, n, fvs, stk => inferLamsLeafSH k d t n fvs stk

/-- The function `dom_match` in the model's monad: a read of the current store (`domMatchCall`). -/
def domMatchCallH (e : Handle) (vs : Array Handle) (t : Handle) : RM Bool := do
  pure (domMatchCall (← get).store e vs t)

/-- The domain match of the inference loop in the model's monad: a read of the current store (`domMatchSl`). -/
def domMatchH (e : Handle) (vs : Array Handle) (t : Handle) : RM Bool := do
  pure (domMatchSl (← get).store e vs t)

def inferSpineDH (k : KnotH) (fe : EnvV) (depth : Nat) : H → Array H → List H → RM H
  | ty, acc, [] => instListRevH ty acc
  | ty, acc, a :: rest => do
    match ← viewE ty with
    | .forallE dom body => do
      let ta ← k.infer depth a
      if ← domMatchH dom acc ta then
        inferSpineDH k fe depth body (acc.push a) rest
      else
        let dom' ← instListRevH dom acc
        unless ← defeqArgH k fe depth a ta dom' do
          failE (.invalid "application type mismatch")
        inferSpineDH k fe depth body (acc.push a) rest
    | _ => do
      let ty' ← instListRevH ty acc
      let w ← k.whnf depth ty'
      match ← viewE w with
      | .forallE dom body => do
        let ta ← k.infer depth a
        unless ← defeqArgH k fe depth a ta dom do
          failE (.invalid "application type mismatch")
        inferSpineDH k fe depth body #[a] rest
      | _ => failE (.invalid "function expected")

def inferBodySH (k : KnotH) (fe : EnvV) (depth : Nat) (e : H) : RM H := do
  match ← viewE e with
  | .sort u => do
    let su ← mkL (.succ u)
    mkE (.sort su)
  | .fvar idx ty =>
    if idx < depth then pure ty
    else failE (.invalid "free variable out of scope")
  | .const n us => do
    match ← findC fe n with
    | none => do
      let err ← unknownConstErrorH fe n
      failE err
    | some ci => do
      let usl ← lsLen us
      unless usl = ci.cv.lps.length do
        failE (.invalid "incorrect number of universe levels")
      constTyAtFH fe (fun _ => constTyOfH fe n us) e
  | .natLit n => do
    if (← fe.natLitH) then do
      let maxNatSize ← (·.maxNatSize) <$> get
      if natSizeBytes n > maxNatSize then failE natNumeralTooBig
      let ni ← nameNat fe
      let nil ← lsNil
      mkE (.const ni nil)
    else failE (.invalid "Nat literal without the Nat basis declarations")
  | .strLit w => litTypeH fe w
  | .forallE ty body => do
    let tty ← k.infer depth ty
    let wtty ← k.whnf depth tty
    match ← viewE wtty with
    | .sort u => do
      let fv ← mkE (.fvar depth ty)
      inferPisH k depth peelFuel body 1 #[fv] [u]
    | _ => failE (.invalid "expected a sort")
  | .lam ty body => do
    let tty ← k.infer depth ty
    let wtty ← k.whnf depth tty
    match ← viewE wtty with
    | .sort _ => do
      let fv ← mkE (.fvar depth ty)
      inferLamsSH k depth peelFuel body 1 #[fv] [ty]
    | _ => failE (.invalid "expected a sort")
  | .app _ _ => do
    let h ← getAppFnH e
    let args ← getAppArgsH e
    let tf ← k.infer depth h
    inferSpineDH k fe depth tf #[] args
  | .proj sn i pe => inferProjH k fe depth sn i pe
  | .letE ty v b => do
    let tty ← k.infer depth ty
    let _ ← ensureSortH k depth tty
    let tv ← k.infer depth v
    unless ← k.defeq depth tv ty do
      failE (.invalid "let value type mismatch")
    let ob ← inst1H b v
    k.infer depth ob
  | .bvar _ => failE (.notImplemented "inferType beyond the supported fragment")

def inferSB (fe : EnvV) : Bool → KnotH → Nat → H → RM H := fun _ k d e => inferBodySH k fe d e

end ConLecheX86.Model
