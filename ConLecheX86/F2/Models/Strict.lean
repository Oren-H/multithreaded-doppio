-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module
public import ConLecheX86.M3b.Infer
public import ConLecheX86.M3a.CloseH
public import ConLecheX86.Hand.Models.DomMatch

@[expose] public section

namespace ConLecheX86.Model

open ConLeche
open ConLeche.Cached (natSizeBytes natNumeralTooBig peelFuel)

/-- The text's short-path test on the raw domain `a` at binder level
`j`: F_FVAR clear, range16 not saturated, range16 ≤ j. -/
@[inline] def strictCutS (st : Store) (a : H) (j : Nat) : Bool := fvCut st a && lbrCut st a j

/-- The closed domain of binder `j`: the raw domain `a` itself on the short path; else
the type of the variable `fvs[j]`, closed over the variables before it. -/
def lamDomSH (d : Nat) (fvs : Array H) (a : H) (j : Nat) : RM H := do
  if strictCutS (← get).store a j then pure a
  else
    match fvs[j]? with
    | some fv => do
      match ← viewE fv with
      | .fvar _ tyo => closeH d (fvs.toList.take j) tyo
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
  let cur ← closeH d fvs.toList bt
  inferLamsOutSH d fvs stk (n - 1) cur

def inferLamsSH (k : KnotH) (d : Nat) : Nat → H → Nat → Array H → List H → RM H
  | fuel + 1, t, n, fvs, stk => do
    match ← viewE t with
    | .lam ty body => do
      let tyo ← instListRevH ty fvs
      let tty ← k.infer (d + n) tyo
      let wtty ← k.whnf (d + n) tty
      match ← viewE wtty with
      | .sort _ =>
        withOpen (d + n) tyo (fun fv => inferLamsSH k d fuel body (n + 1) (fvs.push fv) (ty :: stk)) (first := false)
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

/-- The rest behind the binder `t` of a nest of `∀`s (`pi`) or of lambdas; `none`: `t` is no such binder. -/
def nestNextH (pi : Bool) (t : H) : RM (Option H) := do
  match ← viewE t with
  | .forallE _ b => pure (if pi then some b else none)
  | .lam _ b => pure (if pi then none else some b)
  | _ => pure none

/-- Does the nest end at its rest `t` behind `n` binders though `t` is a binder of its kind: only behind more than 64, where `t` is closed and `pk` has a type for it. -/
def nestEndH (pk : H → RM (Option H)) (t : H) (n : Nat) : RM Bool := do
  if n ≤ 64 then pure false else
  if (← get).store.lbr t ≠ 0 then pure false else
  let o ← pk t
  pure o.isSome

/-- **How many binders the nest opens behind its first**: `t` is the rest behind `n` binders, `fuel` how many more may be opened. It reads the state only. -/
def nestLenH (pk : H → RM (Option H)) (pi : Bool) : Nat → H → Nat → RM Nat
  | 0, _, n => pure (n - 1)
  | fuel + 1, t, n => do
    match ← nestNextH pi t with
    | none => pure (n - 1)
    | some b => do
      if ← nestEndH pk t n then pure (n - 1) else nestLenH pk pi fuel b (n + 1)

def inferBodySH (pk : H → RM (Option H)) (k : KnotH) (fe : EnvV) (depth : Nat) (e : H) : RM H := do
  match ← viewE e with
  | .sort u => do
    let su ← mkL (.succ u)
    mkE (.sort su)
  | .fvar idx ty =>
    if idx < depth ∨ 2 ^ 29 ≤ idx then pure ty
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
    | .sort u => withOpen depth ty fun fv => do
        let n ← nestLenH pk true peelFuel body 1
        inferPisH k depth n body 1 #[fv] [u]
    | _ => failE (.invalid "expected a sort")
  | .lam ty body => do
    let tty ← k.infer depth ty
    let wtty ← k.whnf depth tty
    match ← viewE wtty with
    | .sort _ => withOpen depth ty fun fv => do
        let n ← nestLenH pk false peelFuel body 1
        inferLamsSH k depth n body 1 #[fv] [ty]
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

end ConLecheX86.Model
