-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M3a.Iota

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

/-- A step's outcome (con-leche `WhnfStep`): the head normal form, or the term to continue with. -/
inductive WhnfStepH where
  | done (h : Handle)
  | cont (h : Handle)
deriving Repr, Inhabited

namespace WhnfCoreH

/-- con-leche `whnfCoreEasy` on the node: the kinds that are their own head normal form. -/
@[inline] def easyN : NodeE → Bool
  | .sort _ | .fvar .. | .forallE .. | .lam .. | .const .. | .natLit _ | .strLit _ => true
  | _ => false

/-- con-leche `whnfCoreKeyC h e` on the nodes (`hv` the spine head's node, `v` the term's). -/
@[inline] def keyN (hv v : NodeE) : Bool :=
  match v with
  | .app _ _ => !Red.isStuckHeadN hv
  | .proj .. | .letE .. => true
  | _ => false

/-- con-leche `whnfCoreStoresDone key e v`: an application answered by itself is not stored
(handles are compared: equal handles are equal terms, L-HC). -/
@[inline] def storesDone (key : Bool) (v : NodeE) (e r : Handle) : Bool :=
  match v with
  | .app .. => key && !(r == e)
  | _ => key

/-- con-leche `pushKey`. -/
@[inline] def pushKey (b : Bool) (e : Handle) (pend : List Handle) : List Handle :=
  if b then e :: pend else pend

end WhnfCoreH

open WhnfCoreH

section

variable (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat)

/-- con-leche `projCertAtF fe true c args` = `projCertF`: the constructor's stored type has at least
`args.length` ∀ binders (`teleArityOk`). -/
def projCertH (c : Handle) (args : List Handle) : RM Bool := do
  match ← Red.findC fe c with
  | some (.ctorInfo cvC _ _ _) =>
    pure (Red.peelPisS (← get).store args.length cvC.type).isSome
  | _ => pure false

/-- con-leche `reduceProjCoreF`: the literal projection at a literal of bytes (no other arm fires there: a literal
has no constant head), else the field `i` of a constructor application, with the projection certificate; `none` where
the rule does not fire. -/
def reduceProjCoreH (sn : Handle) (i : Nat) (c : Handle) : RM (Option Handle) := do
  match ← Red.view c with
  | .strLit w => Red.litProjH fe sn i w
  | _ =>
  match ← Red.findProj fe sn i with
  | some entry =>
    match ← Red.view (← Red.appFn c) with
    | .const kk us => do
      let args ← Red.appArgs c
      let nus ← Red.lsLen us
      if kk == entry.ctor ∧ i < entry.numFields ∧
          args.length = entry.numParams + entry.numFields ∧ nus = entry.levelParams.length then do
        let arg ← match args[entry.numParams + i]? with
          | some a => pure a
          | none => Red.mkE (.bvar 0)
        if ← projCertH fe kk args then pure (some arg) else pure none
      else pure none
    | _ => pure none
  | none => pure none

def betaPeelH (t : Handle) (s : Nat) (args : Array Handle) (i : Nat) : RM WhnfStepH :=
  if _hi : i < args.size then do
    match ← Red.view t with
    | .lam _ body => betaPeelH body s args (i + 1)
    | _ => do
      let e' ← Red.instRevRange t args s i
      pure (.cont (← Red.mkAppRange e' args i args.size))
  else do
    let e' ← Red.instRevRange t args s i
    pure (.cont e')
termination_by args.size - i

/-- con-leche `whnfAppI`: consume the spine `args[i:]` against the head normal form `v`: a λ head
enters the peel loop; another head tries ι with one more argument (a stored recursor at its own
number of levels applied to exactly `mI + 1` arguments) and otherwise accumulates the application. -/
def whnfAppH (v : Handle) (args : Array Handle) (i : Nat) : RM WhnfStepH :=
  if hi : i < args.size then do
    match ← Red.view v with
    | .lam _ body => betaPeelH body i args (i + 1)
    | _ => do
      let fa ← Red.mkApp v args[i]
      match ← Red.view (← Red.appFn fa) with
      | .const c us =>
        match ← Red.findC fe c with
        | some (.recInfo cv mI rP isK rules) =>
          let na ← Red.numArgs fa
          let nus ← Red.lsLen us
          if na = mI + 1 ∧ nus = cv.lps.length then do
            match ← iotaRecH fe eager k d c us cv mI rP isK rules (← Red.appArgsArr fa) with
            | some e'' => pure (.cont (← Red.mkAppRange e'' args (i + 1) args.size))
            | none => whnfAppH fa args (i + 1)
          else whnfAppH fa args (i + 1)
        | _ => whnfAppH fa args (i + 1)
      | _ => whnfAppH fa args (i + 1)
  else pure (.done v)
termination_by args.size - i

/-- con-leche `whnfStuckI`: a spine whose head `h` is its own head normal form and not a λ: the ι
step tried once (a stored recursor at its own number of levels with at least `mI + 1` arguments),
otherwise the term itself. -/
def whnfStuckH (h e : Handle) : RM WhnfStepH := do
  match ← Red.view h with
  | .const c us =>
    match ← Red.findC fe c with
    | some (.recInfo cv mI rP isK rules) =>
      let nus ← Red.lsLen us
      let na ← Red.numArgs e
      if nus = cv.lps.length ∧ mI + 1 ≤ na then do
        let args ← Red.appArgsArr e
        match ← iotaRecH fe eager k d c us cv mI rP isK rules args with
        | some e'' => pure (.cont (← Red.mkAppRange e'' args (mI + 1) args.size))
        | none => pure (.done e)
      else pure (.done e)
    | _ => pure (.done e)
  | _ => pure (.done e)

/-- con-leche `whnfCoreStepI`: one head-normalization step at the term `e` with spine head `h`. -/
def whnfCoreStepH (cheap : Bool) (h e : Handle) : RM WhnfStepH := do
  match ← Red.view e with
  | .sort _ | .fvar .. | .forallE .. | .lam .. | .const .. | .natLit _ | .strLit _ =>
    pure (.done e)
  | .app _ _ =>
    if ← Red.isStuckHead h then whnfStuckH fe eager k d h e
    else do
      let args ← Red.appArgsArr e
      let v ← k.whnfCore cheap d h
      whnfAppH fe eager k d v args 0
  | .proj sn i pe => do
    let c ← if cheap then k.whnfCore true d pe else k.whnf d pe
    match ← reduceProjCoreH fe sn i c with
    | some m' => pure (.cont m')
    | none => pure (.done e)
  | .letE _ v b => do
    let e' ← Red.inst1 b v
    pure (.cont e')
  | .bvar _ => throw .decline

/-- con-leche `whnfCoreLoopI`: iterate the step on its own budget with official `whnf_core`'s memo
policy in the FULL mode (a key is looked up; the keys of a chain wait in `pend` for its answer); the
cheap mode probes and stores nothing (see the file head). -/
def whnfCoreLoopH (cheap : Bool) : Nat → List Handle → Handle → RM Handle
  | 0, _, _ => throw .exhausted
  | n + 1, pend, e => do
    let v ← Red.view e
    if easyN v then
      storeChainFH fe eager cheap pend [] e
      pure e
    else
      let h ← Red.appFn e
      let hv ← Red.view h
      let key := keyN hv v
      match ← (if key && !cheap then whnfCoreLookupH fe eager false e else pure none) with
      | some r =>
        storeChainFH fe eager cheap pend [] r
        pure r
      | none =>
        match ← whnfCoreStepH fe eager k d cheap h e with
        | .done r =>
          let st := !cheap && storesDone key v e r
          storeChainFH fe eager cheap (pushKey st e pend) [] r
          pure r
        | .cont e' =>
          let st := !cheap && key
          whnfCoreLoopH cheap n (pushKey st e pend) e'

end

def whnfCoreBodyH (fe : EnvV) (eager : Bool) (k : KnotH) (cheap : Bool) (d : Nat) (e : Handle) :
    RM Handle :=
  whnfCoreLoopH fe eager k d cheap whnfCoreLoopFuel [] e

end ConLecheX86.Model
