-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M3b.Iface

@[expose] public section

namespace ConLecheX86.Model

open ConLeche
open ConLeche.Cached (natSizeBytes natNumeralTooBig peelFuel)

/-! ## Small helpers -/

def isEagerReduceH (fe : EnvV) (a : H) : RM Bool := do
  match ← viewE a with
  | .app f _ =>
    match ← viewE f with
    | .app g _ =>
      match ← viewE g with
      | .const c _ => do
        let er ← nameEagerReduce fe
        pure (c == er)
      | _ => pure false
    | _ => pure false
  | _ => pure false

def defeqArgH (k : KnotH) (fe : EnvV) (depth : Nat) (a ta ty : H) : RM Bool := do
  if ← isEagerReduceH fe a then k.defeqE depth ta ty else k.defeq depth ta ty

def ensureSortH (k : KnotH) (depth : Nat) (e : H) : RM H := do
  let w ← k.whnf depth e
  match ← viewE w with
  | .sort u => pure u
  | _ => failE (.invalid "expected a sort")

def unknownConstErrorH (fe : EnvV) (n : H) : RM CheckError := do
  let sa ← nameSorryAx fe
  if n == sa then pure (.notImplemented "use of the sorryAx axiom")
  else pure (.invalid "unknown constant")

/-! ## The application spine -/

def inferSpineH (k : KnotH) (fe : EnvV) (depth : Nat) : H → Array H → List H → RM H
  | ty, acc, [] => instListRevH ty acc
  | ty, acc, a :: rest => do
    match ← viewE ty with
    | .forallE dom body => do
      let dom' ← instListRevH dom acc
      let ta ← k.infer depth a
      unless ← defeqArgH k fe depth a ta dom' do
        failE (.invalid "application type mismatch")
      inferSpineH k fe depth body (acc.push a) rest
    | _ => do
      let ty' ← instListRevH ty acc
      let w ← k.whnf depth ty'
      match ← viewE w with
      | .forallE dom body => do
        let ta ← k.infer depth a
        unless ← defeqArgH k fe depth a ta dom do
          failE (.invalid "application type mismatch")
        inferSpineH k fe depth body #[a] rest
      | _ => failE (.invalid "function expected")

def inferSpineIOH (k : KnotH) (depth : Nat) : H → Array H → List H → RM H
  | ty, acc, [] => instListRevH ty acc
  | ty, acc, a :: rest => do
    match ← viewE ty with
    | .forallE _ body => inferSpineIOH k depth body (acc.push a) rest
    | _ => do
      let ty' ← instListRevH ty acc
      let w ← k.whnf depth ty'
      match ← viewE w with
      | .forallE _ body => inferSpineIOH k depth body #[a] rest
      | _ => failE (.invalid "function expected")

/-! ## The binder telescopes -/

def inferLamsOutH (d : Nat) : List H → Nat → H → RM H
  | [], _j, cur => pure cur
  | tyo :: rest, j, cur => do
    let tyAbs ← abstractRangeH tyo d j
    let node ← mkE (.forallE tyAbs cur)
    inferLamsOutH d rest (j - 1) node

def inferPisOutH : List H → H → RM H
  | [], v => pure v
  | u :: rest, v => do
    let v' ← mkL (.imax u v)
    inferPisOutH rest v'

def inferLamsLeafH (k : KnotH) (d : Nat) (t : H) (n : Nat) (fvs : Array H) (stk : List H) : RM H := do
  let ob ← instListRevH t fvs
  let bt ← k.infer (d + n) ob
  let cur ← abstractRangeH bt d n
  inferLamsOutH d stk (n - 1) cur

def inferLamsH (k : KnotH) (d : Nat) : Nat → H → Nat → Array H → List H → RM H
  | fuel + 1, t, n, fvs, stk => do
    match ← viewE t with
    | .lam ty body => do
      let tyo ← instListRevH ty fvs
      let tty ← k.infer (d + n) tyo
      let wtty ← k.whnf (d + n) tty
      match ← viewE wtty with
      | .sort _ => do
        let fv ← mkE (.fvar (d + n) tyo)
        inferLamsH k d fuel body (n + 1) (fvs.push fv) (tyo :: stk)
      | _ => failE (.invalid "expected a sort")
    | _ => inferLamsLeafH k d t n fvs stk
  | 0, t, n, fvs, stk => inferLamsLeafH k d t n fvs stk

def inferPisLeafH (k : KnotH) (d : Nat) (t : H) (n : Nat) (fvs : Array H) (stk : List H) : RM H := do
  let ob ← instListRevH t fvs
  let bt ← k.infer (d + n) ob
  let wbt ← k.whnf (d + n) bt
  match ← viewE wbt with
  | .sort v => do
    let iv ← inferPisOutH stk v
    mkE (.sort iv)
  | _ => failE (.invalid "expected a sort")

def inferPisH (k : KnotH) (d : Nat) : Nat → H → Nat → Array H → List H → RM H
  | fuel + 1, t, n, fvs, stk => do
    match ← viewE t with
    | .forallE ty body => do
      let tyo ← instListRevH ty fvs
      let tty ← k.infer (d + n) tyo
      let wtty ← k.whnf (d + n) tty
      match ← viewE wtty with
      | .sort u => do
        let fv ← mkE (.fvar (d + n) tyo)
        inferPisH k d fuel body (n + 1) (fvs.push fv) (u :: stk)
      | _ => failE (.invalid "expected a sort")
    | _ => inferPisLeafH k d t n fvs stk
  | 0, t, n, fvs, stk => inferPisLeafH k d t n fvs stk

/-! ## The projection guard -/

def checkGuardRowsH (k : KnotH) (guardSort : Level) : List (Nat × H) → RM Unit
  | [] => pure ()
  | (d, dom) :: rest => do
    let t ← k.inferIO d dom
    let w ← k.whnf d t
    match ← viewE w with
    | .sort u => do
      let uL ← levelOf u
      unless Level.zeroWhereZero guardSort uL do
        failE (.invalid "projection from a propositional structure must be a proposition")
      checkGuardRowsH k guardSort rest
    | _ => failE (.invalid "expected a sort")

def projGuardSortH (k : KnotH) (cvT : CValH) (caps : IndCapsH) (us : H) : RM (Option Level) := do
  match ← formerResSortH cvT.type with
  | some s => do
    let sL ← levelOf s
    pure (if sL.isAlwaysZero then some .zero else none)
  | none => do
    let ty ← instLevelParamsH cvT.lps us cvT.type
    let o ← formerSortLoopH k 0 (caps.nparams + caps.nIdx) ty
    match o with
    | some s => do
      let sL ← levelOf s
      pure (if (Level.zeronessOf sL).isNever then none else some sL)
    | none => failE (.invalid "projection from a structure whose type reaches no sort")

/-- The stored constant's level-instantiated type, computed: the
lookup, then the level-parameter walk; an unknown name is con-leche's `.internal` (NO_CLAIM). -/
def constTyOfH (fe : EnvV) (n us : H) : RM H := do
  match ← findC fe n with
  | some ci => instLevelParamsH ci.cv.lps us ci.cv.type
  | none => failE (.internal "constTyAtM: unknown constant")

def checkProjRowsH (k : KnotH) (fe : EnvV) (entry : ProjEntryH) (us : H) (guardSort : Level) :
    RM Unit := do
  match ← findC fe entry.ctor with
  | some _ => do
    let cty ← constTyOfH fe entry.ctor us
    match ← projGuardRowsH entry.numParams entry.idx cty with
    | some rows => checkGuardRowsH k guardSort rows
    | none => failE (.invalid "projection from a propositional structure must be a proposition")
  | none => failE (.invalid "projection from a propositional structure must be a proposition")

def checkProjGuardH (k : KnotH) (fe : EnvV) (entry : ProjEntryH) (us : H) : RM Unit := do
  match ← findC fe entry.structName with
  | some (.indInfo cvT caps) => do
    let b? ← projGuardSortH k cvT caps us
    match b? with
    | none => pure ()
    | some guardSort => checkProjRowsH k fe entry us guardSort
  | _ => failE (.invalid "projection from a propositional structure must be a proposition")

def projMissErrorH (fe : EnvV) (hasTable : Bool) (T sn : H) (i nArgs : Nat) : RM CheckError := do
  if hasTable then pure (.invalid "projection index out of range")
  else
    let isl ← (do
      if T == sn then
        match ← findC fe T with
        | some (.indInfo _ caps) =>
          match caps.ctors with
          | [c] =>
            if caps.nparams < nArgs then
              match ← findC fe c with
              | some (.ctorInfo _ _ nF _) => pure (decide (i < nF))
              | _ => pure false
            else pure false
          | _ => pure false
        | _ => pure false
      else pure false : RM Bool)
    if isl then pure (.notImplemented "projection on an indexed structure-like type")
    else pure (.invalid "invalid projection: not a structure-like type, or no such field")

def projTypeAtH (entry : ProjEntryH) (us : H) (targs : List H) (pe : H) : RM H := do
  let b ← instLevelParamsH entry.levelParams us entry.body
  instListRevH b (targs.toArray.push pe)

/-! ## The bodies -/

def inferProjH (k : KnotH) (fe : EnvV) (depth : Nat) (sn : H) (i : Nat) (pe : H) : RM H := do
  let tpe ← k.infer depth pe
  let te ← k.whnf depth tpe
  let hh ← getAppFnH te
  match ← viewE hh with
  | .const T us => do
    match ← findProjC fe T i with
    | some entry => do
      let targs ← getAppArgsH te
      unless T == sn do
        failE (.invalid "invalid projection: the node names another structure")
      unless targs.length = entry.numParams do
        failE (.invalid "projection parameter mismatch")
      let usl ← lsLen us
      if usl = entry.levelParams.length then do
        checkProjGuardH k fe entry us
        projTypeAtH entry us targs pe
      else failE (.notImplemented "projection without a native entry")
    | none => do
      let targs ← getAppArgsH te
      let hasTable := (← findTableC fe T).isSome
      let err ← projMissErrorH fe hasTable T sn i targs.length
      failE err
  | _ => failE (.invalid "invalid projection: not a structure-like type, or no such field")

/-- The type of the literal node of word 1 `w`: `String` for a string literal, `ByteArray` for a byte array literal,
each where the literal's constants are stored and its structure is the expected one; else a decline. -/
def litTypeH (fe : EnvV) (w : Nat) : RM H :=
  if w < byteMark then do
    if (← fe.strLitH) then do
      if (← fe.strTableH) then do
        let si ← nameString fe
        let nil ← lsNil
        mkE (.const si nil)
      else failE (.notImplemented "string literals before the String support declarations")
    else failE (.notImplemented "string literals before the String support declarations")
  else do
    if (← fe.byteLitH) then do
      if (← fe.byteTableH) then do
        let bi ← nameByteArray fe
        let nil ← lsNil
        mkE (.const bi nil)
      else failE (.notImplemented "byte array literals with an unexpected structure ByteArray")
    else failE (.notImplemented "byte array literals before the ByteArray support declarations")

def inferBodyH (k : KnotH) (fe : EnvV) (depth : Nat) (e : H) : RM H := do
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
      inferLamsH k depth peelFuel body 1 #[fv] [ty]
    | _ => failE (.invalid "expected a sort")
  | .app _ _ => do
    let h ← getAppFnH e
    let args ← getAppArgsH e
    let tf ← k.infer depth h
    inferSpineH k fe depth tf #[] args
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

def inferBodyIOH (k : KnotH) (fe : EnvV) (depth : Nat) (e : H) : RM H := do
  match ← viewE e with
  | .app _ _ => do
    let h ← getAppFnH e
    let args ← getAppArgsH e
    let tf ← k.inferIO depth h
    inferSpineIOH k depth tf #[] args
  | .forallE ty body => do
    let tty ← k.inferIO depth ty
    let wtty ← k.whnf depth tty
    match ← viewE wtty with
    | .sort u => do
      let fv ← mkE (.fvar depth ty)
      let ob ← inst1H body fv
      let bt ← k.inferIO (depth + 1) ob
      let v ← ensureSortH k (depth + 1) bt
      let iu ← mkL (.imax u v)
      mkE (.sort iu)
    | _ => failE (.invalid "expected a sort")
  | .lam ty body => do
    let fv ← mkE (.fvar depth ty)
    let ob ← inst1H body fv
    let bt ← k.inferIO (depth + 1) ob
    let bAbs ← abstract1H bt depth
    mkE (.forallE ty bAbs)
  | .letE _ v b => do
    let ob ← inst1H b v
    k.inferIO depth ob
  | _ => inferBodyH k.ioView fe depth e

def inferB (fe : EnvV) : Bool → KnotH → Nat → H → RM H := fun _ k d e => inferBodyH k fe d e
def inferIOB (fe : EnvV) : Bool → KnotH → Nat → H → RM H := fun _ k d e => inferBodyIOH k fe d e

end ConLecheX86.Model
