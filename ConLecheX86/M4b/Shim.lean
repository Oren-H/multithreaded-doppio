-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M4b.Base
public import ConLecheX86.M3a.LevelInst
public import ConLecheX86.M3a.Inst1
public import ConLecheX86.M3a.InstList
public import ConLecheX86.M3a.Lift
public import ConLecheX86.M3a.Abstract
public import ConLeche.Kernel.Basis
public import ConLeche.Kernel.Basis.Names
public import ConLeche.Kernel.Env
public import ConLeche.Kernel.Expr
public import ConLeche.Kernel.StdAxioms
public import ConLeche.Kernel.TrustAxioms
public import ConLeche.Kernel.PropWhen
public import ConLeche.Kernel.CheckerBase

@[expose] public section

namespace ConLecheX86.Model.Ind

open ConLeche ConLecheX86.Model

variable {σ : Type} [IndCtx σ]

/-! ## Tags (con-ron's handles carry their kind; here it is read off the node) -/

inductive ETag where
  | bvar | fvar | sort | const | app | lam | forallE | letE | lit | proj
  deriving DecidableEq, Repr, Inhabited

/-- con-ron's `EIdx.tag`: the kind of the expression node at `h` (both literal kinds are
`ETag.lit`); a handle that is no expression node is con-ron's `failDanglingE`. -/
def tagOf (h : Handle) : AM σ ETag := do
  match (← getStore).viewE? h with
  | some (.bvar _) => pure .bvar
  | some (.fvar _ _) => pure .fvar
  | some (.sort _) => pure .sort
  | some (.const _ _) => pure .const
  | some (.app _ _) => pure .app
  | some (.lam _ _) => pure .lam
  | some (.forallE _ _) => pure .forallE
  | some (.letE _ _ _) => pure .letE
  | some (.natLit _) | some (.strLit _) => pure .lit
  | some (.proj _ _ _) => pure .proj
  | none => failDanglingE

/-! ## Records (con-ron's names for M4a's fields) -/

def _root_.ConLecheX86.Model.CValH.levelParams (c : CValH) : List Handle := c.lps
def _root_.ConLecheX86.Model.CInfoH.toConstantVal (c : CInfoH) : CValH := c.cv
def _root_.ConLecheX86.Model.CInfoH.name (c : CInfoH) : Handle := c.cv.name
/-- con-ron `IDeclaration.names`:
the names a declaration record declares. -/
def _root_.ConLecheX86.Model.DeclH.names : DeclH → List Handle
  | .axiomDecl cv | .defnDecl cv .. | .thmDecl cv .. | .opaqueDecl cv .. => [cv.name]
  | .quotDecl _ cv => [cv.name]
  | .indDecl block _ => block.map (·.name)
def _root_.ConLecheX86.Model.ProjTableH.entry (t : ProjTableH) (i : Nat) : ProjEntryH := t.entryH i

/-- con-ron `internName`: a name interned bottom-up, the prefix first, then
(for `str`) the string node. -/
def internName (n : Name) : AM σ Handle :=
  match n with
  | .anonymous => internNNode .anonymous
  | .str pre s => do
    let p ← internName pre
    let sh ← internS s
    internNNode (.str p sh)
  | .num pre k => do
    let p ← internName pre
    internNNode (.num p k)

def pinEmptyLevels : AM σ Handle := internLsNode []
/-- The handle of `String.ofByteArray`. -/
def pinStringOfByteArray : AM σ Handle := internName stringOfByteArrayName
/-- con-ron `pinListNil`. -/
def pinListNil : AM σ Handle := internName listNilName
/-- con-ron `pinListCons`. -/
def pinListCons : AM σ Handle := internName listConsName
/-- The handle of `ByteArray.mk`. -/
def pinByteArrayMk : AM σ Handle := internName byteArrayMkName
/-- The handle of `Array.mk`. -/
def pinArrayMk : AM σ Handle := internName arrayMkName
/-- The handle of `UInt8.ofNat`. -/
def pinUInt8OfNat : AM σ Handle := internName uint8OfNatName
/-- con-ron `pinBool`. -/
def pinBool : AM σ Handle := internName boolName
/-- con-ron `pinBoolTrue`. -/
def pinBoolTrue : AM σ Handle := internName boolTrueName
/-- con-ron `pinBoolFalse`. -/
def pinBoolFalse : AM σ Handle := internName boolFalseName
/-- con-ron `pinQuot`. -/
def pinQuot : AM σ Handle := internName quotName

/-! ## Interning a transient value (the reference walks' last step) -/

/-- A level interned bottom-up (children first). -/
def internLevel : Level → AM σ Handle
  | .zero => internLNode .zero
  | .succ u => do
    let a ← internLevel u
    internLNode (.succ a)
  | .max u v => do
    let a ← internLevel u
    let b ← internLevel v
    internLNode (.max a b)
  | .imax u v => do
    let a ← internLevel u
    let b ← internLevel v
    internLNode (.imax a b)
  | .param n => do
    let p ← internName n
    internLNode (.param p)

/-- A level list interned: each level, in order, then the list node. -/
def internLevels (us : List Level) : AM σ Handle := do
  let hs ← us.mapM internLevel
  internLsNode hs

def _root_.ConLecheX86.Model.EnvV.find? (fe : EnvV) (n : Handle) : AM σ (Option CInfoH) := do
  return EnvV.findV (← getStore) fe n
def _root_.ConLecheX86.Model.EnvV.findTable? (fe : EnvV) (T : Handle) : AM σ (Option ProjTableH) := do
  return EnvV.findTableV (← getStore) fe T
/-- con-ron `IFEnv.push`: the constant
consed onto the overlay. con-ron's literal-flag update has no counterpart: `EnvV` carries no flags. -/
def _root_.ConLecheX86.Model.EnvV.push (fe : EnvV) (ci : CInfoH) : EnvV := fe.pushOvl ci
/-- con-ron `IFEnv.popTemp`: the inverse of a temporary `push`. On the value `EnvV` (con-leche's overlay
form) it drops the newest overlay entry; the name and the saved row of con-ron's in-place index are not
needed. -/
def _root_.ConLecheX86.Model.EnvV.popTemp (fe : EnvV) (_n : Handle) (_prev : Option CInfoH) : EnvV :=
  { fe with ovl := fe.ovl.tail }
/-- con-ron `IFEnv.setFlags`: `EnvV` carries no literal flags (the core computes con-leche's `natLit`/
`strLit` from the view itself), so restoring them is the identity. -/
def _root_.ConLecheX86.Model.EnvV.setFlags (fe : EnvV) (_natLit _strLit : Bool) : EnvV := fe
/-- con-ron `IFEnv.natLit`, read ONLY as `setFlags`' argument (the identity): `EnvV` has no flag; `false`
claims nothing. -/
def _root_.ConLecheX86.Model.EnvV.natLit (_fe : EnvV) : Bool := false
/-- con-ron `IFEnv.strLit`, read only as `setFlags`' argument and in an error message. -/
def _root_.ConLecheX86.Model.EnvV.strLit (_fe : EnvV) : Bool := false

/-! ## The walks -/

/-! ### Application spines and telescopes (transcribed) -/

/-- con-ron `getAppFn`: the head of
an application spine. -/
def getAppFn : Nat → Handle → AM σ Handle
  | 0, _ => fail (.internal "fuel exhausted: getAppFn")
  | fuel + 1, h => do
    if (← tagOf h) == ETag.app then
      match ← viewApp h with
      | none => failDanglingE
      | some (f, _) => getAppFn fuel f
    else pure h

/-- con-ron `getAppArgs`: the
arguments of an application spine, outermost last. -/
def getAppArgs : Nat → Handle → AM σ (List Handle)
  | 0, _ => fail (.internal "fuel exhausted: getAppArgs")
  | fuel + 1, h => do
    if (← tagOf h) == ETag.app then
      match ← viewApp h with
      | none => failDanglingE
      | some (f, a) => do
        let as ← getAppArgs fuel f
        pure (as ++ [a])
    else pure []

/-- con-ron `mkAppN`: apply to a list
of arguments. Structural on the list, so no fuel. -/
def mkAppN (f : Handle) : List Handle → AM σ Handle
  | [] => pure f
  | a :: as => do
    let g ← internE (.app f a)
    mkAppN g as

/-- con-ron `stripLams`: strip `k`
leading λs. Structural on `k`, so no fuel. -/
def stripLams : Nat → Handle → AM σ (Option (List Handle × Handle))
  | 0, h => pure (some ([], h))
  | k + 1, h => do
    if (← tagOf h) == ETag.lam then
      match ← viewBind h with
      | none => failDanglingE
      | some (ty, b) => do
        match ← stripLams k b with
        | some p => pure (some (ty :: p.1, p.2))
        | none => pure none
    else pure none

/-- con-ron `stripPis`: strip `k`
leading `∀`s. -/
def stripPis : Nat → Handle → AM σ (Option (List Handle × Handle))
  | 0, h => pure (some ([], h))
  | k + 1, h => do
    if (← tagOf h) == ETag.forallE then
      match ← viewBind h with
      | none => failDanglingE
      | some (ty, b) => do
        match ← stripPis k b with
        | some p => pure (some (ty :: p.1, p.2))
        | none => pure none
    else pure none

/-- con-ron `piResult`: the body of
a syntactic `∀`-telescope. -/
def piResult : Nat → Handle → AM σ Handle
  | 0, _ => fail (.internal "fuel exhausted: piResult")
  | fuel + 1, h => do
    if (← tagOf h) == ETag.forallE then
      match ← viewBind h with
      | none => failDanglingE
      | some (_, b) => piResult fuel b
    else pure h

/-- con-ron `fvarTypeD`: the type
annotation of a free-variable leaf (the expression itself otherwise). -/
def fvarTypeD (h : Handle) : AM σ Handle := do
  if (← tagOf h) == ETag.fvar then
    match ← viewFVarTy h with
    | none => failDanglingE
    | some ty => pure ty
  else pure h

def bvarBoundGoSh (memo : Std.HashMap Handle Nat) :
    Nat → Handle → AM σ (Nat × Std.HashMap Handle Nat)
  | 0, _ => fail (.internal "fuel exhausted: bvarBound")
  | fuel + 1, h => do
    match memo[h]? with
    | some r => pure (r, memo)
    | none => do
      let p : Nat × Std.HashMap Handle Nat ← match ← view h with
        | .bvar i => pure (i + 1, memo)
        | .fvar _ _ | .sort _ | .const _ _ | .natLit _ | .strLit _ => pure (0, memo)
        | .app f a => do
          let (rf, memo) ← bvarBoundGoSh memo fuel f
          let (ra, memo) ← bvarBoundGoSh memo fuel a
          pure (max rf ra, memo)
        | .lam ty b | .forallE ty b => do
          let (rt, memo) ← bvarBoundGoSh memo fuel ty
          let (rb, memo) ← bvarBoundGoSh memo fuel b
          pure (max rt (rb - 1), memo)
        | .letE ty v b => do
          let (rt, memo) ← bvarBoundGoSh memo fuel ty
          let (rv, memo) ← bvarBoundGoSh memo fuel v
          let (rb, memo) ← bvarBoundGoSh memo fuel b
          pure (max (max rt rv) (rb - 1), memo)
        | .proj _ _ sub => bvarBoundGoSh memo fuel sub
      pure (p.1, p.2.insert h p.1)

def fvarRangeGoSh (memo : Std.HashMap Handle Nat) :
    Nat → Handle → AM σ (Nat × Std.HashMap Handle Nat)
  | 0, _ => fail (.internal "fuel exhausted: fvarRange")
  | fuel + 1, h => do
    match memo[h]? with
    | some r => pure (r, memo)
    | none => do
      let p : Nat × Std.HashMap Handle Nat ← match ← view h with
        | .fvar idx _ => pure (idx + 1, memo)
        | .bvar _ | .sort _ | .const _ _ | .natLit _ | .strLit _ => pure (0, memo)
        | .app f a => do
          let (rf, memo) ← fvarRangeGoSh memo fuel f
          let (ra, memo) ← fvarRangeGoSh memo fuel a
          pure (max rf ra, memo)
        | .lam ty b | .forallE ty b => do
          let (rt, memo) ← fvarRangeGoSh memo fuel ty
          let (rb, memo) ← fvarRangeGoSh memo fuel b
          pure (max rt rb, memo)
        | .letE ty v b => do
          let (rt, memo) ← fvarRangeGoSh memo fuel ty
          let (rv, memo) ← fvarRangeGoSh memo fuel v
          let (rb, memo) ← fvarRangeGoSh memo fuel b
          pure (max (max rt rv) rb, memo)
        | .proj _ _ sub => fvarRangeGoSh memo fuel sub
      pure (p.1, p.2.insert h p.1)

/-- con-ron `bvarB`: the loose-bvar
bound the checker reads: M1's header field, or, on the saturated branch alone, the exact
memoized recomputation. A handle that is no expression node is con-ron's dangling stop. -/
def bvarB (fuel : Nat) (e : Handle) : AM σ Nat := do
  let st ← getStore
  match st.viewE? e with
  | none => failDanglingE
  | some _ =>
    let r := st.lbr e
    if r == satLbr then return (← bvarBoundGoSh ∅ fuel e).1 else pure r

/-- con-ron `fvarB`: the fvar range.
M1's header has no range field (only the bit), so this is con-ron's saturated branch always:
the exact memoized walk. -/
def fvarB (fuel : Nat) (e : Handle) : AM σ Nat := do
  return (← fvarRangeGoSh ∅ fuel e).1

set_option linter.unusedVariables false in
/-- con-ron `hasFvarFast`: the
executed `hasFvar`. con-ron reads `fvarB != 0`; here M1's header bit `Store.hasFV`, which is
`Expr.hasFvar` of the decode (`hasFV_spec`), and `(fvarRange != 0) = hasFvar` is con-leche's
`fvarRange_bne_zero`: the same value, read in `O(1)`. -/
def hasFvarFast (fuel : Nat) (e : Handle) : AM σ Bool := do
  let st ← getStore
  match st.viewE? e with
  | none => failDanglingE
  | some _ => pure (st.hasFV e)

def looseBVarsBoundedFast (fuel k : Nat) (e : Handle) : AM σ Bool := do
  let r ← bvarB fuel e
  pure (decide (r ≤ k))

set_option linter.unusedVariables false in
/-- M3a's walk `inst1W`.
con-ron `instantiate1Fast`:
`Expr.instantiate1 e v d`. -/
def instantiate1Fast (fuel : Nat) (e v : Handle) (d : Nat := 0) : AM σ Handle :=
  runStoreW (inst1W · e v d)

set_option linter.unusedVariables false in
/-- M3a's walk `liftLBW`.
con-ron `liftLooseBVarsFast`:
`Expr.liftLooseBVars amount c e`. -/
def liftLooseBVarsFast (fuel amount c : Nat) (e : Handle) : AM σ Handle :=
  runStoreW (liftLBW memoNever · amount e c)

set_option linter.unusedVariables false in
/-- M3a's walk `abs1W`.
con-ron `abstract1Fast`:
`Expr.abstract1 e d k`. -/
def abstract1Fast (fuel : Nat) (e : Handle) (d : Nat) (k : Nat := 0) : AM σ Handle :=
  runStoreW (abs1W memoNever · e d k)

set_option linter.unusedVariables false in
/-- M3a's walk `absRangeW`.
con-ron `abstractRangeFast`:
`Expr.abstractRange e d k c`. con-ron's `k = 0` shortcut is
not taken (at `k = 0` `abstractRange` is the identity, so the read-back re-interns to the same
handle on a well-formed store). -/
def abstractRangeFast (fuel : Nat) (e : Handle) (d k c : Nat) : AM σ Handle :=
  runStoreW (absRangeW memoNever · e d k c)

set_option linter.unusedVariables false in
/-- M3a's walk `instLiftW`.
con-ron `instantiateLiftFast`: `Expr.instantiateLift e ws d`, where `vs`
is in PUSH order (innermost binder last) and `ws` is con-leche's list, innermost first: `ws` is the
REVERSE of `vs` read back (con-ron's `InstLVec st vs ws := denoteEList st vs.toList = some
ws.reverse`). -/
def instantiateLiftFast (fuel : Nat) (e : Handle) (vs : Array Handle) (d : Nat := 0) :
    AM σ Handle :=
  runStoreW (instLiftW memoNever · e vs.reverse d)

set_option linter.unusedVariables false in
def instLPFast (fuel : Nat) (ks : List Handle) (us : Handle) (e : Handle) : AM σ Handle := do
  let usL ← viewLs us
  runStoreW (instLPW (fun _ _ => true) · ks usL e)

set_option linter.unusedVariables false in
def instantiateListFastSh (fuel : Nat) (e : Handle) (vs : Array Handle) (d : Nat := 0) :
    AM σ Handle :=
  runStoreW (instListW memoNever · e vs.reverse d)

/-! ## The core's leftovers -/

def zeroLevel : AM σ Handle := internLNode .zero

def sortOneSh : AM σ Handle := do
  let z ← internLNode .zero
  let s ← internLNode (.succ z)
  internSortE s

def constESh (n : Handle) : AM σ Handle := do
  let us ← pinEmptyLevels
  internE (.const n us)

/-! ### `reservedRecName` -/

/-- con-ron `litGuardNames`: the
fourteen names, interned, in con-leche's order. -/
def litGuardNamesSh : AM σ (List Handle) := ConLeche.litGuardNames.mapM internName

/-- con-ron `natOpNames`. -/
def natOpNamesSh : AM σ (List Handle) := ConLeche.natOpNames.mapM internName

/-- con-ron `natDivModNames`. -/
def natDivModNamesSh : AM σ (List Handle) := ConLeche.natDivModNames.mapM internName

/-- The names of the certified byte array operations. -/
def byteOpNamesSh : AM σ (List Handle) := ConLeche.byteOpNames.mapM internName

/-- `String.ofList` and `Char.ofNat`. -/
def ofListGateNamesSh : AM σ (List Handle) := ConLeche.ofListGateNames.mapM internName

def reservedRecBoolSh (n : Handle) : AM σ Bool := do
  let b ← pinBool
  if n == b then pure true
  else do
    let t ← pinBoolTrue
    if n == t then pure true
    else do
      let f ← pinBoolFalse
      pure (n == f)

/-- con-ron `reservedRecName`:
a name no block RECURSOR may take. The cited `||` chain, each list interned (handle equality). -/
def reservedRecName (n : Handle) : AM σ Bool := do
  let ls ← litGuardNamesSh
  if ls.contains n then pure true
  else do
    let os ← natOpNamesSh
    if os.contains n then pure true
    else do
      let ds ← natDivModNamesSh
      if ds.contains n then pure true
      else do
        let bs ← byteOpNamesSh
        if bs.contains n then pure true
        else do
          let gs ← ofListGateNamesSh
          if gs.contains n then pure true
          else reservedRecBoolSh n

/-! ### Opening a telescope at free variables -/

/-- con-ron `openPisAtFvars`:
open the first `n` `∀`-binders at fresh free variables `i..i+n-1`. Structural on `n`. -/
def openPisAtFvars : Nat → Handle → Nat → AM σ (Option (List Handle × Handle))
  | 0, e, _ => pure (some ([], e))
  | n + 1, h, i => do
    if (← tagOf h) == ETag.forallE then
      match ← view h with
      | .forallE dom body => do
        let fv ← internE (.fvar i dom)
        let b ← instantiate1Fast coreWalkFuel body fv 0
        match ← openPisAtFvars n b (i + 1) with
        | some (fvs, e) => pure (some (fv :: fvs, e))
        | none => pure none
      | _ => pure none
    else pure none

def openPisRawGoSh (acc : Array Handle) :
    Nat → Handle → Nat → AM σ (Option (List Handle × Array Handle × Handle))
  | 0, e, _ => pure (some ([], acc, e))
  | n + 1, h, i => do
    if (← tagOf h) == ETag.forallE then
      match ← view h with
      | .forallE dom body => do
        let d ← instantiateListFastSh coreWalkFuel dom acc 0
        let fv ← internE (.fvar i d)
        match ← openPisRawGoSh (acc.push fv) n body (i + 1) with
        | some (fvs, acc', e) => pure (some (fv :: fvs, acc', e))
        | none => pure none
      | _ => pure none
    else pure none

/-- con-ron `openPisAtFvarsF`: the raw opening, then the residual in one
`instantiateList` pass. -/
def openPisAtFvarsF (n : Nat) (e : Handle) (i : Nat) :
    AM σ (Option (List Handle × Handle)) := do
  match ← openPisRawGoSh #[] n e i with
  | some (fvs, acc, r) => pure (some (fvs, ← instantiateListFastSh coreWalkFuel r acc 0))
  | none => pure none

/-! ### `structUsedLater` -/

@[inline] def hasLooseBVarBInsSh (e : Handle) (i : Nat)
    (r : Bool × Std.HashMap (Handle × Nat) Bool) :
    Bool × Std.HashMap (Handle × Nat) Bool :=
  (r.1, r.2.insert (e, i) r.1)

def hasLooseBVarBGoSh (memo : Std.HashMap (Handle × Nat) Bool) (i : Nat) :
    Nat → Handle → AM σ (Bool × Std.HashMap (Handle × Nat) Bool)
  | 0, _ => fail (.internal "fuel exhausted: hasLooseBVarB")
  | fuel + 1, h => do
    let bb ← bvarB fuel h
    if bb ≤ i then pure (false, memo) else
    match ← view h with
    | .bvar j => pure (i == j, memo)
    | .fvar _ _ => pure (false, memo)
    | .sort _ => pure (false, memo)
    | .const _ _ => pure (false, memo)
    | .natLit _ => pure (false, memo)
    | .strLit _ => pure (false, memo)
    | v =>
      match memo[(h, i)]? with
      | some r => pure (r, memo)
      | none => do
        let r ← match v with
          | .app f a => do
            match ← hasLooseBVarBGoSh memo i fuel f with
            | (true, memo) => pure (true, memo)
            | (false, memo) => hasLooseBVarBGoSh memo i fuel a
          | .lam ty b => do
            match ← hasLooseBVarBGoSh memo i fuel ty with
            | (true, memo) => pure (true, memo)
            | (false, memo) => hasLooseBVarBGoSh memo (i + 1) fuel b
          | .forallE ty b => do
            match ← hasLooseBVarBGoSh memo i fuel ty with
            | (true, memo) => pure (true, memo)
            | (false, memo) => hasLooseBVarBGoSh memo (i + 1) fuel b
          | .letE t v b => do
            match ← hasLooseBVarBGoSh memo i fuel t with
            | (true, memo) => pure (true, memo)
            | (false, memo) => do
              match ← hasLooseBVarBGoSh memo i fuel v with
              | (true, memo) => pure (true, memo)
              | (false, memo) => hasLooseBVarBGoSh memo (i + 1) fuel b
          | .proj _ _ sub => hasLooseBVarBGoSh memo i fuel sub
          | _ => pure (false, memo)
        pure (hasLooseBVarBInsSh h i r)

def hasLooseBVarBFastSh (i : Nat) (e : Handle) : AM σ Bool := do
  pure (← hasLooseBVarBGoSh ∅ i coreWalkFuel e).1

def structUsedLater (cty : Handle) (nP j : Nat) : AM σ Bool := do
  match ← stripPis (nP + j + 1) cty with
  | some (_, rest) => hasLooseBVarBFastSh 0 rest
  | none => pure false

/-! ### The former's result sort -/

/-- con-ron `formerResSort`: the
sort a stored type ends in, `none` where it does not end in one. -/
def formerResSortSh (ty : Handle) : AM σ (Option Handle) := do
  let pr ← piResult coreWalkFuel ty
  if (← tagOf pr) == ETag.sort then
    match ← viewSort pr with
    | none => failDanglingE
    | some s => pure (some s)
  else pure none

/-- con-ron `formerDefHeaded`:
a stored former that does not show its telescope. -/
def formerDefHeaded (cv : CValH) : AM σ Bool := do
  match ← formerResSortSh cv.type with
  | some _ => pure false
  | none => pure true

/-- con-ron `formerZ`: the family's
result-sort zero-ness datum, the level read back; where the sort is not read, `ifAllZero []`. -/
def formerZ (cvT : CValH) : AM σ PropWhen := do
  match ← formerResSortSh cvT.type with
  | some s => do
    let l ← readLevelM s
    pure (Level.zeronessOf l)
  | none => pure (.ifAllZero [])

/-! ### `litShapeOk` and its fourteen guards -/

/-- con-ron `natIndOk`. -/
def natIndOkSh : Option CInfoH → AM σ Bool
  | some (.indInfo cv _) => do
    let s1 ← sortOneSh
    pure (cv.levelParams.isEmpty && cv.type == s1)
  | _ => pure false

/-- con-ron `natZeroOk`. -/
def natZeroOkSh : Option CInfoH → AM σ Bool
  | some (.ctorInfo cv _ _ _) => do
    let nt ← internName natName
    let nc ← constESh nt
    pure (cv.levelParams.isEmpty && cv.type == nc)
  | _ => pure false

/-- con-ron `natSuccOk`. -/
def natSuccOkSh : Option CInfoH → AM σ Bool
  | some (.ctorInfo cv _ _ _) => do
    if !cv.levelParams.isEmpty then pure false else do
      let nt ← internName natName
      let nc ← constESh nt
      if (← tagOf cv.type) == ETag.forallE then
        match ← view cv.type with
        | .forallE dom body => pure (dom == nc && body == nc)
        | _ => pure false
      else pure false
  | _ => pure false

/-- con-ron `stringTyOk`. -/
def stringTyOkSh : Option CInfoH → AM σ Bool
  | some ci => do
    let cv := ci.toConstantVal
    let s1 ← sortOneSh
    pure (cv.levelParams.isEmpty && cv.type == s1)
  | none => pure false

/-- con-ron `listTyOk`:
`List.{p} : Type p → Type p`. -/
def listTyOkSh : Option CInfoH → AM σ Bool
  | some ci => do
    let cv := ci.toConstantVal
    match cv.levelParams with
    | [p] => do
      let pl ← internLNode (.param p)
      let sp ← internLNode (.succ pl)
      let sort ← internE (.sort sp)
      if (← tagOf cv.type) == ETag.forallE then
        match ← view cv.type with
        | .forallE d b => pure (d == sort && b == sort)
        | _ => pure false
      else pure false
    | _ => pure false
  | none => pure false

/-- con-ron `listNilTyOk`. -/
def listNilTyOkSh : Option CInfoH → AM σ Bool
  | some ci => do
    let cv := ci.toConstantVal
    match cv.levelParams with
    | [p] => do
      let pl ← internLNode (.param p)
      let sp ← internLNode (.succ pl)
      let sort ← internE (.sort sp)
      let ps ← internLsNode [pl]
      let li ← internName listName
      if (← tagOf cv.type) == ETag.forallE then
        match ← view cv.type with
        | .forallE d b => do
          if d != sort then pure false else
          if (← tagOf b) == ETag.app then
            match ← view b with
            | .app f a =>
              if (← tagOf f) == ETag.const then
                match ← view f with
                | .const l1 us1 =>
                  if (← tagOf a) == ETag.bvar then
                    match ← view a with
                    | .bvar 0 => pure (l1 == li && us1 == ps)
                    | _ => pure false
                  else pure false
                | _ => pure false
              else pure false
            | _ => pure false
          else pure false
        | _ => pure false
      else pure false
    | _ => pure false
  | none => pure false

/-- con-ron `listConsTyOk`. -/
def listConsTyOkSh : Option CInfoH → AM σ Bool
  | some ci => do
    let cv := ci.toConstantVal
    match cv.levelParams with
    | [p] => do
      let pl ← internLNode (.param p)
      let sp ← internLNode (.succ pl)
      let sort ← internE (.sort sp)
      let ps ← internLsNode [pl]
      let li ← internName listName
      let b0 ← internE (.bvar 0)
      let b1 ← internE (.bvar 1)
      let b2 ← internE (.bvar 2)
      let l1 ← internE (.const li ps)
      let dom3 ← internE (.app l1 b1)
      let cod3 ← internE (.app l1 b2)
      if (← tagOf cv.type) == ETag.forallE then
        match ← view cv.type with
        | .forallE d1 r1 => do
          if d1 != sort then pure false else
          if (← tagOf r1) == ETag.forallE then
            match ← view r1 with
            | .forallE d2 r2 => do
              if d2 != b0 then pure false else
              if (← tagOf r2) == ETag.forallE then
                match ← view r2 with
                | .forallE d3 c3 => pure (d3 == dom3 && c3 == cod3)
                | _ => pure false
              else pure false
            | _ => pure false
          else pure false
        | _ => pure false
      else pure false
    | _ => pure false
  | none => pure false

def stringOfByteArrayTyOkSh : Option CInfoH → AM σ Bool
  | some ci => do
    let cv := ci.toConstantVal
    let ba ← internName byteArrayName
    let bc ← constESh ba
    let iv ← internName byteArrayIsValidUTF8Name
    let ic ← constESh iv
    let b0 ← internE (.bvar 0)
    let ap ← internE (.app ic b0)
    let st ← internName stringName
    let sc ← constESh st
    let r ← internE (.forallE ap sc)
    let ty ← internE (.forallE bc r)
    pure (cv.levelParams.isEmpty && cv.type == ty)
  | none => pure false

def byteArrayTyOkSh : Option CInfoH → AM σ Bool
  | some ci => do
    let cv := ci.toConstantVal
    let s1 ← sortOneSh
    pure (cv.levelParams.isEmpty && cv.type == s1)
  | none => pure false

def uint8TyOkSh : Option CInfoH → AM σ Bool
  | some ci => do
    let cv := ci.toConstantVal
    let s1 ← sortOneSh
    pure (cv.levelParams.isEmpty && cv.type == s1)
  | none => pure false

def byteArrayMkTyOkSh : Option CInfoH → AM σ Bool
  | some ci => do
    let cv := ci.toConstantVal
    let z ← zeroLevel
    let zs ← internLsNode [z]
    let ar ← internName arrayName
    let ac ← internE (.const ar zs)
    let u8 ← internName uint8Name
    let uc ← constESh u8
    let dom ← internE (.app ac uc)
    let ba ← internName byteArrayName
    let bc ← constESh ba
    let ty ← internE (.forallE dom bc)
    pure (cv.levelParams.isEmpty && cv.type == ty)
  | none => pure false

def uint8OfNatTyOkSh : Option CInfoH → AM σ Bool
  | some ci => do
    let cv := ci.toConstantVal
    let nt ← internName natName
    let nc ← constESh nt
    let u8 ← internName uint8Name
    let uc ← constESh u8
    let ty ← internE (.forallE nc uc)
    pure (cv.levelParams.isEmpty && cv.type == ty)
  | none => pure false

def arrayTyOkSh : Option CInfoH → AM σ Bool := listTyOkSh

def arrayMkTyOkSh : Option CInfoH → AM σ Bool
  | some ci => do
    let cv := ci.toConstantVal
    match cv.levelParams with
    | [p] => do
      let pl ← internLNode (.param p)
      let sp ← internLNode (.succ pl)
      let sort ← internE (.sort sp)
      let ps ← internLsNode [pl]
      let li ← internName listName
      let lc ← internE (.const li ps)
      let b0 ← internE (.bvar 0)
      let dom ← internE (.app lc b0)
      let ar ← internName arrayName
      let ac ← internE (.const ar ps)
      let b1 ← internE (.bvar 1)
      let cod ← internE (.app ac b1)
      let r ← internE (.forallE dom cod)
      let ty ← internE (.forallE sort r)
      pure (cv.type == ty)
    | _ => pure false
  | none => pure false

/-- con-ron `litShapeOk`: the
shape a declaration at a literal's name must have; any other name passes. The cited `if`-chain,
each name interned only when the chain reaches it. -/
def litShapeOk (c : CInfoH) : AM σ Bool := do
  let n := c.name
  let a0 ← internName natName
  if n == a0 then natIndOkSh (some (.indInfo c.toConstantVal {}))
  else if n == (← internName natZeroName) then
    natZeroOkSh (some (.ctorInfo c.toConstantVal 0 0 a0))
  else if n == (← internName natSuccName) then
    natSuccOkSh (some (.ctorInfo c.toConstantVal 0 1 a0))
  else if n == (← internName stringName) then stringTyOkSh (some c)
  else if n == (← pinStringOfByteArray) then stringOfByteArrayTyOkSh (some c)
  else if n == (← internName listName) then listTyOkSh (some c)
  else if n == (← pinListNil) then listNilTyOkSh (some c)
  else if n == (← pinListCons) then listConsTyOkSh (some c)
  else if n == (← internName byteArrayName) then byteArrayTyOkSh (some c)
  else if n == (← pinByteArrayMk) then byteArrayMkTyOkSh (some c)
  else if n == (← internName arrayName) then arrayTyOkSh (some c)
  else if n == (← pinArrayMk) then arrayMkTyOkSh (some c)
  else if n == (← internName uint8Name) then uint8TyOkSh (some c)
  else if n == (← pinUInt8OfNat) then uint8OfNatTyOkSh (some c)
  else pure true

/-! ## The checker base -/

/-- con-ron `nameNodup`: no
duplicates in a list of name HANDLES (a name comparison is a handle comparison). -/
def nameNodup : List Handle → Bool
  | [] => true
  | n :: ns => !ns.contains n && nameNodup ns

def allLevelParamsDefinedGoSh (params : List Name)
    (memo : Std.HashMap Handle Bool) : Nat → Handle → AM σ (Bool × Std.HashMap Handle Bool)
  | 0, _ => fail (.internal "fuel exhausted: allLevelParamsDefined")
  | fuel + 1, h => do
    match memo[h]? with
    | some r => pure (r, memo)
    | none => do
      let p : Bool × Std.HashMap Handle Bool ← match ← view h with
        | .bvar _ | .natLit _ | .strLit _ => pure (true, memo)
        | .sort u => do
          let l ← readLevelM u
          pure (l.allParamsDefined params, memo)
        | .const _ us => do
          let ls ← readLevelsM us
          pure (ls.all (Level.allParamsDefined params), memo)
        | .fvar _ t => allLevelParamsDefinedGoSh params memo fuel t
        | .app f a => do
          let (b₁, memo) ← allLevelParamsDefinedGoSh params memo fuel f
          if b₁ then allLevelParamsDefinedGoSh params memo fuel a
          else pure (false, memo)
        | .lam t b | .forallE t b => do
          let (b₁, memo) ← allLevelParamsDefinedGoSh params memo fuel t
          if !b₁ then pure (false, memo) else allLevelParamsDefinedGoSh params memo fuel b
        | .letE t v b => do
          let (b₁, memo) ← allLevelParamsDefinedGoSh params memo fuel t
          if !b₁ then pure (false, memo) else do
            let (b₂, memo) ← allLevelParamsDefinedGoSh params memo fuel v
            if !b₂ then pure (false, memo)
            else allLevelParamsDefinedGoSh params memo fuel b
        | .proj _ _ e => allLevelParamsDefinedGoSh params memo fuel e
      pure (p.1, p.2.insert h p.1)

/-- con-ron `allLevelParamsDefined`: one memoized DAG walk, at the parameter list read back once. -/
def allLevelParamsDefined (lps : List Handle) (e : Handle) : AM σ Bool := do
  let ks ← lps.mapM readNameM
  pure (← allLevelParamsDefinedGoSh ks ∅ coreWalkFuel e).1

/-- The names of the constants a byte array literal references (con-leche's `byteLitStored`). -/
def byteNamesSh : List Name :=
  [natName, natZeroName, natSuccName, byteArrayName, byteArrayMkName, arrayName, arrayMkName, uint8Name,
    uint8OfNatName, listName, listNilName, listConsName]

/-- The names `strLitKept` asks: the constants a string literal references
(con-leche's `strLitStored`), and `Char.ofNat`. -/
def strNamesSh : List Name := byteNamesSh ++ [stringName, stringOfByteArrayName, charOfNatName]

/-- Do all constants referenced in `e` (fvar annotations included) resolve at `fe`? The text's
resolution `ConLecheX86.Model.resolves`: con-leche's `Expr.constsResolve`, with `Char.ofNat` asked for a string
literal too. The pure walk, no memo. -/
def constsResolveSh (fe : EnvV) : Nat → Handle → AM σ Bool
  | 0, _ => fail (.internal "fuel exhausted: constsResolve")
  | fuel + 1, h => do
    match ← view h with
    | .bvar _ | .sort _ => pure true
    | .natLit _ => do
      let nt ← internName natName
      let nz ← internName natZeroName
      let ns ← internName natSuccName
      pure ((← fe.find? nt).isSome && (← fe.find? nz).isSome &&
        (← fe.find? ns).isSome)
    | .strLit w => do
      let ns ← (if w < byteMark then strNamesSh else byteNamesSh).mapM internName
      let cs ← ns.mapM fe.find?
      pure (cs.all Option.isSome)
    | .const n _ => pure (← fe.find? n).isSome
    | .fvar _ ty => constsResolveSh fe fuel ty
    | .app f a => do
      let x ← constsResolveSh fe fuel f
      if x then constsResolveSh fe fuel a else pure false
    | .lam ty body | .forallE ty body => do
      let x ← constsResolveSh fe fuel ty
      if x then constsResolveSh fe fuel body else pure false
    | .letE ty val body => do
      let x ← constsResolveSh fe fuel ty
      if !x then pure false else do
        let y ← constsResolveSh fe fuel val
        if y then constsResolveSh fe fuel body else pure false
    | .proj s _ sub => do
      if (← fe.find? s).isSome then constsResolveSh fe fuel sub else pure false

def constsResolveFGoSh (fe : EnvV) (memo : Std.HashMap Handle Bool) :
    Nat → Handle → AM σ (Bool × Std.HashMap Handle Bool)
  | 0, _ => fail (.internal "fuel exhausted: constsResolveF")
  | fuel + 1, h => do
    let v ← view h
    match v with
    | .bvar _ | .sort _ | .natLit _ | .strLit _ | .const _ _ =>
      pure (← constsResolveSh fe coreWalkFuel h, memo)
    | _ => do
      match memo[h]? with
      | some r => pure (r, memo)
      | none => do
        let p : Bool × Std.HashMap Handle Bool ← match v with
          | .fvar _ ty => constsResolveFGoSh fe memo fuel ty
          | .app f a => do
            let (b₁, memo) ← constsResolveFGoSh fe memo fuel f
            let (b₂, memo) ← constsResolveFGoSh fe memo fuel a
            pure (b₁ && b₂, memo)
          | .lam ty body | .forallE ty body => do
            let (b₁, memo) ← constsResolveFGoSh fe memo fuel ty
            let (b₂, memo) ← constsResolveFGoSh fe memo fuel body
            pure (b₁ && b₂, memo)
          | .letE ty val body => do
            let (b₁, memo) ← constsResolveFGoSh fe memo fuel ty
            let (b₂, memo) ← constsResolveFGoSh fe memo fuel val
            let (b₃, memo) ← constsResolveFGoSh fe memo fuel body
            pure (b₁ && b₂ && b₃, memo)
          | .proj s _ sub => do
            let (b, memo) ← constsResolveFGoSh fe memo fuel sub
            pure ((← fe.find? s).isSome && b, memo)
          | _ => pure (← constsResolveSh fe coreWalkFuel h, memo)
        pure (p.1, p.2.insert h p.1)

/-- con-ron `constsResolveFFast`: the executed `constsResolve` (one memoized DAG walk). -/
def constsResolveFFast (fe : EnvV) (e : Handle) : AM σ Bool := do
  pure (← constsResolveFGoSh fe ∅ coreWalkFuel e).1

def fvarTypeDs : List Handle → AM σ (List Handle)
  | [] => pure []
  | h :: hs => do
    let t ← fvarTypeD h
    let ts ← fvarTypeDs hs
    pure (t :: ts)

def mentionsConstGoSh (T : Handle) (memo : Std.HashMap Handle Bool) :
    Nat → Handle → AM σ (Bool × Std.HashMap Handle Bool)
  | 0, _ => fail (.internal "fuel exhausted: mentionsConst")
  | fuel + 1, h => do
    match ← view h with
    | .bvar _ => pure (false, memo)
    | .sort _ => pure (false, memo)
    | .natLit _ => pure (false, memo)
    | .strLit _ => pure (false, memo)
    | .const n _ => pure (n == T, memo)
    | v =>
      match memo[h]? with
      | some r => pure (r, memo)
      | none => do
        let (r, memo) ← match v with
          | .fvar _ ty => mentionsConstGoSh T memo fuel ty
          | .app f a => do
            let (b₁, memo) ← mentionsConstGoSh T memo fuel f
            let (b₂, memo) ← mentionsConstGoSh T memo fuel a
            pure (b₁ || b₂, memo)
          | .lam ty body => do
            let (b₁, memo) ← mentionsConstGoSh T memo fuel ty
            let (b₂, memo) ← mentionsConstGoSh T memo fuel body
            pure (b₁ || b₂, memo)
          | .forallE ty body => do
            let (b₁, memo) ← mentionsConstGoSh T memo fuel ty
            let (b₂, memo) ← mentionsConstGoSh T memo fuel body
            pure (b₁ || b₂, memo)
          | .letE ty val body => do
            let (b₁, memo) ← mentionsConstGoSh T memo fuel ty
            let (b₂, memo) ← mentionsConstGoSh T memo fuel val
            let (b₃, memo) ← mentionsConstGoSh T memo fuel body
            pure (b₁ || b₂ || b₃, memo)
          | .proj s _ sub => do
            let (b, memo) ← mentionsConstGoSh T memo fuel sub
            pure (s == T || b, memo)
          | _ => pure (false, memo)
        pure (r, memo.insert h r)

/-- con-ron `unresolvedConstsError`: a term that mentions `sorryAx` DECLINES; anything else REJECTS. -/
def unresolvedConstsError (where_ : String) (e : Handle) : AM σ CheckError := do
  let sa ← internName sorryAxName
  if (← mentionsConstGoSh sa ∅ coreWalkFuel e).1 then
    pure (.notImplemented s!"use of the sorryAx axiom in {where_}")
  else pure (.invalid s!"unknown constant in {where_}")

set_option linter.unusedVariables false in
/-- con-ron `checkConstantVal`: M4a owns the
constant check (`IndCtx.checkConstantVal`, M4a's `checkConstantValC .verified`); `mode` is not
read (the working model's core is at `.verified`). -/
def checkConstantVal (mode : CheckMode) (fe : EnvV) (cv : CValH)
    (allowOp allowReduce allowSorry : Bool) : AM σ Unit :=
  IndCtx.checkConstantVal fe cv allowOp allowReduce allowSorry

end ConLecheX86.Model.Ind
