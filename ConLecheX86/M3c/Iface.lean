module

public import ConLeche.Cached.CoreC
public import ConLecheX86.M3k.Model
public import ConLecheX86.M3b.Iface
public import ConLecheX86.M3a.WhnfCore
public import ConLecheX86.M3a.Abstract
public import ConLecheX86.M4a.Names
public import ConLecheX86.M3a.Shared
public import ConLecheX86.M3a.Iota

@[expose] public section

namespace ConLecheX86.Model.M3c

open ConLeche ConLeche.Cached

/-- A string node's string. -/
def viewS (h : H) : RM String := do
  match (← get).store.viewS? h with
  | some v => pure v
  | none => throw .exhausted

def maxNatSizeH : RM Nat := do pure (← get).maxNatSize

/-- The level handles of a level list. -/
def levelsH (us : H) : RM (List H) := do
  match (← get).store.viewLs? us with
  | some l => pure l
  | none => throw .exhausted

/-- `Expr.hasFvar` of the decoded term (header flag, M1 `hasFV_spec`). -/
def hasFvarH (h : H) : RM Bool := do pure ((← get).store.hasFV h)

/-- M1's intern of any node in the monad (`liftW`); a node that does not fit or a full arena stops. -/
@[inline] def internH (v : Node) : RM H := liftW (·.intern v)

@[inline] def mkAppH (f a : H) : RM H := mkE (.app f a)
@[inline] def mkConstH (n us : H) : RM H := mkE (.const n us)
@[inline] def mkFVarH (idx : Nat) (ty : H) : RM H := liftW (·.mkFVar idx ty)
@[inline] def mkLamH (t b : H) : RM H := mkE (.lam t b)
@[inline] def mkProjH (S : H) (i : Nat) (e : H) : RM H := mkE (.proj S i e)
@[inline] def mkNatLitH (n : Nat) : RM H := mkE (.natLit n)

/-- The level `zero`. -/
@[inline] def levelZeroH : RM H := mkL .zero
/-- The level list `[zero]`. -/
def levelsZero1H : RM H := do
  let z ← levelZeroH
  internH (.ls [z])

/-- Whether the name handle `n` is the well-known name `w`. -/
@[inline] def wkIs (fe : EnvV) (n : H) (w : WkN) : Bool := nameIs fe.wk n w

/-- `Expr.const w us` for a well-known name `w`. -/
@[inline] def mkConstWk (fe : EnvV) (w : WkN) (us : H) : RM H := mkConstH (fe.wk.get w) us

/-- The name a name handle denotes (for con-leche's level functions on decoded data). -/
def decNameH (n : H) : RM Name := do
  match (← get).store.decodeN n with
  | some N => pure N
  | none => throw .exhausted

/-- Whether a level-list handle denotes `[]` (one node kind test). -/
@[inline] def levelsNilQH (us : H) : RM Bool := do
  pure ((← get).store.viewLs? us == some [])

/-- `FEnv.natLit` at the view (M4a's `natLitH`, `natLitH_eq`). -/
@[inline] def natLitV (fe : EnvV) : RM Bool := do pure (natLitH (← get).store fe fe.wk)

/-- `FEnv.strLit` at the view (M4a's `strLitH`, `strLitH_eq`). -/
@[inline] def strLitV (fe : EnvV) : RM Bool := do pure (strLitH (← get).store fe fe.wk)

/-- `Expr.abstract1C e d` (M3a's `abs1W`, no walk memo; its link `abs1W_spec`). -/
@[inline] def abs1H (e : H) (d : Nat) : RM H := Red.runW (abs1W memoNever · e d)

/-- The miss path of `constValAtM`: the const node's definition, its value at the
node's levels; anything else is con-leche's `.internal` (stops). -/
def constValMissH (fe : EnvV) (c : H) : RM H := do
  match ← viewE c with
  | .const n us =>
    match ← findC fe n with
    | some (.defnInfo cv v _) => instLevelParamsH cv.lps us v
    | _ => throw .exhausted
  | _ => throw .exhausted

/-- The level-instantiated value of the definition of const node `c`, through the cache. -/
@[inline] def constValH (fe : EnvV) (c : H) : RM H := constValAtFH fe (constValMissH fe) c

/-- `isEquivListLM` on two level-list handles. -/
def isEquivLsH (us vs : H) : RM (Option Bool) := do
  isEquivListLH (← levelsH us) (← levelsH vs)

end ConLecheX86.Model.M3c

namespace ConLecheX86.Model.M3c

open ConLeche ConLeche.Cached

end ConLecheX86.Model.M3c
