-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
module
public import ConLecheX86.M3a.RedBase
public import ConLecheX86.M3a.Scope
public import ConLecheX86.M4a.Env

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

namespace Red

/-! ## Interning a con-leche value (by structural recursion) -/

/-- Intern a con-leche level, bottom up. -/
def internLevel : Level → RM Handle
  | .zero => runW (·.mkLZero)
  | .succ u => do
    let hu ← internLevel u
    runW (·.mkLSucc hu)
  | .max u v => do
    let hu ← internLevel u
    let hv ← internLevel v
    runW (·.mkLMax hu hv)
  | .imax u v => do
    let hu ← internLevel u
    let hv ← internLevel v
    runW (·.mkLIMax hu hv)
  | .param n => do
    let hn ← nameH n
    runW (·.mkLParam hn)

/-- Intern a list of levels, in order. -/
def internLevels : List Level → RM (List Handle)
  | [] => pure []
  | u :: us => do
    let h ← internLevel u
    let hs ← internLevels us
    pure (h :: hs)

/-- Intern a con-leche expression, bottom up, children left to right. -/
def internExpr : Expr → RM Handle
  | .bvar i => mkE (.bvar i)
  | .fvar _ _ => throw .exhausted
  | .sort u => do
    let hu ← internLevel u
    mkE (.sort hu)
  | .const n us => do
    let hn ← nameH n
    let hus ← internLevels us
    let hl ← mkLs hus
    mkE (.const hn hl)
  | .app f a => do
    let hf ← internExpr f
    let ha ← internExpr a
    mkE (.app hf ha)
  | .lam ty b => do
    let hty ← internExpr ty
    let hb ← internExpr b
    mkE (.lam hty hb)
  | .forallE ty b => do
    let hty ← internExpr ty
    let hb ← internExpr b
    mkE (.forallE hty hb)
  | .letE ty v b => do
    let hty ← internExpr ty
    let hv ← internExpr v
    let hb ← internExpr b
    mkE (.letE hty hv hb)
  | .lit (.natVal v) => mkE (.natLit v)
  | .lit (.strVal s) => do
    let hs ← runW (·.internS s)
    mkE (.strLit hs)
  | .lit (.byteArrayVal b) => do
    let hs ← runW (·.internB b)
    mkE (.strLit (hs + byteMark))
  | .proj sn i e => do
    let hn ← nameH sn
    let he ← internExpr e
    mkE (.proj hn i he)

/-- Intern a list of expressions, in order. -/
def internExprs : List Expr → RM (List Handle)
  | [] => pure []
  | e :: es => do
    let h ← internExpr e
    let hs ← internExprs es
    pure (h :: hs)

/-! ## Decoding in the monad (a failed decode gives up) -/

/-- Decode an expression handle. -/
@[inline] def decE (h : Handle) : RM Expr := readS (·.decodeE h)

/-- Decode a level handle. -/
@[inline] def decL (h : Handle) : RM Level := readS (·.decodeL h)

/-- Decode a list of expression handles. -/
@[inline] def decEs (hs : List Handle) : RM (List Expr) := readS (·.decEs hs)

/-- Decode a list of level handles. -/
@[inline] def decLs (hs : List Handle) : RM (List Level) := readS (·.decLs hs)

/-- Decode a list of name handles. -/
@[inline] def decNs (hs : List Handle) : RM (List Name) := readS (·.decNs hs)

/-- Decode a constant value on handles. -/
@[inline] def decCV (cv : CValH) : RM ConstantVal := readS (·.decCV cv)

def lookupNameS (st : Store) : Name → Option Handle
  | .anonymous => st.index[Node.n .anonymous]?
  | .str p s => do
    let hp ← lookupNameS st p
    let hs ← st.index[Node.s s]?
    st.index[Node.n (.str hp hs)]?
  | .num p k => do
    let hp ← lookupNameS st p
    st.index[Node.n (.num hp k)]?

/-- con-leche `fe.find?` as a function of names (decoded record). -/
def findD (st : Store) (fe : EnvV) (n : Name) : Option ConstantInfo :=
  (lookupNameS st n).bind fun h => (fe.findV st h).bind st.decCI

/-- con-leche `fe.findTable?` as a function of names (decoded table). -/
def findTableD (st : Store) (fe : EnvV) (n : Name) : Option ProjTable :=
  (lookupNameS st n).bind fun h => (fe.findTableV st h).bind st.decPT

/-- `Expr.lamBody n e` on handles: the body under `n` leading λs (under all of them where there
are fewer). A pure walk (not decode-based). -/
def lamBodyS (st : Store) : Nat → Handle → Option Handle
  | 0, h => some h
  | n + 1, h =>
    match st.viewE? h with
    | some (.lam _ b) => lamBodyS st n b
    | some _ => some h
    | none => none

/-! ## Decode-based pure readers -/

/-- con-leche `notProofFast fe.find? fe.findTable? m`. Decode-based (read-only). -/
def notProofFastD (fe : EnvV) (m : Handle) : RM Bool := do
  let mE ← decE m
  let st := (← get).store
  pure (notProofFast (findD st fe) (findTableD st fe) mE)

/-- con-leche `isProofFast fe.find? fe.findTable? m`. Decode-based (read-only). -/
def isProofFastD (fe : EnvV) (m : Handle) : RM Bool := do
  let mE ← decE m
  let st := (← get).store
  pure (isProofFast (findD st fe) (findTableD st fe) mE)

/-- con-leche `formerNeverZero cvT us`. Decode-based (read-only). -/
def formerNeverZeroD (cvT : CValH) (us : List Handle) : RM Bool := do
  let cvTD ← decCV cvT
  let usL ← decLs us
  pure (formerNeverZero cvTD usL)

/-- con-leche `(Level.zeronessOf s).isNever`. Decode-based (read-only). -/
def zeronessNeverD (s : Handle) : RM Bool := do
  let sL ← decL s
  pure (Level.zeronessOf sL).isNever

/-- con-leche's fabrication guard of `majorToCtorI`: `Expr.wscopedBC d fab &&
Expr.looseBVarsBounded 0 fab && Expr.leafGuard fab major`. The first test is the walk over the nodes (`wscopedBW`: a named variable counts as open), the
others are decode-based (read-only). The run stops at a depth above `2 ^ 29`: no variable is open there. -/
def fabGuardD (d : Nat) (fab major : Handle) : RM Bool := do
  if 2 ^ 29 < d then throw .exhausted
  else do
    let b ← readS (wscopedBW · d fab)
    let fabE ← decE fab
    let majorE ← decE major
    pure (b && Expr.looseBVarsBounded 0 fabE && Expr.leafGuard fabE majorE)

end Red

end ConLecheX86.Model
