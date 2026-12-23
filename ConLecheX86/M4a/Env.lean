-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M1.Store
public import ConLeche.Kernel.Env
public import ConLeche.Kernel.CoreDefs
public import ConLecheX86.M4a.WkBase
public import ConLecheX86.M2.Resolves

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

/-! ## Record types on handles -/

/-- `ConstantVal` on handles: a NAME handle, NAME handles of the level parameters, an EXPRESSION handle. -/
structure CValH where
  name : Handle
  lps : List Handle
  type : Handle
  deriving DecidableEq, Repr, Inhabited

/-- `RecRuleFire` on handles (LEVEL handles, EXPRESSION handles). -/
inductive RecRuleFireH where
  | plain
  | nested (lvls : List Handle) (pins : List Handle)
  | levels (lvls : List Handle)
  deriving DecidableEq, Repr, Inhabited

/-- `RecRule` on handles. -/
structure RecRuleH where
  ctor : Handle
  nfields : Nat
  fire : RecRuleFireH
  rhs : Handle
  deriving DecidableEq, Repr, Inhabited

/-- `IndCaps` on handles (`flags` carries no name or term). -/
structure IndCapsH where
  eta : Bool := false
  all : List Handle := []
  nparams : Nat := 0
  nIdx : Nat := 0
  ctors : List Handle := []
  neverZero : Bool := false
  flags : Option IndFlags := none
  deriving DecidableEq, Repr, Inhabited

/-- `ProjTable` on handles. -/
structure ProjTableH where
  structName : Handle
  levelParams : List Handle
  numParams : Nat
  ctor : Handle
  numFields : Nat
  bodies : Array Handle
  deriving DecidableEq, Repr, Inhabited

/-- `ProjEntry` on handles. -/
structure ProjEntryH where
  structName : Handle
  idx : Nat
  levelParams : List Handle
  numParams : Nat
  ctor : Handle
  numFields : Nat
  body : Handle
  deriving DecidableEq, Repr, Inhabited

/-- `ProjTable.entry` on handles (`bodies.getD i default`: the default handle is 0, NONE, which decodes to
nothing; con-leche's default `Expr` is never reached on an accepted path, since `findProj?` asks
`i < numFields` and an installed table has `numFields` bodies). -/
def ProjTableH.entryH (t : ProjTableH) (i : Nat) : ProjEntryH :=
  ⟨t.structName, i, t.levelParams, t.numParams, t.ctor, t.numFields, t.bodies.getD i 0⟩

/-- `ConstantInfo` on handles. -/
inductive CInfoH where
  | axiomInfo (val : CValH)
  | defnInfo (val : CValH) (value : Handle) (hint : ReducibilityHint)
  | thmInfo (val : CValH)
  | indInfo (val : CValH) (caps : IndCapsH)
  | ctorInfo (val : CValH) (numParams numFields : Nat) (induct : Handle)
  | recInfo (val : CValH) (majorIdx rulePrefix : Nat) (isK : Bool) (rules : List RecRuleH)
  deriving DecidableEq, Repr, Inhabited

inductive DeclH where
  | axiomDecl (val : CValH)
  | defnDecl (val : CValH) (value : Handle) (hint : ReducibilityHint)
  | thmDecl (val : CValH) (value : Handle)
  | opaqueDecl (val : CValH) (value : Handle)
  | quotDecl (k : QuotKind) (val : CValH)
  | indDecl (block : List CInfoH) (nP : Nat)
  deriving Repr, Inhabited

/-- The constant value of a constant record. -/
def CInfoH.cv : CInfoH → CValH
  | .axiomInfo v | .defnInfo v .. | .thmInfo v | .indInfo v _ | .ctorInfo v .. | .recInfo v .. => v

/-! ## Decodes (partial, hypothesis-free; M1's decodes underneath) -/

namespace Store

/-- A list of NAME handles. -/
def decNs (st : Store) (hs : List Handle) : Option (List Name) := hs.mapM st.decodeN

/-- A list of LEVEL handles. -/
def decLs (st : Store) (hs : List Handle) : Option (List Level) := hs.mapM st.decodeL

/-- A list of EXPRESSION handles. -/
def decEs (st : Store) (hs : List Handle) : Option (List Expr) := hs.mapM st.decodeE

/-- `ConstantVal`. -/
def decCV (st : Store) (cv : CValH) : Option ConstantVal := do
  pure ⟨← st.decodeN cv.name, ← st.decNs cv.lps, ← st.decodeE cv.type⟩

/-- `RecRuleFire`. -/
def decFire (st : Store) : RecRuleFireH → Option RecRuleFire
  | .plain => some .plain
  | .nested lv ps => do pure (.nested (← st.decLs lv) (← st.decEs ps))
  | .levels lv => do pure (.levels (← st.decLs lv))

/-- `RecRule`. -/
def decRule (st : Store) (r : RecRuleH) : Option RecRule := do
  pure ⟨← st.decodeN r.ctor, r.nfields, ← st.decFire r.fire, ← st.decodeE r.rhs⟩

/-- `IndCaps`. -/
def decCaps (st : Store) (c : IndCapsH) : Option IndCaps := do
  pure ⟨c.eta, ← st.decNs c.all, c.nparams, c.nIdx, ← st.decNs c.ctors, c.neverZero, c.flags⟩

/-- `ProjTable`. -/
def decPT (st : Store) (t : ProjTableH) : Option ProjTable := do
  pure ⟨← st.decodeN t.structName, ← st.decNs t.levelParams, t.numParams, ← st.decodeN t.ctor,
    t.numFields, (← t.bodies.toList.mapM st.decodeE).toArray⟩

/-- `ConstantInfo`. -/
def decCI (st : Store) : CInfoH → Option ConstantInfo
  | .axiomInfo v => do pure (.axiomInfo (← st.decCV v))
  | .defnInfo v x h => do pure (.defnInfo (← st.decCV v) (← st.decodeE x) h)
  | .thmInfo v => do pure (.thmInfo (← st.decCV v))
  | .indInfo v c => do pure (.indInfo (← st.decCV v) (← st.decCaps c))
  | .ctorInfo v nP nF T => do pure (.ctorInfo (← st.decCV v) nP nF (← st.decodeN T))
  | .recInfo v mI rP isK rs => do pure (.recInfo (← st.decCV v) mI rP isK (← rs.mapM st.decRule))

/-- `Declaration`. -/
def decD (st : Store) : DeclH → Option Declaration
  | .axiomDecl v => do pure (.axiomDecl (← st.decCV v))
  | .defnDecl v x h => do pure (.defnDecl (← st.decCV v) (← st.decodeE x) h)
  | .thmDecl v x => do pure (.thmDecl (← st.decCV v) (← st.decodeE x))
  | .opaqueDecl v x => do pure (.opaqueDecl (← st.decCV v) (← st.decodeE x))
  | .quotDecl k v => do pure (.quotDecl k (← st.decCV v))
  | .indDecl b nP => do pure (.indDecl (← b.mapM st.decCI) nP)

end Store

/-! ## The environment table -/

/-- **The environment table**: constants and projection tables in install order (oldest first; the
declaration number of `consts[i]` is `i + 1`). The name word (name handle ↦ declaration number, the
machine's first cache word of the name node; 0 = not declared) is M1's `Store.decl`, read with
`Store.declOf` and written only here, by `pushConst` (`Store.setDecl`). -/
structure EnvT where
  consts : Array CInfoH := #[]
  tables : Array ProjTableH := #[]
  deriving Inhabited

namespace EnvT

/-- The empty table. -/
def empty : EnvT := {}

def findH (st : Store) (E : EnvT) (n : Handle) : Option CInfoH :=
  match st.declOf n with
  | i + 1 => E.consts[i]?
  | 0 => none

/-- Whether a name handle is declared (word ≠ 0 and a record there). -/
def declared (st : Store) (E : EnvT) (n : Handle) : Bool := (E.findH st n).isSome

/-- **The install of one constant**: appended to `consts`, its name's word set to the new number. -/
def pushConst (st : Store) (E : EnvT) (c : CInfoH) : Store × EnvT :=
  (st.setDecl c.cv.name (E.consts.size + 1), { E with consts := E.consts.push c })

/-- **The projection table of a structure**, by its name handle: con-leche's `Env.findTable?` (visible
only where the name is found; the NEWEST table of that name), a scan from the newest table (machine form:
a table word on the name node, v2). -/
def findTableH (st : Store) (E : EnvT) (T : Handle) : Option ProjTableH :=
  if (E.findH st T).isSome then E.tables.toList.reverse.find? (·.structName == T) else none

/-- **What the table denotes**: con-leche's `Env` with the newest constant and table at the head. -/
def decode (st : Store) (E : EnvT) : Option Env := do
  let cs ← E.consts.toList.mapM st.decCI
  let ts ← E.tables.toList.mapM st.decPT
  pure ⟨cs.reverse, ts.reverse⟩

end EnvT

/-- **The table's invariant against the environment it denotes** (in M4a's conjunct of `Inv`): it decodes
to `env`, and the lookup by a name handle is `env.find?` of the decoded name. -/
structure EnvOK (st : Store) (E : EnvT) (env : Env) : Prop where
  decode : E.decode st = some env
  find : ∀ (n : Handle) (N : Name), st.decodeN n = some N →
    (E.findH st n).bind st.decCI = env.find? N
  word : ∀ (n : Handle), st.declOf n ≠ 0 →
    ∃ (N : Name) (c : CInfoH), st.decodeN n = some N ∧ E.findH st n = some c ∧ (st.decCI c).isSome
  /-- The literal resolution bits are con-leche's literal
  flags. -/
  natRes : st.natRes = true → natLitStored env = true
  strRes : (st.strRes.1 = true → strLitKept env = true) ∧ (st.strRes.2 = true → byteLitStored env = true)

/-! ## The environment view: the table and an overlay (the inductive block's temporary environments) -/

structure EnvV where
  base : EnvT := {}
  ovl : List CInfoH := []
  wk : Wk := default
  deriving Inhabited

namespace EnvV

/-- The view of a table, no overlay, with the well-known name handles. -/
def ofT (E : EnvT) (wk : Wk) : EnvV := ⟨E, [], wk⟩

/-- **Lookup by name handle**: the overlay first (by HANDLE compare of the name: names are hash-consed, so
this is exact under `Store.WF`), then the table. -/
def findV (st : Store) (V : EnvV) (n : Handle) : Option CInfoH :=
  match V.ovl.find? (fun c => c.cv.name == n) with
  | some c => some c
  | none => V.base.findH st n

/-- `findTable?` at the view: gated on `findV` (an overlay constant has no table). -/
def findTableV (st : Store) (V : EnvV) (T : Handle) : Option ProjTableH :=
  if (V.findV st T).isSome then V.base.tables.toList.reverse.find? (·.structName == T) else none

/-- `findProj?` at the view: the entry `i` of the structure's table, if `i < numFields`. -/
def findProjV (st : Store) (V : EnvV) (T : Handle) (i : Nat) : Option ProjEntryH :=
  match V.findTableV st T with
  | some t => if i < t.numFields then some (t.entryH i) else none
  | none => none

/-- A temporary constant consed onto the overlay. -/
def pushOvl (V : EnvV) (c : CInfoH) : EnvV := { V with ovl := c :: V.ovl }

/-- **What the view denotes**: the table's environment with the overlay's constants consed in front
(con-leche's `FEnv.overlay new fe` = `⟨new ++ fe.env.consts, fe.env.tables⟩`). -/
def decode (st : Store) (V : EnvV) : Option Env := do
  let env ← V.base.decode st
  let os ← V.ovl.mapM st.decCI
  pure ⟨os ++ env.consts, env.tables⟩

end EnvV

/-- **The view's invariant** (`EnvOK` with the overlay): it decodes to `env`, the lookup by a name
handle is `env.find?` of the decoded name, and the well-known handles decode to their names. -/
structure EnvOKV (st : Store) (V : EnvV) (env : Env) : Prop where
  decode : V.decode st = some env
  find : ∀ (n : Handle) (N : Name), st.decodeN n = some N →
    (V.findV st n).bind st.decCI = env.find? N
  wk : WkOK st V.wk

end ConLecheX86.Model
