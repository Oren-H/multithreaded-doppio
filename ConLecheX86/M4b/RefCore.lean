-- Follows con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE) in part.
module

public import ConLecheX86.M4b.Route
public import ConLecheX86.M1.Encode
public import ConLecheX86.M4a.Env
public import ConLecheX86.M4a.Names
public import ConLeche.Kernel.CheckDecl

@[expose] public section

namespace ConLecheX86.Model.Ind.Ref

open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind

/-! ## Errors -/

/-- con-leche's error as con-ron's, constructor for constructor. -/
def toIndError : ConLeche.CheckError → Ind.CheckError
  | .invalid m => .invalid m
  | .notImplemented m => .notImplemented m
  | .internal m => .internal m

/-- The exit of a con-leche error: through M4b's `CheckError.exit` (`invalid` = reject,
`notImplemented` = decline, `internal` = exhausted). -/
def exitOfPure (e : ConLeche.CheckError) : Exit := (toIndError e).exit

/-! ## The reference core's entry points (state = M1's store) -/

/-- A decode that may fail, as a give-up. -/
@[inline] def need {α : Type} : Option α → Except Exit α
  | some a => .ok a
  | none => .error .exhausted

/-- A pure con-leche result, as the model's exit. -/
@[inline] def ofPure {α : Type} : CheckM α → Except Exit α
  | .ok a => .ok a
  | .error e => .error (exitOfPure e)

/-- `inferType` (con-leche `(pureOps .verified).inferType`). -/
def refInfer (V : EnvV) (d : Nat) (h : Handle) : StateT Store (Except Exit) Handle := fun st => do
  let e ← need (st.decodeE h)
  let env ← need (V.decode st)
  let r ← ofPure ((pureOps .verified).inferType env d e)
  need (st.encodeE r)

/-- `whnf` (con-leche `(pureOps .verified).whnf`). -/
def refWhnf (V : EnvV) (d : Nat) (h : Handle) : StateT Store (Except Exit) Handle := fun st => do
  let e ← need (st.decodeE h)
  let env ← need (V.decode st)
  let r ← ofPure ((pureOps .verified).whnf env d e)
  need (st.encodeE r)

/-- `isDefEq` (con-leche `(pureOps .verified).isDefEq`). -/
def refDefeq (V : EnvV) (d : Nat) (a b : Handle) : StateT Store (Except Exit) Bool := fun st => do
  let ea ← need (st.decodeE a)
  let eb ← need (st.decodeE b)
  let env ← need (V.decode st)
  let r ← ofPure ((pureOps .verified).isDefEq env d ea eb)
  pure (r, st)

/-- `ensureSort` (con-leche `(pureOps .verified).ensureSort`); the answer is a LEVEL handle. -/
def refEnsureSort (V : EnvV) (d : Nat) (h : Handle) : StateT Store (Except Exit) Handle := fun st => do
  let e ← need (st.decodeE h)
  let env ← need (V.decode st)
  let u ← ofPure ((pureOps .verified).ensureSort env d e)
  need (st.encodeL u)

/-- `Level.isEquiv` on the decoded levels. -/
def refIsEquivL (u v : Handle) : StateT Store (Except Exit) (Option Bool) := fun st => do
  let lu ← need (st.decodeL u)
  let lv ← need (st.decodeL v)
  pure (some (Level.isEquiv lu lv), st)

/-- `Level.leq` on the decoded levels. -/
def refLeqL (u v : Handle) : StateT Store (Except Exit) (Option Bool) := fun st => do
  let lu ← need (st.decodeL u)
  let lv ← need (st.decodeL v)
  pure (some (Level.leq lu lv), st)

/-- con-leche's `checkConstantVal (pureOps .verified)` on the decoded view and record. -/
def refCheckConstantVal (V : EnvV) (cv : CValH) (allowOp allowReduce allowSorry : Bool) :
    StateT Store (Except Exit) Unit := fun st => do
  let env ← need (V.decode st)
  let c ← need (st.decCV cv)
  ofPure (ConLeche.checkConstantVal (m := CheckM) (pureOps .verified) env c allowOp allowReduce allowSorry)
  pure ((), st)

/-- **The reference context**: the state is M1's store; the core's entry points are con-leche's pure
operations on the decodes (TEST ONLY). -/
@[reducible] def refCtx : IndCtx Store where
  store := id
  setStore _ st := st
  infer := refInfer
  whnf := refWhnf
  defeq := refDefeq
  ensureSort := refEnsureSort
  isEquivL := refIsEquivL
  leqL := refLeqL
  checkConstantVal := refCheckConstantVal
  bumpGen := id

/-! ## Encoding con-leche's records into the store (test-only helpers; M1's encodes underneath) -/

namespace Enc

/-- A list of names, left to right. -/
def ns (st : Store) : List Name → Option (List Handle × Store)
  | [] => some ([], st)
  | n :: rest => do
    let (h, st) ← st.encodeN n
    let (hs, st) ← ns st rest
    some (h :: hs, st)

/-- A list of terms, left to right. -/
def es (st : Store) : List Expr → Option (List Handle × Store)
  | [] => some ([], st)
  | e :: rest => do
    let (h, st) ← st.encodeE e
    let (hs, st) ← es st rest
    some (h :: hs, st)

/-- `ConstantVal`. -/
def cv (st : Store) (c : ConstantVal) : Option (CValH × Store) := do
  let (n, st) ← st.encodeN c.name
  let (lps, st) ← ns st c.levelParams
  let (ty, st) ← st.encodeE c.type
  some (⟨n, lps, ty⟩, st)

/-- `RecRuleFire`. -/
def fire (st : Store) : RecRuleFire → Option (RecRuleFireH × Store)
  | .plain => some (.plain, st)
  | .nested lv ps => do
    let (hl, st) ← st.encodeLList lv
    let (hp, st) ← es st ps
    some (.nested hl hp, st)
  | .levels lv => do
    let (hl, st) ← st.encodeLList lv
    some (.levels hl, st)

/-- `RecRule`. -/
def rule (st : Store) (r : RecRule) : Option (RecRuleH × Store) := do
  let (c, st) ← st.encodeN r.ctor
  let (f, st) ← fire st r.fire
  let (rhs, st) ← st.encodeE r.rhs
  some (⟨c, r.nfields, f, rhs⟩, st)

/-- A list of rules, left to right. -/
def rules (st : Store) : List RecRule → Option (List RecRuleH × Store)
  | [] => some ([], st)
  | r :: rest => do
    let (h, st) ← rule st r
    let (hs, st) ← rules st rest
    some (h :: hs, st)

/-- `IndCaps`. -/
def caps (st : Store) (c : IndCaps) : Option (IndCapsH × Store) := do
  let (all, st) ← ns st c.all
  let (ctors, st) ← ns st c.ctors
  some ({ eta := c.eta, all := all, nparams := c.nparams, nIdx := c.nIdx, ctors := ctors,
          neverZero := c.neverZero, flags := c.flags }, st)

/-- `ConstantInfo`. -/
def ci (st : Store) : ConstantInfo → Option (CInfoH × Store)
  | .axiomInfo v => do
    let (v, st) ← cv st v
    some (.axiomInfo v, st)
  | .defnInfo v x h => do
    let (v, st) ← cv st v
    let (x, st) ← st.encodeE x
    some (.defnInfo v x h, st)
  | .thmInfo v => do
    let (v, st) ← cv st v
    some (.thmInfo v, st)
  | .indInfo v c => do
    let (v, st) ← cv st v
    let (c, st) ← caps st c
    some (.indInfo v c, st)
  | .ctorInfo v nP nF T => do
    let (v, st) ← cv st v
    let (T, st) ← st.encodeN T
    some (.ctorInfo v nP nF T, st)
  | .recInfo v mI rP isK rs => do
    let (v, st) ← cv st v
    let (rs, st) ← rules st rs
    some (.recInfo v mI rP isK rs, st)

/-- A list of constants, left to right. -/
def cis (st : Store) : List ConstantInfo → Option (List CInfoH × Store)
  | [] => some ([], st)
  | c :: rest => do
    let (h, st) ← ci st c
    let (hs, st) ← cis st rest
    some (h :: hs, st)

/-- `ProjTable`. -/
def pt (st : Store) (t : ProjTable) : Option (ProjTableH × Store) := do
  let (sn, st) ← st.encodeN t.structName
  let (lps, st) ← ns st t.levelParams
  let (c, st) ← st.encodeN t.ctor
  let (bs, st) ← es st t.bodies.toList
  some (⟨sn, lps, t.numParams, c, t.numFields, bs.toArray⟩, st)

end Enc

/-! ## The environment into a fresh store and table -/

/-- The store's capacity for the tests and the oracle (M1's `WF` bound). -/
def refCap : Nat := 2 ^ 32

/-- One constant installed as M4a's `installH` installs it: `EnvT.pushConst` (the name word), then the two
literal bits recomputed when the name is a literal name. -/
def installRef (wk : Wk) (st : Store) (E : EnvT) (c : CInfoH) : Store × EnvT :=
  let r := E.pushConst st c
  let st1 := r.1
  let E1 := r.2
  let st2 :=
    if litNameH wk c.cv.name then
      st1.setLitRes (natLitH st1 (EnvV.ofT E1 wk) wk) (litFlagsH st1 (EnvV.ofT E1 wk) wk)
    else st1
  (st2, E1)

/-- The constants of an environment, OLDEST FIRST (`env.consts` is newest first), encoded and
installed. -/
def encConsts (wk : Wk) : Store → EnvT → List ConstantInfo → Option (Store × EnvT)
  | st, E, [] => some (st, E)
  | st, E, c :: cs => do
    let (ch, st) ← Enc.ci st c
    let (st, E) := installRef wk st E ch
    encConsts wk st E cs

/-- The tables of an environment, OLDEST FIRST, encoded and appended. -/
def encTables : Store → EnvT → List ProjTable → Option (Store × EnvT)
  | st, E, [] => some (st, E)
  | st, E, t :: ts => do
    let (th, st) ← Enc.pt st t
    encTables st { E with tables := E.tables.push th } ts

def encEnv (env : Env) : Option (Store × EnvT × Wk) := do
  let (wk, st) ← internWk (Store.empty refCap)
  let (st, E) ← encConsts wk st {} env.consts.reverse
  let (st, E) ← encTables st E env.tables.reverse
  some (st, E, wk)

/-! ## The entries -/

/-- **The entry for the oracle**: the inductive tier's `checkIndDelta` with the reference core, on
`env` encoded into a fresh store and the block's records encoded after it; the delta decoded back
(constants in INSTALL order, oldest first; the tables appended). A failed encode or decode is
`Exit.exhausted`. -/
def indCheckRef (env : Env) (block : List ConstantInfo) (nP : Nat) :
    Except Exit (List ConstantInfo × List ProjTable) := do
  let (st, E, wk) ← need (encEnv env)
  let (bh, st) ← need (Enc.cis st block)
  let ((L, Q), st') ← @checkIndDelta Store refCtx (EnvV.ofT E wk) bh nP st
  let cs ← need (L.mapM st'.decCI)
  let ts ← need (Q.mapM st'.decPT)
  pure (cs, ts)

/-- **con-leche's pure check of the same block**: `checkDeclKind (pureOps .verified) [] env
(.indDecl block nP)` (no pins). -/
def indCheckPure (env : Env) (block : List ConstantInfo) (nP : Nat) : CheckM Env :=
  ConLeche.checkDeclKind (m := CheckM) (pureOps .verified) [] env (.indDecl block nP)

/-- What an accepted pure check added to `env`, in the delta's form: the new constants and tables in
INSTALL order (`Env.pushDelta env L Q = ⟨L.reverse ++ env.consts, Q.reverse ++ env.tables⟩`). -/
def pureDelta (env env' : Env) : List ConstantInfo × List ProjTable :=
  ((env'.consts.take (env'.consts.length - env.consts.length)).reverse,
   (env'.tables.take (env'.tables.length - env.tables.length)).reverse)

/-- Whether `env'` is `env` with something consed in front (the shape `pureDelta` assumes). -/
def pureExtends (env env' : Env) : Bool :=
  env'.consts.drop (env'.consts.length - env.consts.length) == env.consts &&
    env'.tables.drop (env'.tables.length - env.tables.length) == env.tables

/-! ## Verdict classes (for the tests) -/

/-- The four verdict classes. -/
inductive Verdict where
  | accept
  | reject
  | decline
  | exhausted
  deriving DecidableEq, Repr, Inhabited

/-- The class as a word. -/
def Verdict.str : Verdict → String
  | .accept => "accept"
  | .reject => "reject"
  | .decline => "decline"
  | .exhausted => "exhausted"

def Verdict.ofExit : Exit → Verdict
  | .reject => .reject
  | .decline => .decline
  | .exhausted => .exhausted

/-- The model's verdict (and the message-free class of a failure). -/
def refVerdict (env : Env) (block : List ConstantInfo) (nP : Nat) : Verdict :=
  match indCheckRef env block nP with
  | .ok _ => .accept
  | .error e => .ofExit e

/-- con-leche's verdict (`internal` is the class `exhausted`). -/
def pureVerdict (env : Env) (block : List ConstantInfo) (nP : Nat) : Verdict :=
  match indCheckPure env block nP with
  | .ok _ => .accept
  | .error e => .ofExit (exitOfPure e)

/-- con-leche's error message, or `"accept"`. -/
def pureMsg (env : Env) (block : List ConstantInfo) (nP : Nat) : String :=
  match indCheckPure env block nP with
  | .ok _ => "accept"
  | .error e => toString e

/-- **Both sides accept and the deltas are equal**: the model's decoded constants and tables are the
pure side's added ones (and the pure side only consed onto `env`). -/
def deltasAgree (env : Env) (block : List ConstantInfo) (nP : Nat) : Bool :=
  match indCheckRef env block nP, indCheckPure env block nP with
  | .ok (cs, ts), .ok env' => pureExtends env env' && (cs, ts) == pureDelta env env'
  | _, _ => false

/-- **A DIFFERS**: the model accepts where the pure checker does not. -/
def differs (env : Env) (block : List ConstantInfo) (nP : Nat) : Bool :=
  refVerdict env block nP == .accept && pureVerdict env block nP != .accept

/-- The environment after an accepted pure check (for building a test's prelude); `env` if rejected. -/
def pureAfter (env : Env) (block : List ConstantInfo) (nP : Nat) : Env :=
  match indCheckPure env block nP with
  | .ok env' => env'
  | .error _ => env

end ConLecheX86.Model.Ind.Ref
