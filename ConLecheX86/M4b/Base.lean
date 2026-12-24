-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module
public import ConLecheX86.M1.Store
public import ConLecheX86.M4a.Env
public import ConLecheX86.M4a.Top
public import ConLecheX86.M4a.Core
public import ConLeche.Kernel.Level

@[expose] public section

namespace ConLecheX86.Model.Ind

open ConLeche ConLecheX86.Model

/-- con-ron's `CheckError`. -/
inductive CheckError where
  | notImplemented (what : String)
  | invalid (what : String)
  | internal (msg : String)
  | native (what : String)
  deriving Repr, DecidableEq, Inhabited

/-- The design's exit of a con-ron error. -/
def CheckError.exit : CheckError → Exit
  | .invalid _ => .reject
  | .notImplemented _ => .decline
  | .internal _ => .exhausted
  | .native _ => .exhausted

/-- **What the inductive tier needs of the working model's state**: M4a's `CoreI` (the store and the core's
four entry points at an environment view) and M4a's constant check. -/
class IndCtx (σ : Type) where
  /-- The store. -/
  store : σ → Store
  /-- Replace the store (everything else of the state kept). -/
  setStore : σ → Store → σ
  /-- The core's full inference at an environment view (con-leche `opI`). -/
  infer : EnvV → Nat → Handle → StateT σ (Except Exit) Handle
  /-- The core's `whnf` (`opW`). -/
  whnf : EnvV → Nat → Handle → StateT σ (Except Exit) Handle
  /-- The core's definitional equality (`opB`). -/
  defeq : EnvV → Nat → Handle → Handle → StateT σ (Except Exit) Bool
  /-- The core's sort check (`opS`); the answer is a level handle. -/
  ensureSort : EnvV → Nat → Handle → StateT σ (Except Exit) Handle
  isEquivL : Handle → Handle → StateT σ (Except Exit) (Option Bool)
  leqL : Handle → Handle → StateT σ (Except Exit) (Option Bool)
  /-- M4a's constant check (con-leche `checkConstantValC .verified fe cv allowOp allowReduce allowSorry`). -/
  checkConstantVal : EnvV → CValH → Bool → Bool → Bool → StateT σ (Except Exit) Unit
  /-- The state after an overlay change: the T15 generation's bump, the machine's
  `S_OVL_GEN + 1` in `ovl_push` and in `ovl_pop_to` when it pops (M4a's `CoreI.bumpGen`). -/
  bumpGen : σ → σ

/-- The tier's context from M4a's core view and M4a's constant check. -/
@[reducible] def IndCtx.ofCore (C : CoreI)
    (ccv : EnvV → CValH → Bool → Bool → Bool → WM C.CS Unit) : IndCtx C.CS where
  store := C.store
  setStore := C.withStore
  infer := C.infer
  whnf := C.whnf
  defeq := C.defeq
  ensureSort := C.ensureSort
  isEquivL := C.isEquivL
  leqL := C.leqL
  checkConstantVal := ccv
  bumpGen := C.bumpGen

/-- The tier's monad: con-ron's `AM` over the working model's state. -/
abbrev AM (σ : Type) := StateT σ (Except Exit)

variable {σ : Type} [IndCtx σ]

/-- con-ron's `fail`. -/
@[inline] def fail {α : Type} (e : CheckError) : AM σ α := throw e.exit

/-- con-leche `unwrapOr` in the tier's monad. -/
@[inline] def unwrapOr {α : Type} (o : Option α) (e : CheckError) : AM σ α :=
  match o with
  | some a => pure a
  | none => fail e

/-- A level comparison without a verdict DECLINES (`.notImplemented`). con-leche's comparison always has one. -/
@[inline] def liftFueled {α : Type} (what : String) : Option α → AM σ α
  | some a => pure a
  | none => fail (.notImplemented s!"resource limit: fuel exhausted: {what}")

/-- The store, read. -/
@[inline] def getStore : AM σ Store := do return IndCtx.store (← get)

/-- The store, replaced. -/
@[inline] def setStore (st : Store) : AM σ Unit := modify (IndCtx.setStore · st)

/-- The T15 generation, bumped once: one per overlay push, and one per pop fold that pops, as
the machine's `ovl_push` and `ovl_pop_to` (when k < N) add one to `S_OVL_GEN`. -/
@[inline] def bumpLGen : AM σ Unit := modify IndCtx.bumpGen

/-- `n` bumps at once: the machine's `n` calls of `ovl_push` in a row with no T15 operation between them
(`ib_class_fe_r`'s loop pushes one recursor per round). -/
@[inline] def bumpLGenN (n : Nat) : AM σ Unit := modify (Nat.repeat IndCtx.bumpGen n)

/-! ## The views -/

/-- An expression node; a dangling handle (or one of another kind) is an internal error. -/
@[inline] def view (h : Handle) : AM σ NodeE := do
  match (← getStore).viewE? h with
  | some v => pure v
  | none => fail (.internal "arena: dangling expression handle")

/-- con-ron `failDanglingE`. -/
def failDanglingE {α : Type} : AM σ α := fail (.internal "arena: dangling expression handle")

/-- con-ron `failDanglingLs`. -/
def failDanglingLs {α : Type} : AM σ α := fail (.internal "arena: dangling level-list handle")

@[inline] def viewApp (h : Handle) : AM σ (Option (Handle × Handle)) := do
  match (← getStore).viewE? h with | some (.app f a) => pure (some (f, a)) | _ => pure none
@[inline] def viewBVar (h : Handle) : AM σ (Option Nat) := do
  match (← getStore).viewE? h with | some (.bvar i) => pure (some i) | _ => pure none
@[inline] def viewSort (h : Handle) : AM σ (Option Handle) := do
  match (← getStore).viewE? h with | some (.sort u) => pure (some u) | _ => pure none
@[inline] def viewConst (h : Handle) : AM σ (Option (Handle × Handle)) := do
  match (← getStore).viewE? h with | some (.const n us) => pure (some (n, us)) | _ => pure none
@[inline] def viewFVarIdx (h : Handle) : AM σ (Option Nat) := do
  match (← getStore).viewE? h with | some (.fvar i _) => pure (some i) | _ => pure none
@[inline] def viewFVarTy (h : Handle) : AM σ (Option Handle) := do
  match (← getStore).viewE? h with | some (.fvar _ t) => pure (some t) | _ => pure none
/-- The binder projection: `lam` or `forallE`. -/
@[inline] def viewBind (h : Handle) : AM σ (Option (Handle × Handle)) := do
  match (← getStore).viewE? h with
  | some (.lam t b) | some (.forallE t b) => pure (some (t, b))
  | _ => pure none
@[inline] def viewPi (h : Handle) : AM σ (Option (Handle × Handle)) := do
  match (← getStore).viewE? h with | some (.forallE t b) => pure (some (t, b)) | _ => pure none
@[inline] def viewLam (h : Handle) : AM σ (Option (Handle × Handle)) := do
  match (← getStore).viewE? h with | some (.lam t b) => pure (some (t, b)) | _ => pure none
@[inline] def viewLet (h : Handle) : AM σ (Option (Handle × Handle × Handle)) := do
  match (← getStore).viewE? h with | some (.letE t v b) => pure (some (t, v, b)) | _ => pure none
@[inline] def viewProj (h : Handle) : AM σ (Option (Handle × Nat × Handle)) := do
  match (← getStore).viewE? h with | some (.proj n i e) => pure (some (n, i, e)) | _ => pure none

/-- A level node. -/
@[inline] def viewL (h : Handle) : AM σ NodeL := do
  match (← getStore).viewL? h with
  | some v => pure v
  | none => fail (.internal "arena: dangling level handle")

/-- A level-list node. -/
@[inline] def viewLs (h : Handle) : AM σ (List Handle) := do
  match (← getStore).viewLs? h with
  | some v => pure v
  | none => failDanglingLs

/-- The length of a level-list node. -/
@[inline] def viewLsLen (h : Handle) : AM σ (Option Nat) := do return (← getStore).lsLen? h

/-- A name node. -/
@[inline] def viewN (h : Handle) : AM σ NodeN := do
  match (← getStore).viewN? h with
  | some v => pure v
  | none => fail (.internal "arena: dangling name handle")

/-! ## Interning (M1's `Store.intern`; a full store is a give-up) -/

/-- Intern a node; a full store (or a node that does not fit) is con-ron's `native` give-up. -/
def intern (v : Node) : AM σ Handle := do
  match (← getStore).intern v with
  | some (h, st') => setStore st'; pure h
  | none => fail (.native "arena: store full")

@[inline] def internE (v : NodeE) : AM σ Handle := intern (.e v)
@[inline] def internBVarE (i : Nat) : AM σ Handle := internE (.bvar i)
/-- A variable of the block: its number is its own, below `2 ^ 29` (`Store.mkFVar`). -/
def internFVarE (idx : Nat) (ty : Handle) : AM σ Handle := do
  match (← getStore).mkFVar idx ty with
  | some (h, st') => setStore st'; pure h
  | none => fail (.native "arena: store full")
@[inline] def internSortE (u : Handle) : AM σ Handle := internE (.sort u)
@[inline] def internConstE (n us : Handle) : AM σ Handle := internE (.const n us)
@[inline] def internAppE (f a : Handle) : AM σ Handle := internE (.app f a)
@[inline] def internLamE (ty b : Handle) : AM σ Handle := internE (.lam ty b)
@[inline] def internForallEE (ty b : Handle) : AM σ Handle := internE (.forallE ty b)
@[inline] def internLetEE (ty v b : Handle) : AM σ Handle := internE (.letE ty v b)
@[inline] def internProjE (n : Handle) (i : Nat) (e : Handle) : AM σ Handle := internE (.proj n i e)
@[inline] def internLNode (v : NodeL) : AM σ Handle := intern (.l v)
@[inline] def internLsNode (us : List Handle) : AM σ Handle := intern (.ls us)
@[inline] def internNNode (v : NodeN) : AM σ Handle := intern (.n v)
@[inline] def internS (x : String) : AM σ Handle := intern (.s x)

/-- A level handle read back as con-leche's `Level` (a dangling handle is an internal error). -/
def readLevelM (h : Handle) : AM σ Level := do
  match (← getStore).decodeL h with
  | some u => pure u
  | none => fail (.internal "arena: dangling level handle")

/-- A level-list handle read back. -/
def readLevelsM (h : Handle) : AM σ (List Level) := do
  match (← getStore).decodeLs h with
  | some us => pure us
  | none => failDanglingLs

/-- A name handle read back. -/
def readNameM (h : Handle) : AM σ Name := do
  match (← getStore).decodeN h with
  | some n => pure n
  | none => fail (.internal "arena: dangling name handle")

/-- An expression handle read back. -/
def readExprM (h : Handle) : AM σ Expr := do
  match (← getStore).decodeE h with
  | some e => pure e
  | none => failDanglingE

/-! ## Words (con-ron `addWord`: the Rust's `u64` sums; kept, the machine's sums are 64-bit too) -/

def addWord (a b : Nat) : AM σ Nat :=
  if 2 ^ 64 ≤ a + b then fail (.native "a count or bound variable index does not fit a 64-bit word")
  else pure (a + b)

/-- con-ron `checkFuel` (2^62): only passed along. -/
def checkFuel : Nat := 4611686018427387904

def coreWalkFuel : Nat := 4000000000

def inferTypeCore (_mode : CheckMode) (fe : EnvV) (_fuel d : Nat) (e : Handle) : AM σ Handle :=
  IndCtx.infer fe d e
def whnf (_mode : CheckMode) (fe : EnvV) (_fuel d : Nat) (e : Handle) : AM σ Handle :=
  IndCtx.whnf fe d e
def isDefEqCore (_mode : CheckMode) (fe : EnvV) (_fuel d : Nat) (a b : Handle) : AM σ Bool :=
  IndCtx.defeq fe d a b
def ensureSortCore (_mode : CheckMode) (fe : EnvV) (_fuel d : Nat) (e : Handle) : AM σ Handle :=
  IndCtx.ensureSort fe d e
def flushCaches : AM σ Unit := pure ()

/-- con-ron `lvlEq?`: `Level.isEquiv` on two level handles, through the core's
level comparison (M4a's `CoreI.isEquivL`: handle compare, memo, decode; its clause in `CoreSpec` is
`r = some (Level.isEquiv lu lv)`). -/
def lvlEq? (u v : Handle) : AM σ (Option Bool) := IndCtx.isEquivL u v

def lvlLeq? (u v : Handle) : AM σ (Option Bool) := IndCtx.leqL u v

def lvlsEqH? : List Handle → List Handle → AM σ (Option Bool)
  | [], [] => pure (some true)
  | u :: us, v :: vs => do
    match ← lvlEq? u v with
    | none => pure none
    | some false => pure (some false)
    | some true => lvlsEqH? us vs
  | _, _ => pure (some false)

def lvlsEq? (us vs : Handle) : AM σ (Option Bool) := do
  lvlsEqH? (← viewLs us) (← viewLs vs)

/-- Run a store function that may give up (M1's interns, M3a's walks) on the state's store. -/
@[inline] def runStoreW {α : Type} (f : Store → Option (α × Store)) : AM σ α := do
  match f (← getStore) with
  | some (a, st') => setStore st'; pure a
  | none => fail (.native "arena: store full")

end ConLecheX86.Model.Ind
