module

public import ConLeche.Cached.CoreC
public import ConLecheX86.M3k.Model

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

/-- A handle (M1's `Handle`, the word offset). -/
abbrev H := Handle

/-- con-leche's error classes onto the exits (`invalid` → REJECT, `notImplemented` → DECLINE, `internal` →
NO_CLAIM), as con-leche's program maps them. -/
def Stop.ofError : CheckError → Stop
  | .invalid _ => .reject
  | .notImplemented _ => .decline
  | .internal _ => .exhausted

instance instInhabitedRM_M3b {α : Type} : Inhabited (RM α) := ⟨fun _ => .error default⟩

/-- Throw con-leche's error as the model's exit. -/
@[inline] def failE {α : Type} (e : CheckError) : RM α := throw (Stop.ofError e)

/-! ## The store in the monad (M1's functions in `RM`) -/

/-- Run a store function that may give up (M1's interns, M3a's walks) on the state's store; `none`
(full, or not well formed) stops with NO_CLAIM. -/
@[inline] def liftW {α : Type} (f : Store → Option (α × Store)) : RM α := do
  let s ← get
  match f s.store with
  | some (a, st') => do set { s with store := st' }; pure a
  | none => throw .exhausted

/-- The expression node at a handle; a dangling handle or a wrong kind stops (never under `WF`). -/
@[inline] def viewE (h : H) : RM NodeE := do
  match (← get).store.viewE? h with
  | some v => pure v
  | none => throw .exhausted

/-- Intern an expression node (find or add); a full store stops (NO_CLAIM). -/
@[inline] def mkE (v : NodeE) : RM H := liftW (·.internE v)

/-- Intern a level node. -/
@[inline] def mkL (v : NodeL) : RM H := liftW (·.internL v)

/-- The empty level list. -/
@[inline] def lsNil : RM H := liftW (·.internLs [])

/-- The length of a level-list handle. -/
@[inline] def lsLen (h : H) : RM Nat := do
  match (← get).store.lsLen? h with
  | some n => pure n
  | none => throw .exhausted

/-- The level a level handle decodes to (for the level predicates the projection guard reads). -/
@[inline] def levelOf (h : H) : RM Level := do
  match (← get).store.decodeL h with
  | some u => pure u
  | none => throw .exhausted

/-! ## The environment view (M4a's `EnvV`: the table and the block overlay) -/

/-- `fe.find? n` by name handle. -/
@[inline] def findC (fe : EnvV) (n : H) : RM (Option CInfoH) := do
  pure (fe.findV (← get).store n)

/-- con-leche `Env.findTable?` at the view (M4a `EnvV.findTableV`). -/
@[inline] def findTableC (fe : EnvV) (T : H) : RM (Option ProjTableH) := do
  pure (fe.findTableV (← get).store T)

/-- con-leche `Env.findProj?` at the view (M4a `EnvV.findProjV`). -/
@[inline] def findProjC (fe : EnvV) (T : H) (i : Nat) : RM (Option ProjEntryH) := do
  pure (fe.findProjV (← get).store T i)

end ConLecheX86.Model
