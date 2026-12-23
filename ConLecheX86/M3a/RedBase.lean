-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M3k.Model
public import ConLecheX86.M3a.Inst1
public import ConLecheX86.M3a.InstRev
public import ConLecheX86.M4a.LitTable

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

namespace Red

/-! ## The store in the monad -/

/-- Run a store function that may give up on the state's store; `none` stops (NO_CLAIM). -/
@[inline] def runW {α : Type} (f : Store → Option (α × Store)) : RM α := do
  let s ← get
  match f s.store with
  | some (a, st') => do set { s with store := st' }; pure a
  | none => throw .exhausted

/-- Read the store; `none` stops (never under `WF` for a handle the caller holds). -/
@[inline] def readS {α : Type} (f : Store → Option α) : RM α := do
  match f (← get).store with
  | some a => pure a
  | none => throw .exhausted

/-- The expression node at a handle. -/
@[inline] def view (h : Handle) : RM NodeE := readS (·.viewE? h)

/-- Intern an expression node. -/
@[inline] def mkE (v : NodeE) : RM Handle := runW (·.internE v)

/-- `app f a`. -/
@[inline] def mkApp (f a : Handle) : RM Handle := mkE (.app f a)

/-- The length of a level-list node. -/
@[inline] def lsLen (h : Handle) : RM Nat := readS (·.lsLen? h)

/-- The level handles of a level-list node. -/
@[inline] def lsView (h : Handle) : RM (List Handle) := readS (·.viewLs? h)

/-- Intern a level-list node. -/
@[inline] def mkLs (us : List Handle) : RM Handle := runW (·.internLs us)

/-- Intern a con-leche name, part by part (L-HC: the existing node if there is one). -/
def internName (st : Store) : Name → Option (Handle × Store)
  | .anonymous => st.mkNAnon
  | .str p s => do
    let (hp, st) ← internName st p
    let (hs, st) ← st.internS s
    st.mkNStr hp hs
  | .num p k => do
    let (hp, st) ← internName st p
    st.mkNNum hp k

/-- The handle of a con-leche name. -/
@[inline] def nameH (n : Name) : RM Handle := runW (internName · n)

/-- con-leche `fe.find?` on a name handle (M4a's view: overlay first, then the table). -/
@[inline] def findC (fe : EnvV) (n : Handle) : RM (Option CInfoH) := do
  pure (fe.findV (← get).store n)

/-- con-leche `fe.find?` of a con-leche name (interned first). -/
@[inline] def findName (fe : EnvV) (n : Name) : RM (Option CInfoH) := do
  findC fe (← nameH n)

/-- con-leche `fe.findProj? sn i` on a name handle. -/
@[inline] def findProj (fe : EnvV) (sn : Handle) (i : Nat) : RM (Option ProjEntryH) := do
  pure (fe.findProjV (← get).store sn i)

/-- con-leche `fe.findTable? T` on a name handle. -/
@[inline] def findTable (fe : EnvV) (T : Handle) : RM (Option ProjTableH) := do
  pure (fe.findTableV (← get).store T)

/-! ## The literal flags (con-leche `FEnv.natLit`, `FEnv.strLit`, by their defining lookups) -/

/-- con-leche `natLitStoredBy fe.find?`. -/
def natLitH (fe : EnvV) : RM Bool := do
  let a ← findName fe natName
  let b ← findName fe natZeroName
  let c ← findName fe natSuccName
  pure (a.isSome && b.isSome && c.isSome)

/-- `strLitKept` at the view (M4a's `strLitH`): the constants of a string literal are stored, `Char.ofNat` among
them. -/
@[inline] def strLitH (fe : EnvV) : RM Bool := do
  pure (ConLecheX86.Model.strLitH (← get).store fe fe.wk)

/-- con-leche `byteLitStoredBy fe.find?` (M4a's `byteLitH`). -/
@[inline] def byteLitH (fe : EnvV) : RM Bool := do
  pure (ConLecheX86.Model.byteLitH (← get).store fe fe.wk)

/-! ## Spines -/

/-- con-leche `Expr.getAppFn` on handles (pure; children have smaller handles under `WF`). -/
def appFnS (st : Store) (h : Handle) : Option Handle :=
  match st.viewE? h with
  | some (.app f _) => if f < h then appFnS st f else none
  | some _ => some h
  | none => none
termination_by h

/-- The arguments of a spine, outermost last, pushed onto `acc` (con-leche `getAppArgsAccC`). -/
def appArgsAccS (st : Store) (h : Handle) (acc : List Handle) : Option (List Handle) :=
  match st.viewE? h with
  | some (.app f a) => if f < h then appArgsAccS st f (a :: acc) else none
  | some _ => some acc
  | none => none
termination_by h

/-- con-leche `iotaNumArgs e n` on handles. -/
def numArgsS (st : Store) (h : Handle) (n : Nat) : Option Nat :=
  match st.viewE? h with
  | some (.app f _) => if f < h then numArgsS st f (n + 1) else none
  | some _ => some n
  | none => none
termination_by h

/-- `Expr.getAppFn`. -/
@[inline] def appFn (h : Handle) : RM Handle := readS (appFnS · h)

/-- `Expr.getAppArgsC` (a list, outermost last). -/
@[inline] def appArgs (h : Handle) : RM (List Handle) := readS (appArgsAccS · h [])

/-- con-leche `getAppArgsArr` (an array, outermost last). -/
@[inline] def appArgsArr (h : Handle) : RM (Array Handle) := do pure (← appArgs h).toArray

/-- con-leche `iotaNumArgs e 0`. -/
@[inline] def numArgs (h : Handle) : RM Nat := readS (numArgsS · h 0)

/-- con-leche `mkAppRange f args i j`: `f` applied to `args[i:j]`, interned left to right. -/
def mkAppRange (f : Handle) (args : Array Handle) (i j : Nat) : RM Handle :=
  if h : i < j ∧ i < args.size then do
    let f' ← mkApp f args[i]
    mkAppRange f' args (i + 1) j
  else pure f
termination_by j - i

/-- con-leche `Expr.mkAppN f args`. -/
def mkAppN (f : Handle) : List Handle → RM Handle
  | [] => pure f
  | a :: as => do mkAppN (← mkApp f a) as

/-- con-leche `isStuckHeadC` on the node (the heads that are their own head normal form, but a
lambda). -/
@[inline] def isStuckHeadN : NodeE → Bool
  | .sort _ | .fvar .. | .forallE .. | .const .. | .natLit _ | .strLit _ => true
  | _ => false

/-- `isStuckHeadC` of a handle. -/
@[inline] def isStuckHead (h : Handle) : RM Bool := do pure (isStuckHeadN (← view h))

/-- con-leche `Expr.peelPis n e` on handles (the body under `n` ∀ binders, unsubstituted). -/
def peelPisS (st : Store) : Nat → Handle → Option Handle
  | 0, h => some h
  | n + 1, h =>
    match st.viewE? h with
    | some (.forallE _ b) => peelPisS st n b
    | _ => none

/-! ## The substitution walks in the monad (M3a's pure walks, `none` = NO_CLAIM) -/

/-- `inst1M e v d` = `Expr.instantiate1C e v d`. -/
@[inline] def inst1 (e v : Handle) (d : Nat := 0) : RM Handle := runW (inst1W · e v d)

@[inline] def instRevRange (e : Handle) (vs : Array Handle) (s n : Nat) (d : Nat := 0) : RM Handle :=
  runW (instRevRangeW memoNever · e vs s n d)

/-- `instListRevM e vs d` = `Expr.instantiateRev e vs d`. -/
@[inline] def instRev (e : Handle) (vs : Array Handle) (d : Nat := 0) : RM Handle :=
  runW (instRevW memoNever · e vs d)

/-! ## Literals to constructors -/

/-- The empty level list. -/
@[inline] def lsNil : RM Handle := mkLs []

/-- `Expr.const n []`. -/
@[inline] def const0 (n : Name) : RM Handle := do mkE (.const (← nameH n) (← lsNil))

/-- `Expr.const n [zero]`. -/
@[inline] def constZ (n : Name) : RM Handle := do
  let z ← runW (·.mkLZero)
  mkE (.const (← nameH n) (← mkLs [z]))

/-- con-leche `natLitToConstructor n`. -/
def natLitToCtor (n : Nat) : RM Handle :=
  match n with
  | 0 => const0 natZeroName
  | k + 1 => do
    let s ← const0 natSuccName
    let l ← mkE (.natLit k)
    mkApp s l

/-- con-leche `strLitOfList s`: `String.ofList` applied to the list of the characters, each
`Char.ofNat (lit c.toNat)`, built from the back. -/
def strLitToCtor (s : String) : RM Handle := do
  let cons ← constZ listConsName
  let ch ← const0 charName
  let ofNat ← const0 charOfNatName
  let nil0 ← constZ listNilName
  let nilE ← mkApp nil0 ch
  let consCh ← mkApp cons ch
  let tail ← s.toList.foldrM (init := nilE) fun c e => do
    let l ← mkE (.natLit c.toNat)
    let x ← mkApp ofNat l
    let a ← mkApp consCh x
    mkApp a e
  let ofList ← const0 stringOfListName
  mkApp ofList tail

/-- The string of a string-literal node. -/
@[inline] def strOf (sh : Handle) : RM String := readS (·.viewS? sh)

/-- The bytes of a STRING node. -/
@[inline] def bytesOf (sh : Handle) : RM ByteArray := readS (·.viewB? sh)

/-- con-leche `byteLitData b`: `Array.mk.{0} UInt8` applied to the list of the bytes, each
`UInt8.ofNat (lit x.toNat)`, built from the back. -/
def byteLitDataH (b : ByteArray) : RM Handle := do
  let mk0 ← constZ arrayMkName
  let u8 ← const0 uint8Name
  let cons ← constZ listConsName
  let ofNat ← const0 uint8OfNatName
  let nil0 ← constZ listNilName
  let mkU ← mkApp mk0 u8
  let consU ← mkApp cons u8
  let nilU ← mkApp nil0 u8
  let tail ← b.data.toList.foldrM (init := nilU) fun x e => do
    let l ← mkE (.natLit x.toNat)
    let y ← mkApp ofNat l
    let a ← mkApp consU y
    mkApp a e
  mkApp mkU tail

/-- con-leche `litProj? env sn i` at the literal node of word 1 `w`: field 0 of `String` at a string literal is
the byte array literal over the same bytes; field 0 of `ByteArray` at a byte array literal is `byteLitData`. Where
the constants of a string literal are not stored, `Char.ofNat` among them, it gives up: con-leche may answer there. -/
def litProjH (fe : EnvV) (sn : Handle) (i : Nat) (w : Nat) : RM (Option Handle) := do
  if i = 0 then
    if w < byteMark then
      if sn == fe.wk.get .stringName then
        if ← strLitH fe then
          if strTableOkH (← get).store fe then do
            let h ← mkE (.strLit (w + byteMark))
            pure (some h)
          else pure none
        else throw .decline
      else pure none
    else
      if sn == fe.wk.get .byteArrayName then
        if ← byteLitH fe then
          if byteTableOkH (← get).store fe then do
            let h ← byteLitDataH (← bytesOf (w - byteMark))
            pure (some h)
          else pure none
        else pure none
      else pure none
  else pure none

/-! ## The old string-literal rule -/

/-- The type `List.{0} Char → String`. -/
def ofListTyH : RM Handle := do
  let l ← constZ listName
  let ch ← const0 charName
  let lc ← mkApp l ch
  let s ← const0 stringName
  mkE (.forallE lc s)

/-- The type `Nat → Char`. -/
def charOfNatTyH : RM Handle := do
  let n ← const0 natName
  let ch ← const0 charName
  mkE (.forallE n ch)

/-- The type `Sort 1`. -/
def sortOneH : RM Handle := do
  let z ← runW (·.mkLZero)
  let o ← runW (·.mkLSucc z)
  mkE (.sort o)

/-- con-leche `ofListOn`: `String` is the literal's structure, `String.ofList : List Char → String` and
`Char.ofNat : Nat → Char` are definitions, `Char : Type`. -/
def ofListOnH (fe : EnvV) : RM Bool := do
  if strTableOkH (← get).store fe then do
    let tl ← ofListTyH
    if storedShapeH (← get).store fe true (fe.wk.get .stringOfListName) tl then do
      let tc ← charOfNatTyH
      if storedShapeH (← get).store fe true (fe.wk.get .charOfNatName) tc then do
        let s1 ← sortOneH
        pure (storedShapeH (← get).store fe false (fe.wk.get .charName) s1)
      else pure false
    else pure false
  else pure false

/-- con-leche `strOfListExpand`: the string literal `a` against an application `b` of `String.ofList` at no levels
expands to `strLitOfList`, where `ofListOn` holds. -/
def strOfListExpandH (fe : EnvV) (a b : Handle) : RM (Option Handle) := do
  match ← view a, ← view b with
  | .strLit w, .app f _ =>
    if w < byteMark then
      match ← view f with
      | .const c us =>
        if c == fe.wk.get .stringOfListName then do
          if (← lsLen us) = 0 then do
            if ← ofListOnH fe then do
              let x ← strLitToCtor (← strOf w)
              pure (some x)
            else pure none
          else pure none
        else pure none
      | _ => pure none
    else pure none
  | _, _ => pure none

end Red

end ConLecheX86.Model
