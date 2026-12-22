module

public import ConLecheX86.M1.Encode
public import ConLecheX86.M3k.Stop
public import ConLecheX86.M6.PinsScan

@[expose] public section

namespace ConLecheX86.Model.Pins

open ConLeche ConLecheX86.Model

/-! ### The model side: handles -/

/-- A handle of a share-table entry, with its sort. -/
inductive HVal where
  | n (h : Handle)
  | l (h : Handle)
  | e (h : Handle)
  deriving DecidableEq, Repr, Inhabited

/-- The build monad: the store, and a give-up (`none`: arena full, or a reference that is not earlier or
of the wrong sort). -/
abbrev SB := StateT Store Option

/-- Lift one of M1's store functions. -/
@[inline] def lift {α : Type} (f : Store → Option (α × Store)) : SB α := fun st => f st

/-- A name reference: the anonymous name's handle `anonH`, or an earlier name entry. -/
def getNH (anonH : Handle) (tab : Array HVal) : PRef → Option Handle
  | .anon => some anonH
  | .idx i => match tab[i]? with | some (.n x) => some x | _ => none
  | .lzero => none

/-- A level reference: the zero level's handle `lzH`, or an earlier level entry. -/
def getLH (lzH : Handle) (tab : Array HVal) : PRef → Option Handle
  | .lzero => some lzH
  | .idx i => match tab[i]? with | some (.l x) => some x | _ => none
  | .anon => none

/-- An expression reference. -/
def getEH (tab : Array HVal) : PRef → Option Handle
  | .idx i => match tab[i]? with | some (.e x) => some x | _ => none
  | _ => none

/-- Give up unless present. -/
@[inline] def need {α : Type} : Option α → SB α
  | some a => pure a
  | none => fun _ => none

/-- **One entry interned** (the model of the written entry step): the references read, then M1's `mk*`
(a name or string entry first interns its STRING node; a constant entry first its LEVEL LIST node). -/
def entH (anonH lzH : Handle) (tab : Array HVal) : PEnt → SB HVal
  | .ns p s => do
    let hp ← need (getNH anonH tab p); let hs ← lift (·.internS s); pure (.n (← lift (·.mkNStr hp hs)))
  | .nn p i => do let hp ← need (getNH anonH tab p); pure (.n (← lift (·.mkNNum hp i)))
  | .ls u => do let hu ← need (getLH lzH tab u); pure (.l (← lift (·.mkLSucc hu)))
  | .lM u v => do
    let hu ← need (getLH lzH tab u); let hv ← need (getLH lzH tab v); pure (.l (← lift (·.mkLMax hu hv)))
  | .lI u v => do
    let hu ← need (getLH lzH tab u); let hv ← need (getLH lzH tab v); pure (.l (← lift (·.mkLIMax hu hv)))
  | .lp n => do let hn ← need (getNH anonH tab n); pure (.l (← lift (·.mkLParam hn)))
  | .b i => do pure (.e (← lift (·.mkBVar i)))
  | .f i ty => do let ht ← need (getEH tab ty); pure (.e (← lift (·.mkFVar i ht)))
  | .s u => do let hu ← need (getLH lzH tab u); pure (.e (← lift (·.mkSort hu)))
  | .c n us => do
    let hn ← need (getNH anonH tab n); let hus ← need (us.mapM (getLH lzH tab))
    let hl ← lift (·.internLs hus); pure (.e (← lift (·.mkConst hn hl)))
  | .a f x => do
    let hf ← need (getEH tab f); let hx ← need (getEH tab x); pure (.e (← lift (·.mkApp hf hx)))
  | .lam ty b => do
    let ht ← need (getEH tab ty); let hb ← need (getEH tab b); pure (.e (← lift (·.mkLam ht hb)))
  | .fa ty b => do
    let ht ← need (getEH tab ty); let hb ← need (getEH tab b); pure (.e (← lift (·.mkForallE ht hb)))
  | .le ty v b => do
    let ht ← need (getEH tab ty); let hv ← need (getEH tab v); let hb ← need (getEH tab b)
    pure (.e (← lift (·.mkLetE ht hv hb)))
  | .ln v => do pure (.e (← lift (·.mkNatLit v)))
  | .lstr s => do let hs ← lift (·.internS s); pure (.e (← lift (·.mkStrLit hs)))
  | .p sn i e => do
    let hs ← need (getNH anonH tab sn); let he ← need (getEH tab e); pure (.e (← lift (·.mkProj hs i he)))

/-- The table of a blob's handles, entry by entry. -/
def tabH (anonH lzH : Handle) (tab : Array HVal) : List PEnt → SB (Array HVal)
  | [] => pure tab
  | en :: es => do tabH anonH lzH (tab.push (← entH anonH lzH tab en)) es

/-- **A blob interned**: its root's handle. -/
def blobH (anonH lzH : Handle) (bl : PBlob) : SB Handle := do
  need (getEH (← tabH anonH lzH #[] bl.ents) bl.root)

/-- A type pin's name interned (prefix first, as M1's `encodeN`). -/
def nameH (n : Name) : SB Handle := lift (·.encodeN n)

/-- **One variant on handles**: the toolchain's STRING handle; in `opOrder`: 11 pin handles, 11 proof
handle lists, 11 lists of (name handle, type handle). -/
structure PinSetH where
  toolchain : Handle
  pins : List Handle
  proofs : List (List Handle)
  typePins : List (List (Handle × Handle))
  deriving DecidableEq, Repr, Inhabited

/-- One operation object on handles (file order). -/
structure OpH where
  op : String
  pin : Handle
  proofs : List Handle
  typePins : List (Handle × Handle)
  deriving DecidableEq, Repr, Inhabited

def maxProofs : Nat := 8
def maxTypePins : Nat := 4

def opH (anonH lzH : Handle) (o : POp) : SB OpH := do
  let _ ← need (if o.proofs.length ≤ maxProofs ∧ o.typePins.length ≤ maxTypePins then some () else none)
  let pin ← blobH anonH lzH o.pin
  let proofs ← o.proofs.mapM (blobH anonH lzH)
  let tps ← o.typePins.mapM fun (s, bl) => do
    let n ← need (nameOfStr s)
    let hn ← nameH n
    let hb ← blobH anonH lzH bl
    pure (hn, hb)
  pure ⟨o.op, pin, proofs, tps⟩

/-- **One variant interned** (the model of the written variant parse after the scan), IN THE FILE'S ORDER:
the toolchain string, then every operation object of the dump in turn (`opH`); then the fields picked in
`opOrder`, each the first operation of its name (as `setE`). The interns depend only on the dump, not on
the field order. -/
def setH (anonH lzH : Handle) (d : PDump) : SB PinSetH := do
  let tc ← lift (·.internS d.toolchain)
  let hs ← d.ops.mapM (opH anonH lzH)
  let sel ← need (opOrder.mapM fun n => hs.find? (·.op == n))
  pure ⟨tc, sel.map (·.pin), sel.map (·.proofs), sel.map (·.typePins)⟩

/-- **The decode of a variant on handles** (what the link speaks of). -/
def decSet (st : Store) (p : PinSetH) : Option NatOpPinSet := do
  let tc ← st.decodeS p.toolchain
  let pins ← p.pins.mapM st.decodeE
  let proofs ← p.proofs.mapM (·.mapM st.decodeE)
  let tps ← p.typePins.mapM (·.mapM fun (n, e) => opt2 Prod.mk (st.decodeN n) (st.decodeE e))
  mkSet tc pins proofs tps

/-! ## The pin state and its two functions -/

structure PinSt where
  buf : ByteArray
  next : Nat
  parsed : Array PinSetH
  deriving Inhabited

/-- At most this many variants are parsed. -/
def maxVariants : Nat := 8

/-- **`pn_init`**: the cursor at the buffer's start, nothing parsed. Reads nothing; never gives up. -/
def pnInit (buf : ByteArray) : PinSt := ⟨buf, 0, #[]⟩

def pnVariant (anonH lzH : Handle) (k : Nat) (st : Store) (ps : PinSt) :
    Except Stop (Option PinSetH × Store × PinSt) :=
  if hk : k < ps.parsed.size then .ok (some ps.parsed[k], st, ps)
  else if k = ps.parsed.size then
    match sliceAt ps.buf ps.next with
    | none => .ok (none, st, ps)
    | some L =>
      if maxVariants ≤ ps.parsed.size then .error .exhausted
      else
        match scanDump ps.buf (ps.next + 8) L with
        | none => .error .exhausted
        | some d =>
          match setH anonH lzH d st with
          | none => .error .exhausted
          | some (p, st') => .ok (some p, st', ⟨ps.buf, ps.next + 8 + L, ps.parsed.push p⟩)
  else .ok (none, st, ps)

end ConLecheX86.Model.Pins
