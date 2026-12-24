module

public import ConLecheX86.M3a.InstRev

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

/-- The cursor's bound in the abstraction walks. The cursor is compared with no field of a node (what is replaced is a
free variable, which can stand below any number of binders), so it need not stay in the range field: the only number made
from it is the index of a new `bvar`, and `Store.intern` refuses an index that no node holds. The bound keeps the cursor
in the half of the memo's key that holds it. -/
def absLim : Nat := 2147483647

/-- The fvar cutoff on the header: a node with no fvar (`hasFV = false`) has nothing to abstract.
CHOICE: con-leche cuts on the fvar RANGE (`e.fvarB ≤ d`); the header holds only the has-fvar bit
(R0 rev 1), so the model cuts on `fvarB = 0`, a weaker cut; a node with fvars all below `d` is
walked and rebuilt to itself (interning finds it). Value-neutral. -/
@[inline] def fvCut (st : Store) (h : Handle) : Bool := !st.hasFV h

def fvr8R : Expr → Bool
  | .fvar idx _ => decide (8 ≤ idx)
  | .bvar _ | .sort _ | .const _ _ => false
  | .lit (.natVal v) => decide (2 ^ 64 ≤ v)
  | .lit (.strVal _) | .lit (.byteArrayVal _) => false
  | .app f a => fvr8R f || fvr8R a
  | .lam ty body | .forallE ty body => fvr8R ty || fvr8R body
  | .letE ty val body => fvr8R ty || fvr8R val || fvr8R body
  | .proj _ _ e => fvr8R e

/-- Bit 11 of the term of node `h`: `fvr8R` of its decoding with nothing open (the header speaks of the numbers in the nodes; `false` when it does not decode). Irreducible, so
that no reduction of a walk goes through `decodeE`. -/
@[irreducible] def fvrOf (st : Store) (h : Handle) : Bool :=
  match ({ st with ctx := [] } : Store).decodeE h with | some E => fvr8R E | none => false

@[inline] def absCut (st : Store) (d : Nat) (h : Handle) : Bool :=
  fvCut st h || (decide (8 ≤ d) && !fvrOf st h)

/-! ## `abstract1` -/

mutual

/-- `enter` of `abstract1`: the fvar cutoff on a child (before the call), else the walk. -/
def abs1Enter (useMemo : MemoPolicy) (d : Nat) (c : Handle) (k : Nat) (s : WS) :
    Option (Handle × WS) :=
  if absCut s.st d c then some (c, s) else abs1Go useMemo d c k s
termination_by (c, 1)

/-- The walk of `abstract1` on a node past the cutoff (`abstract1P d e k` onto handles): `fvar d`
becomes `bvar k`, `k` bumped under a binder.
A binder body is entered at `k + 1` only if `k + 1 < absLim`, else the walk gives up; it gives up too where the
index of the new variable fits no node. The new node is always interned (no "unchanged" test). -/
def abs1Go (useMemo : MemoPolicy) (d : Nat) (h : Handle) (k : Nat) (s : WS) :
    Option (Handle × WS) :=
  match s.st.viewE? h with
  | none => none
  | some (.fvar idx _) => if idx = d then s.intern (.bvar k) else some (h, s)
  | some (.bvar _) | some (.sort _) | some (.const ..) | some (.natLit _) | some (.strLit _) =>
    some (h, s)
  | some (.app f a) =>
    if hf : f < h then if ha : a < h then
      withMemo useMemo h k s fun s =>
        match abs1Enter useMemo d f k s with
        | none => none
        | some (f', s) =>
        match abs1Enter useMemo d a k s with
        | none => none
        | some (a', s) => s.intern (.app f' a')
    else none else none
  | some (.lam ty b) =>
    if ht : ty < h then if hb : b < h then if k + 1 < absLim then
      withMemo useMemo h k s fun s =>
        match abs1Enter useMemo d ty k s with
        | none => none
        | some (ty', s) =>
        match abs1Enter useMemo d b (k + 1) s with
        | none => none
        | some (b', s) => s.intern (.lam ty' b')
    else none else none else none
  | some (.forallE ty b) =>
    if ht : ty < h then if hb : b < h then if k + 1 < absLim then
      withMemo useMemo h k s fun s =>
        match abs1Enter useMemo d ty k s with
        | none => none
        | some (ty', s) =>
        match abs1Enter useMemo d b (k + 1) s with
        | none => none
        | some (b', s) => s.intern (.forallE ty' b')
    else none else none else none
  | some (.letE ty x b) =>
    if ht : ty < h then if hx : x < h then if hb : b < h then if k + 1 < absLim then
      withMemo useMemo h k s fun s =>
        match abs1Enter useMemo d ty k s with
        | none => none
        | some (ty', s) =>
        match abs1Enter useMemo d x k s with
        | none => none
        | some (x', s) =>
        match abs1Enter useMemo d b (k + 1) s with
        | none => none
        | some (b', s) => s.intern (.letE ty' x' b')
    else none else none else none else none
  | some (.proj sn i e) =>
    if he : e < h then
      withMemo useMemo h k s fun s =>
        match abs1Enter useMemo d e k s with
        | none => none
        | some (e', s) => s.intern (.proj sn i e')
    else none
termination_by (h, 0)

end

/-- **`Expr.abstract1` on handles** (con-leche `abstract1C e d k`): the cutoff, the cursor bound, then
the walk under a fresh memo; the store after the walk.
A depth from `2 ^ 28` on (no name of the context is ever one) and a cursor `k ≥ absLim` give up at the entry, after the cutoff, so a closed term is still returned as it is at any
cursor. -/
def abs1W (useMemo : MemoPolicy) (st : Store) (e : Handle) (d : Nat) (k : Nat := 0) :
    Option (Handle × Store) :=
  if absCut st d e then some (e, st)
  else if k < absLim ∧ d < 2 ^ 28 then
    match abs1Go useMemo d e k { st := st } with
    | some (r, w) => some (r, w.st)
    | none => none
  else none

/-! ## `abstractRange` -/

mutual

/-- `enter` of `abstractRange`: the fvar cutoff on a child, else the walk. -/
def absRangeEnter (useMemo : MemoPolicy) (d k : Nat) (x : Handle) (c : Nat) (s : WS) :
    Option (Handle × WS) :=
  if absCut s.st d x then some (x, s) else absRangeGo useMemo d k x c s
termination_by (x, 1)

/-- The walk of `abstractRange` on a node past the cutoff (`abstractRangeP d k e c` onto handles):
`fvar idx` with `d ≤ idx < d + k` becomes `bvar (c + (d + k - 1 - idx))`, `c` bumped under a binder.
A binder body is entered at `c + 1` only if `c + 1 < absLim`, else give up; no "unchanged" test (always intern); the
memo is keyed by (handle, c) as con-leche's `MemoXP`. -/
def absRangeGo (useMemo : MemoPolicy) (d k : Nat) (h : Handle) (c : Nat) (s : WS) :
    Option (Handle × WS) :=
  match s.st.viewE? h with
  | none => none
  | some (.fvar idx _) =>
    if d ≤ idx ∧ idx < d + k then s.intern (.bvar (c + (d + k - 1 - idx))) else some (h, s)
  | some (.bvar _) | some (.sort _) | some (.const ..) | some (.natLit _) | some (.strLit _) =>
    some (h, s)
  | some (.app f a) =>
    if hf : f < h then if ha : a < h then
      withMemo useMemo h c s fun s =>
        match absRangeEnter useMemo d k f c s with
        | none => none
        | some (f', s) =>
        match absRangeEnter useMemo d k a c s with
        | none => none
        | some (a', s) => s.intern (.app f' a')
    else none else none
  | some (.lam ty b) =>
    if ht : ty < h then if hb : b < h then if c + 1 < absLim then
      withMemo useMemo h c s fun s =>
        match absRangeEnter useMemo d k ty c s with
        | none => none
        | some (ty', s) =>
        match absRangeEnter useMemo d k b (c + 1) s with
        | none => none
        | some (b', s) => s.intern (.lam ty' b')
    else none else none else none
  | some (.forallE ty b) =>
    if ht : ty < h then if hb : b < h then if c + 1 < absLim then
      withMemo useMemo h c s fun s =>
        match absRangeEnter useMemo d k ty c s with
        | none => none
        | some (ty', s) =>
        match absRangeEnter useMemo d k b (c + 1) s with
        | none => none
        | some (b', s) => s.intern (.forallE ty' b')
    else none else none else none
  | some (.letE ty x b) =>
    if ht : ty < h then if hx : x < h then if hb : b < h then if c + 1 < absLim then
      withMemo useMemo h c s fun s =>
        match absRangeEnter useMemo d k ty c s with
        | none => none
        | some (ty', s) =>
        match absRangeEnter useMemo d k x c s with
        | none => none
        | some (x', s) =>
        match absRangeEnter useMemo d k b (c + 1) s with
        | none => none
        | some (b', s) => s.intern (.letE ty' x' b')
    else none else none else none else none
  | some (.proj sn i e) =>
    if he : e < h then
      withMemo useMemo h c s fun s =>
        match absRangeEnter useMemo d k e c s with
        | none => none
        | some (e', s) => s.intern (.proj sn i e')
    else none
termination_by (h, 0)

end

/-- **`Expr.abstractRange` on handles** (con-leche `abstractRangeC e d k c`): `k = 0` is the identity
(no walk), the cutoff, the cursor bound, then the walk under a fresh memo.
As `abs1W`, a depth or a number of variables from `2 ^ 28` on and a cursor `c ≥ absLim` gives up at the entry, after the two identity tests. -/
def absRangeW (useMemo : MemoPolicy) (st : Store) (e : Handle) (d k : Nat) (c : Nat := 0) :
    Option (Handle × Store) :=
  if k = 0 then some (e, st)
  else if absCut st d e then some (e, st)
  else if c < absLim ∧ d < 2 ^ 28 ∧ k < 2 ^ 28 then
    match absRangeGo useMemo d k e c { st := st } with
    | some (r, w) => some (r, w.st)
    | none => none
  else none

end ConLecheX86.Model
