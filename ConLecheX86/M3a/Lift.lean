module

public import ConLecheX86.M3a.InstRev

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

/-! ## `liftLooseBVars` -/

mutual

/-- `enter` of `liftLooseBVars`: the header cutoff on a child (before the call), else the walk. -/
def liftEnter (useMemo : MemoPolicy) (amount : Nat) (x : Handle) (c : Nat) (s : WS) :
    Option (Handle × WS) :=
  if lbrCut s.st x c then some (x, s) else liftGo useMemo amount x c s
termination_by (x, 1)

/-- The walk of `liftLooseBVars` on a node past the cutoff (`liftLooseBVarsP amount e c` onto
handles): a `bvar i` with `i ≥ c` becomes `bvar (i + amount)`.
CHOICE (as InstRev): a binder body is entered at `c + 1` while `c < satLbr`; from there on it is taken AS IT IS (every
variable of a stored term has an index of at most `satLbr`, `Node.fits`, so none below `c + 1` binders reaches past
them); the new node is always interned (no "unchanged" test, also for `amount = 0`: no shortcut, as
con-leche's walk has none); the memo is keyed by (handle, c). -/
def liftGo (useMemo : MemoPolicy) (amount : Nat) (h : Handle) (c : Nat) (s : WS) :
    Option (Handle × WS) :=
  match s.st.viewE? h with
  | none => none
  | some (.bvar i) => if c ≤ i then s.intern (.bvar (i + amount)) else some (h, s)
  | some (.fvar ..) | some (.sort _) | some (.const ..) | some (.natLit _) | some (.strLit _) =>
    some (h, s)
  | some (.app f a) =>
    if hf : f < h then if ha : a < h then
      withMemo useMemo h c s fun s =>
        match liftEnter useMemo amount f c s with
        | none => none
        | some (f', s) =>
        match liftEnter useMemo amount a c s with
        | none => none
        | some (a', s) => s.intern (.app f' a')
    else none else none
  | some (.lam ty b) =>
    if ht : ty < h then if hb : b < h then
      withMemo useMemo h c s fun s =>
        match liftEnter useMemo amount ty c s with
        | none => none
        | some (ty', s) =>
        match (if c < satLbr then liftEnter useMemo amount b (c + 1) s else some (b, s)) with
        | none => none
        | some (b', s) => s.intern (.lam ty' b')
    else none else none
  | some (.forallE ty b) =>
    if ht : ty < h then if hb : b < h then
      withMemo useMemo h c s fun s =>
        match liftEnter useMemo amount ty c s with
        | none => none
        | some (ty', s) =>
        match (if c < satLbr then liftEnter useMemo amount b (c + 1) s else some (b, s)) with
        | none => none
        | some (b', s) => s.intern (.forallE ty' b')
    else none else none
  | some (.letE ty x b) =>
    if ht : ty < h then if hx : x < h then if hb : b < h then
      withMemo useMemo h c s fun s =>
        match liftEnter useMemo amount ty c s with
        | none => none
        | some (ty', s) =>
        match liftEnter useMemo amount x c s with
        | none => none
        | some (x', s) =>
        match (if c < satLbr then liftEnter useMemo amount b (c + 1) s else some (b, s)) with
        | none => none
        | some (b', s) => s.intern (.letE ty' x' b')
    else none else none else none
  | some (.proj sn i e) =>
    if he : e < h then
      withMemo useMemo h c s fun s =>
        match liftEnter useMemo amount e c s with
        | none => none
        | some (e', s) => s.intern (.proj sn i e')
    else none
termination_by (h, 0)

end

/-- **`Expr.liftLooseBVars amount c` on handles** (con-leche `liftLooseBVarsC amount e c`): the
cutoff, the cursor bound, then the walk under a fresh memo; the store after the walk.
CHOICE (InstRev's entry rule): a cursor `c ≥ satLbr` gives up, after the cutoff (a cut term is
returned at any cursor). A saturated range is never cut (`lbrCut`): it takes the walk. -/
def liftLBW (useMemo : MemoPolicy) (st : Store) (amount : Nat) (e : Handle) (c : Nat := 0) :
    Option (Handle × Store) :=
  if amount = 0 then some (e, st)
  else if lbrCut st e c then some (e, st)
  else if c < satLbr then
    match liftGo useMemo amount e c { st := st } with
    | some (r, w) => some (r, w.st)
    | none => none
  else none

/-! ## `instantiateLift` -/

mutual

/-- `enter` of `instantiateLift`: the header cutoff on a child, else the walk. -/
def instLiftEnter (useMemo : MemoPolicy) (vs : Array Handle) (x : Handle) (d : Nat) (s : WS) :
    Option (Handle × WS) :=
  if lbrCut s.st x d then some (x, s) else instLiftGo useMemo vs x d s
termination_by (x, 1)

/-- The walk of `instantiateLift` on a node past the cutoff (`instantiateLiftP vs e d` onto handles):
`bvar j` below `d` stays, `bvar (d + i)` for a value `i` becomes value `i` lifted past the `d` binders
crossed (`liftLBW … d vs[i] 0`), a `bvar` above the values is lowered by their count.
CHOICE: the value's lift runs as its own top-level walk (con-leche's `liftLooseBVarsC d v 0`: its
own fresh memo, same memo policy), and the caller's memo is kept across it; no shortcut for `d = 0`
(con-leche has none). A binder body is entered at `d + 1` while `d < satLbr` and taken as it is from there on (as in
`liftGo`); always intern; memo keyed by (handle, d). -/
def instLiftGo (useMemo : MemoPolicy) (vs : Array Handle) (h : Handle) (d : Nat) (s : WS) :
    Option (Handle × WS) :=
  match s.st.viewE? h with
  | none => none
  | some (.bvar j) =>
    if j < d then some (h, s)
    else if hj : j - d < vs.size then
      match liftLBW useMemo s.st d vs[j - d] 0 with
      | none => none
      | some (r, st') => some (r, { s with st := st' })
    else s.intern (.bvar (j - vs.size))
  | some (.fvar ..) | some (.sort _) | some (.const ..) | some (.natLit _) | some (.strLit _) =>
    some (h, s)
  | some (.app f a) =>
    if hf : f < h then if ha : a < h then
      withMemo useMemo h d s fun s =>
        match instLiftEnter useMemo vs f d s with
        | none => none
        | some (f', s) =>
        match instLiftEnter useMemo vs a d s with
        | none => none
        | some (a', s) => s.intern (.app f' a')
    else none else none
  | some (.lam ty b) =>
    if ht : ty < h then if hb : b < h then
      withMemo useMemo h d s fun s =>
        match instLiftEnter useMemo vs ty d s with
        | none => none
        | some (ty', s) =>
        match (if d < satLbr then instLiftEnter useMemo vs b (d + 1) s else some (b, s)) with
        | none => none
        | some (b', s) => s.intern (.lam ty' b')
    else none else none
  | some (.forallE ty b) =>
    if ht : ty < h then if hb : b < h then
      withMemo useMemo h d s fun s =>
        match instLiftEnter useMemo vs ty d s with
        | none => none
        | some (ty', s) =>
        match (if d < satLbr then instLiftEnter useMemo vs b (d + 1) s else some (b, s)) with
        | none => none
        | some (b', s) => s.intern (.forallE ty' b')
    else none else none
  | some (.letE ty x b) =>
    if ht : ty < h then if hx : x < h then if hb : b < h then
      withMemo useMemo h d s fun s =>
        match instLiftEnter useMemo vs ty d s with
        | none => none
        | some (ty', s) =>
        match instLiftEnter useMemo vs x d s with
        | none => none
        | some (x', s) =>
        match (if d < satLbr then instLiftEnter useMemo vs b (d + 1) s else some (b, s)) with
        | none => none
        | some (b', s) => s.intern (.letE ty' x' b')
    else none else none else none
  | some (.proj sn i e) =>
    if he : e < h then
      withMemo useMemo h d s fun s =>
        match instLiftEnter useMemo vs e d s with
        | none => none
        | some (e', s) => s.intern (.proj sn i e')
    else none
termination_by (h, 0)

end

/-- **`Expr.instantiateLift` on handles** (con-leche `instantiateLiftC e vs d`; the values as an
array of handles, innermost first): the cutoff, the cursor bound, then the walk under a fresh memo.
CHOICE (InstRev's entry rule): a cursor `d ≥ satLbr` gives up, after the cutoff. -/
def instLiftW (useMemo : MemoPolicy) (st : Store) (e : Handle) (vs : Array Handle) (d : Nat := 0) :
    Option (Handle × Store) :=
  if lbrCut st e d then some (e, st)
  else if d < satLbr then
    match instLiftGo useMemo vs e d { st := st } with
    | some (r, w) => some (r, w.st)
    | none => none
  else none

end ConLecheX86.Model
