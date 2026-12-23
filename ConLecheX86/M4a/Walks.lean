-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M4a.Env
public import ConLecheX86.M4a.Top
public import ConLecheX86.M4a.ResWalk

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

/-! ## 1. Closedness and free variables -/

/-- `looseBVarsBounded k` on a handle. Below the saturation value the header's range is exact
(`lbr = bvarBound`), so the answer is `lbr ≤ k` with no walk; a saturated node (some bound variable below it
has an index of at least `satLbr - 1`) is walked, with a visited set of (handle, depth) pairs answered
`true`. -/
def lbbGo (st : Store) (k : Nat) (h : Handle) (vis : PSet) : Option (Bool × PSet) :=
  if st.lbr h < satLbr then some (decide (st.lbr h ≤ k), vis)
  else if vis.contains (h, k) then some (true, vis)
  else
    match st.viewE? h with
    | some (.bvar i) => some (decide (i < k), vis)
    | some (.fvar _ _) => some (true, vis)
    | some (.sort _) => some (true, vis)
    | some (.const _ _) => some (true, vis)
    | some (.natLit _) => some (true, vis)
    | some (.strLit _) => some (true, vis)
    | some (.app f a) =>
      if _hf : f < h then if _ha : a < h then
        seqW (lbbGo st k f vis) fun vis =>
        seqW (lbbGo st k a vis) fun vis => some (true, vis.insert (h, k))
      else none else none
    | some (.lam ty b) =>
      if _hty : ty < h then if _hb : b < h then
        seqW (lbbGo st k ty vis) fun vis =>
        seqW (lbbGo st (k + 1) b vis) fun vis => some (true, vis.insert (h, k))
      else none else none
    | some (.forallE ty b) =>
      if _hty : ty < h then if _hb : b < h then
        seqW (lbbGo st k ty vis) fun vis =>
        seqW (lbbGo st (k + 1) b vis) fun vis => some (true, vis.insert (h, k))
      else none else none
    | some (.letE ty v b) =>
      if _hty : ty < h then if _hv : v < h then if _hb : b < h then
        seqW (lbbGo st k ty vis) fun vis =>
        seqW (lbbGo st k v vis) fun vis =>
        seqW (lbbGo st (k + 1) b vis) fun vis => some (true, vis.insert (h, k))
      else none else none else none
    | some (.proj _ _ e) =>
      if _he : e < h then
        seqW (lbbGo st k e vis) fun vis => some (true, vis.insert (h, k))
      else none
    | none => none
termination_by h

/-- **`looseBVarsBounded 0`** (the first front-door check of a type or value). The header read when the
range is below saturation; the exact walk otherwise. `none` only at a node that does not decode. -/
def closedH (st : Store) (h : Handle) : Option Bool :=
  if st.lbr h < satLbr then some (st.lbr h == 0) else (lbbGo st 0 h {}).map (·.1)

/-- **`hasFvar`**: the header bit (exact under `WF`, M1's `hasFV_spec`). -/
def hasFvarH (st : Store) (h : Handle) : Bool := st.hasFV h

/-! ## 2. Level parameters defined -/

/-- `Level.allParamsDefined ps` on a LEVEL handle: the `hasLP` cutoff, the visited set, then the node. -/
def lpGoL (st : Store) (ps : List Handle) (h : Handle) (vis : HSet) : Option (Bool × HSet) :=
  if !st.hasLP h then some (true, vis)
  else if vis.contains h then some (true, vis)
  else
    match st.viewL? h with
    | some .zero => some (true, vis)
    | some (.succ u) =>
      if _hu : u < h then seqW (lpGoL st ps u vis) fun vis => some (true, vis.insert h) else none
    | some (.max u v) =>
      if _hu : u < h then if _hv : v < h then
        seqW (lpGoL st ps u vis) fun vis =>
        seqW (lpGoL st ps v vis) fun vis => some (true, vis.insert h)
      else none else none
    | some (.imax u v) =>
      if _hu : u < h then if _hv : v < h then
        seqW (lpGoL st ps u vis) fun vis =>
        seqW (lpGoL st ps v vis) fun vis => some (true, vis.insert h)
      else none else none
    | some (.param n) => if ps.contains n then some (true, vis.insert h) else some (false, vis)
    | none => none
termination_by h

/-- `List.all (Level.allParamsDefined ps)` on a list of LEVEL handles. -/
def lpGoLL (st : Store) (ps : List Handle) : List Handle → HSet → Option (Bool × HSet)
  | [], vis => some (true, vis)
  | u :: us, vis => seqW (lpGoL st ps u vis) fun vis => lpGoLL st ps us vis

/-- The same on a LEVEL-LIST handle: the cutoff, the visited set, then the list. -/
def lpGoLs (st : Store) (ps : List Handle) (h : Handle) (vis : HSet) : Option (Bool × HSet) :=
  if !st.hasLP h then some (true, vis)
  else if vis.contains h then some (true, vis)
  else
    match st.viewLs? h with
    | some us => seqW (lpGoLL st ps us vis) fun vis => some (true, vis.insert h)
    | none => none

/-- `Expr.allLevelParamsDefined ps` on an EXPRESSION handle: the `hasLP` cutoff at every node (a node without
level parameters is `true`, con-leche's `allLevelParamsDefined_of_not_hasLevelParam`), the visited set, then
the node (`sort`: its level; `const`: its level list; binders and applications: the children; `fvar`: the
type; literals and `bvar`: `true`). -/
def lpGoE (st : Store) (ps : List Handle) (h : Handle) (vis : HSet) : Option (Bool × HSet) :=
  if !st.hasLP h then some (true, vis)
  else if vis.contains h then some (true, vis)
  else
    match st.viewE? h with
    | some (.bvar _) => some (true, vis)
    | some (.fvar _ ty) =>
      if _hty : ty < h then seqW (lpGoE st ps ty vis) fun vis => some (true, vis.insert h) else none
    | some (.sort u) => seqW (lpGoL st ps u vis) fun vis => some (true, vis.insert h)
    | some (.const _ us) => seqW (lpGoLs st ps us vis) fun vis => some (true, vis.insert h)
    | some (.app f a) =>
      if _hf : f < h then if _ha : a < h then
        seqW (lpGoE st ps f vis) fun vis =>
        seqW (lpGoE st ps a vis) fun vis => some (true, vis.insert h)
      else none else none
    | some (.lam ty b) =>
      if _hty : ty < h then if _hb : b < h then
        seqW (lpGoE st ps ty vis) fun vis =>
        seqW (lpGoE st ps b vis) fun vis => some (true, vis.insert h)
      else none else none
    | some (.forallE ty b) =>
      if _hty : ty < h then if _hb : b < h then
        seqW (lpGoE st ps ty vis) fun vis =>
        seqW (lpGoE st ps b vis) fun vis => some (true, vis.insert h)
      else none else none
    | some (.letE ty v b) =>
      if _hty : ty < h then if _hv : v < h then if _hb : b < h then
        seqW (lpGoE st ps ty vis) fun vis =>
        seqW (lpGoE st ps v vis) fun vis =>
        seqW (lpGoE st ps b vis) fun vis => some (true, vis.insert h)
      else none else none else none
    | some (.natLit _) => some (true, vis)
    | some (.strLit _) => some (true, vis)
    | some (.proj _ _ e) =>
      if _he : e < h then seqW (lpGoE st ps e vis) fun vis => some (true, vis.insert h) else none
    | none => none
termination_by h

/-- **`allLevelParamsDefined`** of the decoded term at the decoded parameter names `ps` (NAME handles): the
header fast path, else the walk. `none` only at a node that does not decode. -/
def allLPDefinedH (st : Store) (ps : List Handle) (h : Handle) : Option Bool :=
  if !st.hasLP h then some true else (lpGoE st ps h {}).map (·.1)

/-! ## 5. No duplicate level parameter names -/

/-- **`Name.nodup`** on NAME handles (names are interned: handle compare = name compare under `WF`). -/
def nodupH : List Handle → Bool
  | [] => true
  | n :: ns => !ns.contains n && nodupH ns

/-! ## 6. The error class of a failed constants check -/

/-- "Does NOT mention the name `sorryH`" (an all-walk; `true` = no occurrence), a `const`'s name and a
`proj`'s structure name included, `fvar` types walked (con-leche's `mentionsAnyConst` at one name). -/
def nsGo (st : Store) (sorryH : Handle) (h : Handle) (vis : HSet) : Option (Bool × HSet) :=
  if vis.contains h then some (true, vis)
  else
    match st.viewE? h with
    | some (.bvar _) => some (true, vis)
    | some (.sort _) => some (true, vis)
    | some (.natLit _) => some (true, vis)
    | some (.strLit _) => some (true, vis)
    | some (.const n _) => some (n != sorryH, vis)
    | some (.fvar _ ty) =>
      if _hty : ty < h then seqW (nsGo st sorryH ty vis) fun vis => some (true, vis.insert h) else none
    | some (.app f a) =>
      if _hf : f < h then if _ha : a < h then
        seqW (nsGo st sorryH f vis) fun vis =>
        seqW (nsGo st sorryH a vis) fun vis => some (true, vis.insert h)
      else none else none
    | some (.lam ty b) =>
      if _hty : ty < h then if _hb : b < h then
        seqW (nsGo st sorryH ty vis) fun vis =>
        seqW (nsGo st sorryH b vis) fun vis => some (true, vis.insert h)
      else none else none
    | some (.forallE ty b) =>
      if _hty : ty < h then if _hb : b < h then
        seqW (nsGo st sorryH ty vis) fun vis =>
        seqW (nsGo st sorryH b vis) fun vis => some (true, vis.insert h)
      else none else none
    | some (.letE ty v b) =>
      if _hty : ty < h then if _hv : v < h then if _hb : b < h then
        seqW (nsGo st sorryH ty vis) fun vis =>
        seqW (nsGo st sorryH v vis) fun vis =>
        seqW (nsGo st sorryH b vis) fun vis => some (true, vis.insert h)
      else none else none else none
    | some (.proj sn _ e) =>
      if sn == sorryH then some (false, vis)
      else if _he : e < h then seqW (nsGo st sorryH e vis) fun vis => some (true, vis.insert h)
      else none
    | none => none
termination_by h

/-- **`mentionsAnyConst [sorryAxName]`** of the decoded term; `sorryH` is the NAME handle of `sorryAx` (or
`0` when that name is not interned: then no node names it). `none` only at a node that does not decode. -/
def mentionsSorryH (st : Store) (sorryH : Handle) (h : Handle) : Option Bool :=
  (nsGo st sorryH h {}).map (!·.1)

/-- "Contains NO string literal" (an all-walk; `fvar` types and `proj` subjects walked). -/
def nslGo (st : Store) (h : Handle) (vis : HSet) : Option (Bool × HSet) :=
  if vis.contains h then some (true, vis)
  else
    match st.viewE? h with
    | some (.bvar _) => some (true, vis)
    | some (.sort _) => some (true, vis)
    | some (.natLit _) => some (true, vis)
    | some (.strLit w) => if w < byteMark then some (false, vis) else some (true, vis)
    | some (.const _ _) => some (true, vis)
    | some (.fvar _ ty) =>
      if _hty : ty < h then seqW (nslGo st ty vis) fun vis => some (true, vis.insert h) else none
    | some (.app f a) =>
      if _hf : f < h then if _ha : a < h then
        seqW (nslGo st f vis) fun vis =>
        seqW (nslGo st a vis) fun vis => some (true, vis.insert h)
      else none else none
    | some (.lam ty b) =>
      if _hty : ty < h then if _hb : b < h then
        seqW (nslGo st ty vis) fun vis =>
        seqW (nslGo st b vis) fun vis => some (true, vis.insert h)
      else none else none
    | some (.forallE ty b) =>
      if _hty : ty < h then if _hb : b < h then
        seqW (nslGo st ty vis) fun vis =>
        seqW (nslGo st b vis) fun vis => some (true, vis.insert h)
      else none else none
    | some (.letE ty v b) =>
      if _hty : ty < h then if _hv : v < h then if _hb : b < h then
        seqW (nslGo st ty vis) fun vis =>
        seqW (nslGo st v vis) fun vis =>
        seqW (nslGo st b vis) fun vis => some (true, vis.insert h)
      else none else none else none
    | some (.proj _ _ e) =>
      if _he : e < h then seqW (nslGo st e vis) fun vis => some (true, vis.insert h) else none
    | none => none
termination_by h

/-- **Does the decoded term contain a string literal** (con-leche's `(Expr.hasStrLitGo {} e).1`). `none` only
at a node that does not decode. -/
def hasStrLitH (st : Store) (h : Handle) : Option Bool := (nslGo st h {}).map (!·.1)

/-- **The exit of a failed constants check** (con-leche's `unresolvedConstsErrorL strOk where_ e`, by class:
`notImplemented` = decline, `invalid` = reject): a string literal before the String support declines; a
mention of `sorryAx` declines; anything else rejects. `strOk` is `strLitStored env`. -/
def unresolvedExitH (st : Store) (sorryH : Handle) (strOk : Bool) (h : Handle) : Option Exit :=
  let rest : Option Exit :=
    match mentionsSorryH st sorryH h with
    | some true => some .decline
    | some false => some .reject
    | none => none
  if strOk then rest
  else
    match hasStrLitH st h with
    | some true => some .decline
    | some false => rest
    | none => none

end ConLecheX86.Model
