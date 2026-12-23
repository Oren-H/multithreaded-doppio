module

public import ConLecheX86.M3a.WalkBase

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

/-- The per-call memo policy of `inst_rev_range`: form 1 never probes. A policy is
value- and store-neutral; it is a parameter so that each written form has its model. -/
abbrev MemoPolicy := Store → Handle → Bool

/-- Form 1: no memo. -/
def memoNever : MemoPolicy := fun _ _ => false

@[inline] def withMemo (useMemo : MemoPolicy) (h : Handle) (c : Nat) (s : WS)
    (descend : WS → Option (Handle × WS)) : Option (Handle × WS) :=
  if useMemo s.st h then
    match s.memo[(h, c)]? with
    | some r => some (r, s)
    | none =>
      match descend s with
      | none => none
      | some (r, s) => some (r, s.record h c r)
  else descend s

mutual

/-- `enter`: the cutoff on a child (before the call), else the walk. -/
def instRevEnter (useMemo : MemoPolicy) (args : Array Handle) (n k : Nat) (c : Handle) (d : Nat)
    (s : WS) : Option (Handle × WS) :=
  if lbrCut s.st c d then some (c, s) else instRevGo useMemo args n k c d s
termination_by (k, c, 1)

/-- The walk on a node past the cutoff. -/
def instRevGo (useMemo : MemoPolicy) (args : Array Handle) (n k : Nat) (h : Handle) (d : Nat)
    (s : WS) : Option (Handle × WS) :=
  match s.st.viewE? h with
  | none => none
  | some (.bvar i) =>
    if i < d then some (h, s) else
    let j := i - d
    if hj : j < k then
      if hlt : j < n ∧ n ≤ args.size then
        let w := args[n - 1 - j]'(by omega)
        if j = 0 || lbrCut s.st w d then some (w, s)
        else
          match instRevGo useMemo args n j w d { s with memo := {} } with
          | none => none
          | some (r, s') => some (r, { s' with memo := s.memo })
      else some (h, s)
    else s.intern (.bvar (i - k))
  | some (.fvar ..) | some (.sort _) | some (.const ..) | some (.natLit _) | some (.strLit _) =>
    some (h, s)
  | some (.app f a) =>
    if hf : f < h then if ha : a < h then
      withMemo useMemo h d s fun s =>
        match instRevEnter useMemo args n k f d s with
        | none => none
        | some (f', s) =>
        match instRevEnter useMemo args n k a d s with
        | none => none
        | some (a', s) => s.intern (.app f' a')
    else none else none
  | some (.lam ty b) =>
    if ht : ty < h then if hb : b < h then
      withMemo useMemo h d s fun s =>
        match instRevEnter useMemo args n k ty d s with
        | none => none
        | some (ty', s) =>
        match (if d < satLbr then instRevEnter useMemo args n k b (d + 1) s else some (b, s)) with
        | none => none
        | some (b', s) => s.intern (.lam ty' b')
    else none else none
  | some (.forallE ty b) =>
    if ht : ty < h then if hb : b < h then
      withMemo useMemo h d s fun s =>
        match instRevEnter useMemo args n k ty d s with
        | none => none
        | some (ty', s) =>
        match (if d < satLbr then instRevEnter useMemo args n k b (d + 1) s else some (b, s)) with
        | none => none
        | some (b', s) => s.intern (.forallE ty' b')
    else none else none
  | some (.letE ty x b) =>
    if ht : ty < h then if hx : x < h then if hb : b < h then
      withMemo useMemo h d s fun s =>
        match instRevEnter useMemo args n k ty d s with
        | none => none
        | some (ty', s) =>
        match instRevEnter useMemo args n k x d s with
        | none => none
        | some (x', s) =>
        match (if d < satLbr then instRevEnter useMemo args n k b (d + 1) s else some (b, s)) with
        | none => none
        | some (b', s) => s.intern (.letE ty' x' b')
    else none else none else none
  | some (.proj sn i e) =>
    if he : e < h then
      withMemo useMemo h d s fun s =>
        match instRevEnter useMemo args n k e d s with
        | none => none
        | some (e', s) => s.intern (.proj sn i e')
    else none
termination_by (k, h, 0)

end

/-- **`Expr.instantiateRevRange` on handles**: `n` clamped to the
array, the two cutoffs (empty range, cut term), the cursor bound, then the walk under a fresh memo. -/
def instRevRangeW (useMemo : MemoPolicy) (st : Store) (e : Handle) (args : Array Handle) (s n : Nat)
    (d : Nat := 0) : Option (Handle × Store) :=
  let n := min n args.size
  if n - s = 0 then some (e, st)
  else if lbrCut st e d then some (e, st)
  else if d < satLbr then
    match instRevGo useMemo args n (n - s) e d { st := st } with
    | some (r, w) => some (r, w.st)
    | none => none
  else none

/-- `Expr.instantiateRev` on handles: the whole array. -/
@[inline] def instRevW (useMemo : MemoPolicy) (st : Store) (e : Handle) (args : Array Handle)
    (d : Nat := 0) : Option (Handle × Store) :=
  instRevRangeW useMemo st e args 0 args.size d

end ConLecheX86.Model
