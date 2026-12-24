module

public import ConLecheX86.M3a.InstRev

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

/-- `Level.subst.go` on handles: the level handle paired with the name handle `n`, if any. -/
def lpLookupS : List Handle → List Handle → Handle → Option Handle
  | k :: ks, u :: us, n => if k == n then some u else lpLookupS ks us n
  | _, _, _ => none

/-- **`Level.subst ks us` on a level handle** (gives up only when a view fails or the store is full). -/
def substLW (st : Store) (ks us : List Handle) (h : Handle) : Option (Handle × Store) :=
  if !st.hasLP h then some (h, st) else
  match st.viewL? h with
  | none => none
  | some .zero => some (h, st)
  | some (.succ u) =>
    if hu : u < h then
      match substLW st ks us u with
      | none => none
      | some (u', st) => st.mkLSucc u'
    else none
  | some (.max u v) =>
    if hu : u < h then if hv : v < h then
      match substLW st ks us u with
      | none => none
      | some (u', st) =>
      match substLW st ks us v with
      | none => none
      | some (v', st) => st.mkLMax u' v'
    else none else none
  | some (.imax u v) =>
    if hu : u < h then if hv : v < h then
      match substLW st ks us u with
      | none => none
      | some (u', st) =>
      match substLW st ks us v with
      | none => none
      | some (v', st) => st.mkLIMax u' v'
    else none else none
  | some (.param n) => some ((lpLookupS ks us n).getD h, st)
termination_by h

/-- `List.map (Level.subst ks us)` on a list of level handles (con-leche's `substLevelTreesM`). -/
def substLsW (ks us : List Handle) : Store → List Handle → Option (List Handle × Store)
  | st, [] => some ([], st)
  | st, v :: vs =>
    match substLW st ks us v with
    | none => none
    | some (v', st) =>
    match substLsW ks us st vs with
    | none => none
    | some (vs', st) => some (v' :: vs', st)

/-- The level-list NODE `ush`: the header cutoff, else the mapped list, interned. -/
def substLsNodeW (st : Store) (ks us : List Handle) (ush : Handle) : Option (Handle × Store) :=
  if !st.hasLP ush then some (ush, st) else
  match st.viewLs? ush with
  | none => none
  | some hs =>
    match substLsW ks us st hs with
    | none => none
    | some (hs', st) => st.internLs hs'

mutual

/-- `enterLPP` on handles: the cutoff on a child (before the call), else the walk. -/
def instLPEnter (useMemo : MemoPolicy) (ks us : List Handle) (c : Handle) (s : WS) :
    Option (Handle × WS) :=
  if !s.st.hasLP c then some (c, s) else instLPGo useMemo ks us c s
termination_by (c, 1)

/-- `instLevelParamsXP` on handles: the walk on a node past the cutoff. -/
def instLPGo (useMemo : MemoPolicy) (ks us : List Handle) (h : Handle) (s : WS) :
    Option (Handle × WS) :=
  match s.st.viewE? h with
  | none => none
  | some (.bvar _) | some (.natLit _) | some (.strLit _) => some (h, s)
  | some (.sort u) =>
    withMemo useMemo h 0 s fun s =>
      match substLW s.st ks us u with
      | none => none
      | some (u', st) => ({ s with st := st } : WS).intern (.sort u')
  | some (.const n vs) =>
    withMemo useMemo h 0 s fun s =>
      match substLsNodeW s.st ks us vs with
      | none => none
      | some (vs', st) => ({ s with st := st } : WS).intern (.const n vs')
  | some (.fvar idx ty) =>
    if ht : ty < h then
      if idx < 2 ^ 29 then
        withMemo useMemo h 0 s fun s =>
          match instLPEnter useMemo ks us ty s with
          | none => none
          | some (ty', s) => s.intern (.fvar idx ty')
      else none
    else none
  | some (.app f a) =>
    if hf : f < h then if ha : a < h then
      withMemo useMemo h 0 s fun s =>
        match instLPEnter useMemo ks us f s with
        | none => none
        | some (f', s) =>
        match instLPEnter useMemo ks us a s with
        | none => none
        | some (a', s) => s.intern (.app f' a')
    else none else none
  | some (.lam ty b) =>
    if ht : ty < h then if hb : b < h then
      withMemo useMemo h 0 s fun s =>
        match instLPEnter useMemo ks us ty s with
        | none => none
        | some (ty', s) =>
        match instLPEnter useMemo ks us b s with
        | none => none
        | some (b', s) => s.intern (.lam ty' b')
    else none else none
  | some (.forallE ty b) =>
    if ht : ty < h then if hb : b < h then
      withMemo useMemo h 0 s fun s =>
        match instLPEnter useMemo ks us ty s with
        | none => none
        | some (ty', s) =>
        match instLPEnter useMemo ks us b s with
        | none => none
        | some (b', s) => s.intern (.forallE ty' b')
    else none else none
  | some (.letE ty x b) =>
    if ht : ty < h then if hx : x < h then if hb : b < h then
      withMemo useMemo h 0 s fun s =>
        match instLPEnter useMemo ks us ty s with
        | none => none
        | some (ty', s) =>
        match instLPEnter useMemo ks us x s with
        | none => none
        | some (x', s) =>
        match instLPEnter useMemo ks us b s with
        | none => none
        | some (b', s) => s.intern (.letE ty' x' b')
    else none else none else none
  | some (.proj sn i e) =>
    if he : e < h then
      withMemo useMemo h 0 s fun s =>
        match instLPEnter useMemo ks us e s with
        | none => none
        | some (e', s) => s.intern (.proj sn i e')
    else none
termination_by (h, 0)

end

/-- **`Expr.instLevelParams` on handles**: the cutoff on the
header's `hasLP`, then the walk under a fresh memo. `ks` are NAME handles, `us` LEVEL handles. -/
def instLPW (useMemo : MemoPolicy) (st : Store) (ks us : List Handle) (e : Handle) :
    Option (Handle × Store) :=
  if !st.hasLP e then some (e, st) else
  match instLPGo useMemo ks us e { st := st } with
  | some (r, w) => some (r, w.st)
  | none => none

end ConLecheX86.Model
