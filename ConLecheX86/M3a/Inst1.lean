module

public import ConLecheX86.M3a.WalkBase

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

/-- The walk of `instantiate1` (`Expr.instantiate1P` onto handles): the header cutoff, then the node.
`v` is put in as it is (con-leche: "`v` must be closed ... it is not shifted"). -/
def inst1Go (v : Handle) (h : Handle) (d : Nat) (s : WS) : Option (Handle × WS) :=
  if lbrCut s.st h d then some (h, s) else
  match s.st.viewE? h with
  | none => none
  | some (.bvar i) =>
    if i = d then some (v, s)
    else if d < i then s.intern (.bvar (i - 1))
    else some (h, s)
  | some (.fvar ..) | some (.sort _) | some (.const ..) | some (.natLit _) | some (.strLit _) =>
    some (h, s)
  | some (.app f a) =>
    if hf : f < h then if ha : a < h then
      match s.memo[(h, d)]? with
      | some r => some (r, s)
      | none =>
        match inst1Go v f d s with
        | none => none
        | some (f', s) =>
        match inst1Go v a d s with
        | none => none
        | some (a', s) =>
        match s.rebuild h (.app f a) (.app f' a') with
        | none => none
        | some (r, s) => some (r, s.record h d r)
    else none else none
  | some (.lam ty b) =>
    if ht : ty < h then if hb : b < h then
      match s.memo[(h, d)]? with
      | some r => some (r, s)
      | none =>
        match inst1Go v ty d s with
        | none => none
        | some (ty', s) =>
        match inst1Go v b (d + 1) s with
        | none => none
        | some (b', s) =>
        match s.rebuild h (.lam ty b) (.lam ty' b') with
        | none => none
        | some (r, s) => some (r, s.record h d r)
    else none else none
  | some (.forallE ty b) =>
    if ht : ty < h then if hb : b < h then
      match s.memo[(h, d)]? with
      | some r => some (r, s)
      | none =>
        match inst1Go v ty d s with
        | none => none
        | some (ty', s) =>
        match inst1Go v b (d + 1) s with
        | none => none
        | some (b', s) =>
        match s.rebuild h (.forallE ty b) (.forallE ty' b') with
        | none => none
        | some (r, s) => some (r, s.record h d r)
    else none else none
  | some (.letE ty x b) =>
    if ht : ty < h then if hx : x < h then if hb : b < h then
      match s.memo[(h, d)]? with
      | some r => some (r, s)
      | none =>
        match inst1Go v ty d s with
        | none => none
        | some (ty', s) =>
        match inst1Go v x d s with
        | none => none
        | some (x', s) =>
        match inst1Go v b (d + 1) s with
        | none => none
        | some (b', s) =>
        match s.rebuild h (.letE ty x b) (.letE ty' x' b') with
        | none => none
        | some (r, s) => some (r, s.record h d r)
    else none else none else none
  | some (.proj sn i e) =>
    if he : e < h then
      match s.memo[(h, d)]? with
      | some r => some (r, s)
      | none =>
        match inst1Go v e d s with
        | none => none
        | some (e', s) =>
        match s.rebuild h (.proj sn i e) (.proj sn i e') with
        | none => none
        | some (r, s) => some (r, s.record h d r)
    else none
termination_by h

/-- `Expr.instantiate1` on handles: a fresh per-call memo; the store after the walk. -/
def inst1W (st : Store) (e v : Handle) (d : Nat := 0) : Option (Handle × Store) :=
  match inst1Go v e d { st := st } with
  | some (r, s) => some (r, s.st)
  | none => none

end ConLecheX86.Model
