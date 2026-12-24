module

public import ConLecheX86.M3a.Abstract
public import ConLecheX86.M3a.RedBase

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

/-- The number `i` of a variable is its depth, at a depth without names. -/
def farNum (i : Nat) : Bool := decide (65536 ≤ i ∧ i < 2 ^ 29)

/-- The part `x` holds no variable of the nest `vs`: no variable at all, or it is older than every one of them. -/
def clCut (d : Nat) (vs : List Handle) (st : Store) (x : Handle) : Bool :=
  fvCut st x || (decide (d + vs.length ≤ 65536) && vs.all (fun v => decide (x < v)))

mutual

/-- The walk's entry: a part that is cut is left as it is. -/
def clEnter (d : Nat) (vs : List Handle) (x : Handle) (c : Nat) (st : Store) : Option (Handle × Store) :=
  if clCut d vs st x then some (x, st) else clGo d vs x c st
termination_by (x, 1)

/-- The walk on a node that is not cut, `c` binders passed. -/
def clGo (d : Nat) (vs : List Handle) (h : Handle) (c : Nat) (st : Store) : Option (Handle × Store) :=
  match st.viewE? h with
  | none => none
  | some (.fvar i _) =>
    if farNum i then
      if d ≤ i ∧ i < d + vs.length then st.internE (.bvar (c + (d + vs.length - 1 - i))) else some (h, st)
    else match vs.idxOf? h with
    | some i => st.internE (.bvar (c + (vs.length - 1 - i)))
    | none => some (h, st)
  | some (.bvar _) | some (.sort _) | some (.const ..) | some (.natLit _) | some (.strLit _) =>
    some (h, st)
  | some (.app f a) =>
    if hf : f < h then if ha : a < h then
        match clEnter d vs f c st with
        | none => none
        | some (f', st) =>
        match clEnter d vs a c st with
        | none => none
        | some (a', st) => st.internE (.app f' a')
    else none else none
  | some (.lam ty b) =>
    if ht : ty < h then if hb : b < h then if c + 1 < absLim then
        match clEnter d vs ty c st with
        | none => none
        | some (ty', st) =>
        match clEnter d vs b (c + 1) st with
        | none => none
        | some (b', st) => st.internE (.lam ty' b')
    else none else none else none
  | some (.forallE ty b) =>
    if ht : ty < h then if hb : b < h then if c + 1 < absLim then
        match clEnter d vs ty c st with
        | none => none
        | some (ty', st) =>
        match clEnter d vs b (c + 1) st with
        | none => none
        | some (b', st) => st.internE (.forallE ty' b')
    else none else none else none
  | some (.letE ty x b) =>
    if ht : ty < h then if hx : x < h then if hb : b < h then if c + 1 < absLim then
        match clEnter d vs ty c st with
        | none => none
        | some (ty', st) =>
        match clEnter d vs x c st with
        | none => none
        | some (x', st) =>
        match clEnter d vs b (c + 1) st with
        | none => none
        | some (b', st) => st.internE (.letE ty' x' b')
    else none else none else none else none
  | some (.proj sn i e) =>
    if he : e < h then
        match clEnter d vs e c st with
        | none => none
        | some (e', st) => st.internE (.proj sn i e')
    else none
termination_by (h, 0)

end

/-- **`e` with the nest `vs` closed**, `c` binders passed, on the store. -/
def closeW (d : Nat) (vs : List Handle) (e : Handle) (c : Nat) (st : Store) : Option (Handle × Store) :=
  if vs.length = 0 then some (e, st) else clEnter d vs e c st

/-- **`e` with the nest `vs` closed.** -/
def closeH (d : Nat) (vs : List Handle) (e : Handle) (c : Nat := 0) : RM Handle := Red.runW (closeW d vs e c)

end ConLecheX86.Model
