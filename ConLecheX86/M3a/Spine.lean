-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M3a.InstRev
public import ConLecheX86.M3a.Inst1

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

namespace Store

/-- Decode of a list of expression handles (pointwise; `decodeLList`'s twin). -/
def decodeEList (st : Store) : List Handle → Option (List Expr)
  | [] => some []
  | h :: hs => opt2 List.cons (st.decodeE h) (decodeEList st hs)

end Store

/-- **`Expr.getAppFn` on a handle.** -/
def getAppFnS (st : Store) (h : Handle) : Option Handle :=
  match st.viewE? h with
  | none => none
  | some (.app f _) => if hf : f < h then getAppFnS st f else none
  | some _ => some h
termination_by h

/-- **`Expr.getAppArgsAccC` on a handle** (arguments prepended to `acc`, outermost last). -/
def getAppArgsAccS (st : Store) (h : Handle) (acc : List Handle) : Option (List Handle) :=
  match st.viewE? h with
  | none => none
  | some (.app f a) => if hf : f < h then getAppArgsAccS st f (a :: acc) else none
  | some _ => some acc
termination_by h

/-- **`Expr.getAppArgsC` on a handle.** -/
@[inline] def getAppArgsS (st : Store) (h : Handle) : Option (List Handle) := getAppArgsAccS st h []

/-- **The core's `iotaNumArgs` on a handle** (the spine length plus `n`, no list built). -/
def getAppNumArgsS (st : Store) (h : Handle) (n : Nat) : Option Nat :=
  match st.viewE? h with
  | none => none
  | some (.app f _) => if hf : f < h then getAppNumArgsS st f (n + 1) else none
  | some _ => some n
termination_by h

/-- **`Expr.mkAppN` on handles** (each `app` node interned, left to right). -/
def mkAppNW : Store → Handle → List Handle → Option (Handle × Store)
  | st, f, [] => some (f, st)
  | st, f, a :: as =>
    match st.mkApp f a with
    | none => none
    | some (fa, st) => mkAppNW st fa as

/-- **`Expr.headIsProj` on a handle.** -/
def headIsProjS (st : Store) (h : Handle) : Option Bool :=
  match getAppFnS st h with
  | none => none
  | some r =>
    match st.viewE? r with
    | none => none
    | some (.proj ..) => some true
    | some _ => some false

/-- **`Expr.binderPair?` on handles.** -/
def binderPairS (st : Store) (lam : Bool) (a b : Handle) : Option (Handle × Handle × Handle × Handle) :=
  match lam, st.viewE? a, st.viewE? b with
  | true, some (.lam t₁ b₁), some (.lam t₂ b₂) => some (t₁, b₁, t₂, b₂)
  | false, some (.forallE t₁ b₁), some (.forallE t₂ b₂) => some (t₁, b₁, t₂, b₂)
  | _, _, _ => none

/-- **`Expr.peelPis` on a handle.** -/
def peelPisSt (st : Store) : Nat → Handle → Option Handle
  | 0, h => some h
  | k + 1, h =>
    match st.viewE? h with
    | some (.forallE _ b) => peelPisSt st k b
    | _ => none

/-- **`Expr.isEagerReduce` on a handle**, `er` the handle of the name `eagerReduce`. -/
def isEagerReduceS (st : Store) (er : Handle) (h : Handle) : Bool :=
  match st.viewE? h with
  | some (.app g _) =>
    match st.viewE? g with
    | some (.app c _) =>
      match st.viewE? c with
      | some (.const n _) => n == er
      | _ => false
    | _ => false
  | _ => false

/-- **`Expr.fvarLeaves` on a handle**: the `(index, annotation)` pairs of the `fvar` leaves, in
con-leche's tree order (annotations entered); the header's `fv` bit skips an fvar-free node. No seen
set (con-leche's `fvarLeavesC` drops repeats; the guard below reads membership only, so repeats are
value-neutral). -/
def fvarLeavesS (st : Store) (h : Handle) : Option (List (Nat × Handle)) :=
  if !st.hasFV h then some [] else
  match st.viewE? h with
  | none => none
  | some (.fvar idx ty) =>
    if ht : ty < h then (fvarLeavesS st ty).map ((idx, ty) :: ·) else none
  | some (.app f a) =>
    if hf : f < h then if ha : a < h then
      opt2 (· ++ ·) (fvarLeavesS st f) (fvarLeavesS st a)
    else none else none
  | some (.lam ty b) | some (.forallE ty b) =>
    if ht : ty < h then if hb : b < h then
      opt2 (· ++ ·) (fvarLeavesS st ty) (fvarLeavesS st b)
    else none else none
  | some (.letE ty v b) =>
    if ht : ty < h then if hv : v < h then if hb : b < h then
      opt3 (fun x y z => x ++ y ++ z) (fvarLeavesS st ty) (fvarLeavesS st v) (fvarLeavesS st b)
    else none else none else none
  | some (.proj _ _ e) => if he : e < h then fvarLeavesS st e else none
  | some _ => some []
termination_by h

/-- **con-leche's `Expr.leafGuard fab base` on handles**: an fvar-free `fab` passes (header bit);
else every leaf of `fab` is a leaf of `base` (pairs compared by index and HANDLE: L-HC). -/
def leafGuardS (st : Store) (fab base : Handle) : Option Bool :=
  if !st.hasFV fab then some true else
  match fvarLeavesS st base, fvarLeavesS st fab with
  | some bl, some fl => some (fl.all fun l => bl.contains l)
  | _, _ => none

/-- con-leche's `instSpineChainC` on handles: `inst1W` at cursors `t, t - 1, …`. -/
def instSpineChainW : Store → List Handle → Nat → Handle → Option (Handle × Store)
  | st, [], _, e => some (e, st)
  | st, a :: as, t, e =>
    match inst1W st e a t with
    | none => none
    | some (e', st) => instSpineChainW st as (t - 1) e'

/-- **con-leche's `Expr.instSpineC` on handles.** -/
def instSpineW (useMemo : MemoPolicy) (st : Store) (args : List Handle) (t : Nat) (e : Handle) :
    Option (Handle × Store) :=
  if args.length = t + 1 then instRevW useMemo st e args.toArray 0
  else instSpineChainW st args t e

/-- con-leche's `instantiateListC e acc 0` on handles: the bulk walk on the reversed accumulator. -/
@[inline] def instListAccW (useMemo : MemoPolicy) (st : Store) (e : Handle) (acc : List Handle) :
    Option (Handle × Store) :=
  instRevW useMemo st e acc.reverse.toArray 0

/-- **con-leche's `Expr.piResidualAcc` on handles.** -/
def piResidualAccW (useMemo : MemoPolicy) :
    Store → List Handle → Handle → List Handle → Option (Option Handle × Store)
  | st, acc, e, [] =>
    match instListAccW useMemo st e acc with
    | none => none
    | some (r, st) => some (some r, st)
  | st, acc, e, a :: as =>
    match st.viewE? e with
    | none => none
    | some (.forallE _ b) => piResidualAccW useMemo st (a :: acc) b as
    | some (.bvar _) =>
      match acc with
      | [] => some (none, st)
      | _ :: _ =>
        match instListAccW useMemo st e acc with
        | none => none
        | some (e', st) => piResidualAccW useMemo st [] e' (a :: as)
    | some _ => some (none, st)
termination_by _ acc _ as => (as.length, acc.length)
decreasing_by
  all_goals first
    | (apply Prod.Lex.right; simp +arith +decide)
    | (apply Prod.Lex.left; simp +arith +decide)

/-- **con-leche's `Expr.piResidual` on handles.** -/
@[inline] def piResidualW (useMemo : MemoPolicy) (st : Store) (e : Handle) (args : List Handle) :
    Option (Option Handle × Store) :=
  piResidualAccW useMemo st [] e args

end ConLecheX86.Model
