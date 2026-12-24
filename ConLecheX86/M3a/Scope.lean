module

public import ConLecheX86.M1.Store

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

/-- The short-circuit `&&` of two walk answers (the second is not run on `some false` / `none`). -/
@[inline] def andO (a : Option Bool) (b : Unit → Option Bool) : Option Bool :=
  match a with
  | some true => b ()
  | r => r

/-- **`Expr.hasFvar` on a handle**: the header's `fv` bit. -/
@[inline] def hasFvarS (st : Store) (h : Handle) : Bool := st.hasFV h

/-- **`Expr.looseBVarsBounded k` on a handle**: the exact header range, else a walk. -/
def looseBVarsBoundedS (st : Store) (k : Nat) (h : Handle) : Option Bool :=
  if st.lbr h < satLbr then some (decide (st.lbr h ≤ k)) else
  match st.viewE? h with
  | none => none
  | some (.bvar i) => some (decide (i < k))
  | some (.fvar ..) | some (.sort _) | some (.const ..) | some (.natLit _) | some (.strLit _) =>
    some true
  | some (.app f a) =>
    if hf : f < h then if ha : a < h then
      andO (looseBVarsBoundedS st k f) fun _ => looseBVarsBoundedS st k a
    else none else none
  | some (.lam ty b) | some (.forallE ty b) =>
    if ht : ty < h then if hb : b < h then
      andO (looseBVarsBoundedS st k ty) fun _ => looseBVarsBoundedS st (k + 1) b
    else none else none
  | some (.letE ty v b) =>
    if ht : ty < h then if hv : v < h then if hb : b < h then
      andO (looseBVarsBoundedS st k ty) fun _ =>
      andO (looseBVarsBoundedS st k v) fun _ => looseBVarsBoundedS st (k + 1) b
    else none else none else none
  | some (.proj _ _ e) =>
    if he : e < h then looseBVarsBoundedS st k e else none
termination_by h

/-- **con-leche's `Expr.wscopedBC d` on a handle** (the scope test: every `fvar idx` met at cursor `d`
has `idx < d`, and its annotation is scoped at `idx`). A named variable (a number from `2 ^ 29` on) is taken as open: that it is, is known where the test is asked. -/
def wscopedBW (st : Store) (d : Nat) (h : Handle) : Option Bool :=
  if !st.hasFV h then some true else
  match st.viewE? h with
  | none => none
  | some (.bvar _) | some (.sort _) | some (.const ..) | some (.natLit _) | some (.strLit _) =>
    some true
  | some (.fvar idx ty) =>
    if ht : ty < h then
      if 2 ^ 29 ≤ idx then some true
      else if idx < d then wscopedBW st idx ty else some false
    else none
  | some (.app f a) =>
    if hf : f < h then if ha : a < h then
      andO (wscopedBW st d f) fun _ => wscopedBW st d a
    else none else none
  | some (.lam ty b) | some (.forallE ty b) =>
    if ht : ty < h then if hb : b < h then
      andO (wscopedBW st d ty) fun _ => wscopedBW st d b
    else none else none
  | some (.letE ty v b) =>
    if ht : ty < h then if hv : v < h then if hb : b < h then
      andO (wscopedBW st d ty) fun _ =>
      andO (wscopedBW st d v) fun _ => wscopedBW st d b
    else none else none else none
  | some (.proj _ _ e) =>
    if he : e < h then wscopedBW st d e else none
termination_by h

end ConLecheX86.Model
