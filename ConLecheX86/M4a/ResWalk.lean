module

public import ConLecheX86.M4a.Env
public import ConLecheX86.M1.Store

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

/-- A visited set of handles (expression, level and level-list handles share one handle space). -/
abbrev HSet := Std.HashSet Handle

/-- A visited set of (handle, depth) pairs (the saturated part of the closedness walk). -/
abbrev PSet := Std.HashSet (Handle × Nat)

/-- Sequencing of two parts of an all-walk: go on with the state on `true`; a `false` or a give-up is the
result. -/
@[inline] def seqW {σ : Type} (r : Option (Bool × σ)) (k : σ → Option (Bool × σ)) : Option (Bool × σ) :=
  match r with
  | some (true, s) => k s
  | some (false, s) => some (false, s)
  | none => none

/-! ## 3. Constants resolve, and the R bit -/

/-- The flag of a literal node over bytes, by its word 1: of a string literal, or of a byte array literal. -/
@[inline] def litFlagAt (fl : Bool × Bool) (w : Nat) : Bool := if w < byteMark then fl.1 else fl.2

/-- `Expr.constsResolve env` on an EXPRESSION handle, at the view `V` and the literal flags (`litNat` =
`natLitStored env`, `litStr` = `(strLitStored env, byteLitStored env)`): the visited set, then the node. A `const` asks the view
for its name; a `proj` asks for its STRUCTURE name and walks its subject (con-leche:
`(env.find? s).isSome && e.constsResolve env`); an `fvar` walks its type; a literal is its flag. Every node
whose answer is `true` enters the visited set (leaves included: that is the R bit `resMarkH` writes). `base` is
a READ-ONLY set of handles already known to resolve (the R bits at a boundary view): it is never written, so
the walk never copies it. -/
def crGo (st : Store) (V : EnvV) (litNat : Bool) (litStr : Bool × Bool) (base : HSet) (h : Handle) (vis : HSet) :
    Option (Bool × HSet) :=
  if base.contains h || vis.contains h then some (true, vis)
  else
    match st.viewE? h with
    | some (.bvar _) => some (true, vis.insert h)
    | some (.sort _) => some (true, vis.insert h)
    | some (.natLit _) => if litNat then some (true, vis.insert h) else some (false, vis)
    | some (.strLit w) => if litFlagAt litStr w then some (true, vis.insert h) else some (false, vis)
    | some (.const n _) =>
      if (V.findV st n).isSome then some (true, vis.insert h) else some (false, vis)
    | some (.fvar _ ty) =>
      if _hty : ty < h then seqW (crGo st V litNat litStr base ty vis) fun vis => some (true, vis.insert h)
      else none
    | some (.app f a) =>
      if _hf : f < h then if _ha : a < h then
        seqW (crGo st V litNat litStr base f vis) fun vis =>
        seqW (crGo st V litNat litStr base a vis) fun vis => some (true, vis.insert h)
      else none else none
    | some (.lam ty b) =>
      if _hty : ty < h then if _hb : b < h then
        seqW (crGo st V litNat litStr base ty vis) fun vis =>
        seqW (crGo st V litNat litStr base b vis) fun vis => some (true, vis.insert h)
      else none else none
    | some (.forallE ty b) =>
      if _hty : ty < h then if _hb : b < h then
        seqW (crGo st V litNat litStr base ty vis) fun vis =>
        seqW (crGo st V litNat litStr base b vis) fun vis => some (true, vis.insert h)
      else none else none
    | some (.letE ty v b) =>
      if _hty : ty < h then if _hv : v < h then if _hb : b < h then
        seqW (crGo st V litNat litStr base ty vis) fun vis =>
        seqW (crGo st V litNat litStr base v vis) fun vis =>
        seqW (crGo st V litNat litStr base b vis) fun vis => some (true, vis.insert h)
      else none else none else none
    | some (.proj sn _ e) =>
      if (V.findV st sn).isSome then
        if _he : e < h then seqW (crGo st V litNat litStr base e vis) fun vis => some (true, vis.insert h)
        else none
      else some (false, vis)
    | none => none
termination_by h

/-- The read-only set of handles known to resolve: the R bits at a boundary view (they mean "resolves in the
prefix environment", which is the view's environment exactly when the overlay is empty), else empty. -/
def crBase (st : Store) (V : EnvV) : HSet := if V.ovl.isEmpty then st.res else {}

/-- **`constsResolve`** of the decoded term in the view's environment. At a boundary view a node whose R bit
is set answers `true` at once (the fast path; at the root it is the whole walk). `none` only at a node that
does not decode. -/
def constsResolveH (st : Store) (V : EnvV) (litNat : Bool) (litStr : Bool × Bool) (h : Handle) : Option Bool :=
  (crGo st V litNat litStr (crBase st V) h {}).map (·.1)

def resMarkH (st : Store) (V : EnvV) (litNat : Bool) (litStr : Bool × Bool) (h : Handle) : Option (Bool × Store) :=
  if V.ovl.isEmpty then
    let r := st.res
    let st0 : Store := { st with res := {} }
    (crGo st0 V litNat litStr {} h r).map fun p => (p.1, { st0 with res := p.2 })
  else (constsResolveH st V litNat litStr h).map fun b => (b, st)

end ConLecheX86.Model
