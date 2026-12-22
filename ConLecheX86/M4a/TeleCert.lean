module

public import ConLecheX86.M4a.NatPins

@[expose] public section

namespace ConLecheX86.Model.StrGate

open ConLeche ConLecheX86.Model.NatPins

/-- The three flags of the literal clauses of `Expr.constsResolve` (`litFlagsH`). -/
abbrev LitFl := Bool × Bool × Bool

/-- **A certificate statement**: the types of its binders (binder `i` is `fvar i`), the depth at which it is checked,
its conclusion. -/
structure CStmt where
  tys : List Expr
  d : Nat
  concl : Expr

abbrev Sb := Option (Handle × Handle)

structure GateFld where
  prf : NatOpPinSet → List Expr
  tps : NatOpPinSet → List (Name × Expr)
  pin : NatOpPinSet → Expr

variable (C : CoreI)

/-- The substitution applied to a term's handle. -/
def sbH (s : Sb) (e : Handle) : WM C.CS Handle :=
  match s with
  | none => pure e
  | some cv => C.liftStore (fun st => substConst0H cv.1 cv.2 st e)

/-- **A term of a statement**: interned, then substituted. -/
def stH (s : Sb) (E : Expr) : WM C.CS Handle := do
  let h ← exprH C E
  sbH C s h

/-- Every binder type resolves, each substituted and tested in turn. -/
def tysGuardH (V : EnvV) (fl : LitFl) (s : Sb) : List Expr → WM C.CS Bool
  | [] => pure true
  | T :: Ts => do
    let h ← stH C s T
    if ← NatPins.constsResolveH C V fl h then tysGuardH V fl s Ts else pure false

/-- **The guards of one certificate** (`teleCertGuard`): the proof's four, then the binder types and the conclusion
resolve. -/
def teleGuardH (V : EnvV) (fl : LitFl) (s : Sb) (q : CStmt) (p : Handle) : WM C.CS Bool := do
  if ← termGuardH C V fl p then
    if ← tysGuardH C V fl s q.tys then
      let h ← stH C s q.concl
      NatPins.constsResolveH C V fl h
    else pure false
  else pure false

def teleAppliedH (s : Sb) : Nat → List Expr → Handle → WM C.CS Handle
  | _, [], a => pure a
  | i, T :: Ts, a => do
    let h ← stH C s T
    let x ← C.liftStore (fun st => st.mkFVar i h)
    let a' ← C.liftStore (fun st => st.mkApp a x)
    teleAppliedH s (i + 1) Ts a'

/-- **The check of one certificate** (one step of `checkTeleCerts` after its guard): the type of the applied proof
against the conclusion. -/
def teleCheckH (V : EnvV) (s : Sb) (q : CStmt) (p : Handle) : WM C.CS Bool := do
  let a ← teleAppliedH C s 0 q.tys p
  let tp ← C.infer V q.d a
  let h ← stH C s q.concl
  C.defeq V q.d tp h

/-- The guards of the certificates, over the common part of the statements and the proofs. -/
def teleGuardsH (V : EnvV) (fl : LitFl) (s : Sb) : List CStmt → List Handle → WM C.CS Bool
  | q :: qs, p :: ps => do
    if ← teleGuardH C V fl s q p then teleGuardsH V fl s qs ps else pure false
  | [], _ => pure true
  | _ :: _, [] => pure true

/-- The checks of the certificates, in order; the two lists must end together. -/
def teleChecksH (V : EnvV) (s : Sb) : List CStmt → List Handle → WM C.CS Bool
  | [], [] => pure true
  | q :: qs, p :: ps => do
    if ← teleCheckH C V s q p then teleChecksH V s qs ps else pure false
  | [], _ :: _ => pure false
  | _ :: _, [] => pure false

def pinGuardH (V : EnvV) (fl : LitFl) : Option (Handle × Handle) → WM C.CS Bool
  | none => pure true
  | some up => termGuardH C V fl up.2

def pinCheckH (V : EnvV) : Option (Handle × Handle) → WM C.CS Bool
  | none => pure true
  | some up => C.defeq V 0 up.1 up.2

/-- **One attempt at a variant**: the certificates' guards, the type pins' and the pin's; then the type pins, the pin
(`up`: the stored value and the pin) and the certificates. -/
def gateTryH (V : EnvV) (fl : LitFl) (s : Sb) (Q : List CStmt) (up : Option (Handle × Handle))
    (tps : List (Handle × Handle)) (ps : List Handle) : WM C.CS Bool := do
  if ← teleGuardsH C V fl s Q ps then
    if ← typePinsGuardH C V fl tps then
      if ← pinGuardH C V fl up then
        if ← checkTypePinsH C V tps then
          if ← pinCheckH C V up then teleChecksH C V s Q ps else pure false
        else pure false
      else pure false
    else pure false
  else pure false

def upH (f : GateFld) (ps : NatOpPinSet) : Option Handle → WM C.CS (Option (Handle × Handle))
  | none => pure none
  | some u => do
    let h ← exprH C (f.pin ps)
    pure (some (u, h))

/-- The proofs with the substitution applied, one walk for all of them. -/
def prfSbH (s : Sb) (ps : List Handle) : WM C.CS (List Handle) :=
  match s with
  | none => pure ps
  | some cv => C.liftStore (substConstAllListH cv.1 cv.2 ps)

def gateLoopH (V : EnvV) (fl : LitFl) (s : Sb) (Q : List CStmt) (u : Option Handle) (f : GateFld)
    (inl : Handle × Handle) : Nat → Pins.PinSt → List NatOpPinSet → WM C.CS Pins.PinSt
  | k, pst, [] => do
    let rp ← pnVariantW C inl k pst
    match rp with
    | (none, _) => exitW .decline
    | (some _, _) => exitW .exhausted
  | k, pst, ps :: rest => do
    let rp ← pnVariantW C inl k pst
    match rp with
    | (none, _) => exitW .decline
    | (some _, pst₁) =>
    let up ← upH C f ps u
    let tps ← typePinsInternH C (f.tps ps)
    let hs ← C.liftStore (internExprsT (f.prf ps))
    let sps ← prfSbH C s hs
    if ← gateTryH C V fl s Q up tps sps then pure pst₁
    else gateLoopH V fl s Q u f inl (k + 1) pst₁ rest

end ConLecheX86.Model.StrGate
