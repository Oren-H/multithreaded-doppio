-- Follows con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE) in part.
module

public import ConLecheX86.M4a.Core
public import ConLecheX86.M4a.Kind
public import ConLecheX86.M4a.Names
public import ConLeche.Kernel.CheckDecl
public import ConLecheX86.M6.Pins

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

/-- **The declaration level's state.** -/
structure DS (C : CoreI) where
  /-- the core's state -/
  core : C.CS
  /-- the environment table: every installed constant (the prefix environment) -/
  env : EnvT
  /-- the well-known name handles (interned at entry; read only) -/
  wk : Wk
  /-- the Nat.div/mod pin variants (con-leche's `pins`: the view `pinsOfBuf` of the pin buffer; read only) -/
  pins : List NatOpPinSet
  pst : Pins.PinSt
  /-- the two inline handles `pn_variant` builds with: the anonymous name and the zero level (`bi_init`) -/
  inl : Handle × Handle
  /-- the arena up to where the declarations' nodes have been gone over (`names_pass`): the last root reached, at first the arena's first node -/
  cur : Handle := 2

/-- The arms' monad. -/
abbrev AM (C : CoreI) := WM (DS C)

/-- **The cold checks**, as functions on handles. -/
structure ColdI (C : CoreI) where
  /-- `e.looseBVarsBounded 0` (`none`: give up) -/
  closedH : Store → Handle → Option Bool
  /-- `e.hasFvar` -/
  hasFvarH : Store → Handle → Bool
  /-- `e.allLevelParamsDefined ps` -/
  allLPDefinedH : Store → List Handle → Handle → Option Bool
  /-- `Name.nodup ps` -/
  nodupH : List Handle → Bool
  /-- `resolves env e` (con-leche's `constsResolve`, `Char.ofNat` asked at a string literal) at a view, with the
  literal flags (nat, (str, byte array)) -/
  constsResolveH : Store → EnvV → Bool → Bool × Bool → Handle → Option Bool
  /-- the exit class of `unresolvedConstsErrorL strOk where e` (decline or reject) -/
  unresolvedH : Store → Wk → Bool → Handle → Option Exit
  /-- `litShapeOk (.axiomInfo cv)` -/
  litShapeOkH : Store → Wk → CValH → Option Bool
  /-- `stdAxiomOk env cv` -/
  stdAxiomOkH : Store → Wk → EnvV → CValH → Option Bool
  /-- `trustCompilerOk env cv` -/
  trustCompilerOkH : Store → Wk → EnvV → CValH → Option Bool
  /-- `ofReduceAxOk env cv` -/
  ofReduceAxOkH : Store → Wk → EnvV → CValH → Option Bool
  /-- `quotPinHit k cv` -/
  quotPinHitH : Store → QuotKind → CValH → Option Bool
  /-- `quotPredsOk env.find? k` -/
  quotPredsOkH : Store → Wk → EnvV → QuotKind → Option Bool
  /-- `quotFormOk env.find? k cv` -/
  quotFormOkH : Store → Wk → EnvV → QuotKind → CValH → Option Bool
  quotAtH : Store → QuotKind → CValH → Option (CInfoH × Store)
  natOpArmH : Wk → EnvV → CInfoH → WM C.CS Unit
  byteOpArmH : Wk → EnvV → CInfoH → WM C.CS Unit
  divModPinH : List NatOpPinSet → Pins.PinSt → Handle × Handle → Wk → EnvV → CInfoH → WM C.CS Pins.PinSt
  /-- `checkOfListGate ops pins env env2 c` (`c` one of `ofListGateNames`), on the machine's pin state as
  `divModPinH` -/
  ofListGateH : List NatOpPinSet → Pins.PinSt → Handle × Handle → Wk → EnvV → CInfoH → WM C.CS Pins.PinSt
  /-- `checkReducePin ops env env2 c value` -/
  reducePinH : Wk → EnvV → CInfoH → Handle → WM C.CS Unit
  basisNamesOkH : Store → DeclH → Option Bool
  /-- `strGateBefore ops pins env d` (the UTF-8 certificates, where `d` stores `String`), on the machine's pin
  state as `divModPinH` -/
  strGateBeforeH : List NatOpPinSet → Pins.PinSt → Handle × Handle → Wk → EnvV → DeclH → WM C.CS Pins.PinSt
  strGateAfterH : Store → EnvV → DeclH → Option Exit

namespace Arms

variable (C : CoreI) (K : ColdI C)

/-- The store of a state. -/
@[reducible] def DS.st {C : CoreI} (σ : DS C) : Store := C.store σ.core

/-- A core call inside the arms' monad. -/
def liftC {α : Type} (m : WM C.CS α) : AM C α := fun σ =>
  match m σ.core with
  | .ok (a, c') => .ok (a, { σ with core := c' })
  | .error e => .error e

/-- A core call that also gives the next pin state (the Nat.div/mod pin): both written back. -/
def pinC (m : WM C.CS Pins.PinSt) : AM C Unit := fun σ =>
  match m σ.core with
  | .ok (p, c') => .ok ((), { σ with core := c', pst := p })
  | .error e => .error e

/-- **`constsResolve` with its error class at a view** (`unresolvedConstsErrorL (strLitStored env)`), on
the core's state. -/
def resolveAt (V : EnvV) (h : Handle) : WM C.CS Unit := fun c =>
  let st := C.store c
  let ln := natLitH st V V.wk
  let ls := litFlagsH st V V.wk
  match K.constsResolveH st V ln ls h with
  | some true => .ok ((), c)
  | some false => .error ((K.unresolvedH st V.wk ls.1 h).getD .exhausted)
  | none => .error .exhausted

def checkConstantValAt (V : EnvV) (cv : CValH) (allowOp allowReduce allowSorry : Bool) :
    WM C.CS Unit := fun c =>
  let st := C.store c
  let wk := V.wk
  if (V.findV st cv.name).isSome then .error .reject else
  if natOpNameH wk cv.name && !allowOp then .error .reject else
  if reduceOpNamesH wk cv.name && !allowReduce then .error .reject else
  if sorryAxNameAtH wk cv.name && !allowSorry then .error .reject else
  match K.litShapeOkH st wk cv with
  | none => .error .exhausted
  | some false => .error .decline
  | some true =>
  if !K.nodupH cv.lps then .error .reject else
  match K.closedH st cv.type with
  | none => .error .exhausted
  | some false => .error .reject
  | some true =>
  if K.hasFvarH st cv.type then .error .reject else
  match K.allLPDefinedH st cv.lps cv.type with
  | none => .error .exhausted
  | some false => .error .reject
  | some true =>
  match resolveAt C K V cv.type c with
  | .error e => .error e
  | .ok ((), c1) =>
  match C.infer V 0 cv.type c1 with
  | .error e => .error e
  | .ok (ty, c2) =>
  match C.ensureSort V 0 ty c2 with
  | .error e => .error e
  | .ok (_, c3) => .ok ((), c3)

/-- The boundary view of the declaration level's state: the table, no overlay, the well-known names. -/
@[reducible] def view {C : CoreI} (σ : DS C) : EnvV := EnvV.ofT σ.env σ.wk

/-- **`checkConstantVal` at the boundary view.** -/
def checkConstantValM (cv : CValH) (allowOp allowReduce allowSorry : Bool) : AM C Unit := fun σ =>
  liftC C (checkConstantValAt C K (view σ) cv allowOp allowReduce allowSorry) σ

/-- **The value checks** shared by `checkDefnVal`, `checkThmVal` (after its proposition test) and
`checkOpaqueVal`: closed, no free variable, level parameters declared, constants
resolve, the inferred type defeq the declared type (`.invalid` on `false`). -/
def valueM (cv : CValH) (value : Handle) : AM C Unit := fun σ =>
  let st := C.store σ.core
  let V := EnvV.ofT σ.env σ.wk
  match K.closedH st value with
  | none => .error .exhausted
  | some false => .error .reject
  | some true =>
  if K.hasFvarH st value then .error .reject else
  match K.allLPDefinedH st cv.lps value with
  | none => .error .exhausted
  | some false => .error .reject
  | some true =>
  match resolveAt C K V value σ.core with
  | .error e => .error e
  | .ok ((), c1) =>
  let σ1 := { σ with core := c1 }
  match C.infer V 0 value σ1.core with
  | .error e => .error e
  | .ok (vt, c2) =>
  match C.defeq V 0 vt cv.type c2 with
  | .error e => .error e
  | .ok (false, _) => .error .reject
  | .ok (true, c3) => .ok ((), { σ1 with core := c3 })

/-- **A theorem's type is a proposition** (`checkThmVal`'s first three lines): infer the type of the
type, `ensureSort`, `Level.isEquiv u .zero` (`false` = `.invalid`; `none`, a comparison without a verdict, declines).
The zero level is interned (M1's `mkLZero`). -/
def propM (cv : CValH) : AM C Unit := fun σ =>
  let V := EnvV.ofT σ.env σ.wk
  match C.infer V 0 cv.type σ.core with
  | .error e => .error e
  | .ok (ty, c1) =>
  match C.ensureSort V 0 ty c1 with
  | .error e => .error e
  | .ok (u, c2) =>
  match (C.store c2).mkLZero with
  | none => .error .exhausted
  | some (z, st3) =>
  match C.isEquivL u z (C.withStore c2 st3) with
  | .error e => .error e
  | .ok (none, _) => .error .decline
  | .ok (some false, _) => .error .reject
  | .ok (some true, c4) => .ok ((), { σ with core := c4 })

def installH (c : CInfoH) : AM C Unit := fun σ =>
  let r := σ.env.pushConst (C.store σ.core) c
  let st1 := r.1
  let E1 := r.2
  let st2 :=
    if litNameH σ.wk c.cv.name then
      st1.setLitRes (natLitH st1 (EnvV.ofT E1 σ.wk) σ.wk) (litFlagsH st1 (EnvV.ofT E1 σ.wk) σ.wk)
    else st1
  .ok ((), { σ with core := C.withStore σ.core st2, env := E1 })

/-- **`installBasisDecl`**: the name must be new (`.invalid`), then the install. -/
def installBasisH (c : CInfoH) : AM C Unit := fun σ =>
  if σ.env.declared (C.store σ.core) c.cv.name then .error .reject
  else installH C c σ

/-- **`checkQuotRecord`**: the slot's pin (`Quot.sound`: decline, others: reject),
the slots it needs stored, the equation's universe, then the pinned record installed. -/
def quotM (k : QuotKind) (cv : CValH) : AM C Unit := fun σ =>
  let st := C.store σ.core
  let V := EnvV.ofT σ.env σ.wk
  match K.quotPinHitH st k cv with
  | none => .error .exhausted
  | some false => .error (match k with | .sound => .decline | _ => .reject)
  | some true =>
  match K.quotPredsOkH st σ.wk V k with
  | none => .error .exhausted
  | some false => .error .reject
  | some true =>
  match K.quotFormOkH st σ.wk V k cv with
  | none => .error .exhausted
  | some false => .error .reject
  | some true =>
  match K.quotAtH st k cv with
  | none => .error .exhausted
  | some (c, st1) => installBasisH C c { σ with core := C.withStore σ.core st1 }

/-- **The `.defnDecl` arm**: `checkConstantVal` with `allowOp`, the value check,
the structural Nat operation's pin, the byte array operation's, the Nat.div/mod pin, the certificates of
`String.ofList` and `Char.ofNat`, the install. -/
def defnM (cv : CValH) (value : Handle) (hint : ReducibilityHint) : AM C Unit := fun σ =>
  match checkConstantValM C K cv true false false σ with
  | .error e => .error e
  | .ok ((), σ1) =>
  match valueM C K cv value σ1 with
  | .error e => .error e
  | .ok ((), σ2) =>
  let ci := CInfoH.defnInfo cv value hint
  let V := EnvV.ofT σ2.env σ2.wk
  match (if natOpNamesH σ2.wk cv.name then liftC C (K.natOpArmH σ2.wk V ci) σ2
         else .ok ((), σ2)) with
  | .error e => .error e
  | .ok ((), σ3) =>
  match (if byteOpNamesH σ3.wk cv.name then liftC C (K.byteOpArmH σ3.wk V ci) σ3
         else .ok ((), σ3)) with
  | .error e => .error e
  | .ok ((), σ4) =>
  match (if natDivModNamesH σ4.wk cv.name then pinC C (K.divModPinH σ4.pins σ4.pst σ4.inl σ4.wk V ci) σ4
         else .ok ((), σ4)) with
  | .error e => .error e
  | .ok ((), σ5) =>
  match (if ofListGateNamesH σ5.wk cv.name then pinC C (K.ofListGateH σ5.pins σ5.pst σ5.inl σ5.wk V ci) σ5
         else .ok ((), σ5)) with
  | .error e => .error e
  | .ok ((), σ6) => installH C ci σ6

/-- **The `.thmDecl` arm**: `checkConstantVal`, the proposition test, the value
check, the statement installed (`.thmInfo cv`). -/
def thmM (cv : CValH) (value : Handle) : AM C Unit := fun σ =>
  match checkConstantValM C K cv false false false σ with
  | .error e => .error e
  | .ok ((), σ1) =>
  match propM C cv σ1 with
  | .error e => .error e
  | .ok ((), σ2) =>
  match valueM C K cv value σ2 with
  | .error e => .error e
  | .ok ((), σ3) => installH C (.thmInfo cv) σ3

/-- **The `.opaqueDecl` arm**: `checkConstantVal` with `allowReduce`, the value
check, the compiler-trust pin, the install as an axiom record. -/
def opaqueM (cv : CValH) (value : Handle) : AM C Unit := fun σ =>
  match checkConstantValM C K cv false true false σ with
  | .error e => .error e
  | .ok ((), σ1) =>
  match valueM C K cv value σ1 with
  | .error e => .error e
  | .ok ((), σ2) =>
  let ci := CInfoH.axiomInfo cv
  match (if reduceOpNamesH σ2.wk cv.name then
           liftC C (K.reducePinH σ2.wk (EnvV.ofT σ2.env σ2.wk) ci value) σ2
         else .ok ((), σ2)) with
  | .error e => .error e
  | .ok ((), σ3) => installH C ci σ3

def axiomM (cv : CValH) : AM C Unit := fun σ =>
  if nameIs σ.wk cv.name .quotSoundName then quotM C K .sound cv σ else
  match checkConstantValM C K cv false false true σ with
  | .error e => .error e
  | .ok ((), σ1) =>
  let st := C.store σ1.core
  let V := EnvV.ofT σ1.env σ1.wk
  let wk := σ1.wk
  match K.stdAxiomOkH st wk V cv with
  | none => .error .exhausted
  | some true => installH C (.axiomInfo cv) σ1
  | some false =>
  if nameIs wk cv.name .trustCompilerName then
    match K.trustCompilerOkH st wk V cv with
    | none => .error .exhausted
    | some true => installH C (.axiomInfo cv) σ1
    | some false => .error .decline
  else if nameIs wk cv.name .ofReduceNatName || nameIs wk cv.name .ofReduceBoolName then
    match K.ofReduceAxOkH st wk V cv with
    | none => .error .exhausted
    | some true => installH C (.axiomInfo cv) σ1
    | some false => .error .decline
  else if nameIs wk cv.name .propextName || nameIs wk cv.name .choiceName then .error .decline
  else if nameIs wk cv.name .sorryAxName then .ok ((), σ1)
  else .error .decline

end Arms

end ConLecheX86.Model
