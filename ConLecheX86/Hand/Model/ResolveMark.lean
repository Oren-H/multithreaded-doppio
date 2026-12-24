module

public import ConLecheX86.M4a.Arms
public import ConLecheX86.M4a.Model
public import ConLecheX86.M4a.ResWalk
public import ConLecheX86.M4b.Base
public import ConLecheX86.M4b.Route

@[expose] public section

namespace ConLecheX86.Model.Arms

open ConLeche

variable (C : CoreI) (K : ColdI C)

/-- **`constsResolve` with its error class at a view, marking** (`cv_resolve` with `res_walk` at a boundary
view): the walk is `resMarkH`; on `true` its store is written back. -/
def resolveAtR (V : EnvV) (h : Handle) : WM C.CS Unit := fun c =>
  let st := C.store c
  let ln := natLitH st V V.wk
  let ls := litFlagsH st V V.wk
  match resMarkH st V ln ls h with
  | some (true, st') => .ok ((), C.withStore c st')
  | some (false, st') => .error ((K.unresolvedH st' V.wk (litFlagsH st' V V.wk).1 h).getD .exhausted)
  | none => .error .exhausted

/-- **`checkConstantVal` at a view, marking**: `Arms.checkConstantValAt` with `resolveAtR`. -/
def checkConstantValAtR (V : EnvV) (cv : CValH) (allowOp allowReduce allowSorry : Bool) :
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
  match resolveAtR C K V cv.type c with
  | .error e => .error e
  | .ok ((), c1) =>
  match C.infer V 0 cv.type c1 with
  | .error e => .error e
  | .ok (ty, c2) =>
  match C.ensureSort V 0 ty c2 with
  | .error e => .error e
  | .ok (_, c3) => .ok ((), c3)

/-- **`checkConstantVal` at the boundary view, marking.** -/
def checkConstantValMR (cv : CValH) (allowOp allowReduce allowSorry : Bool) : AM C Unit := fun σ =>
  liftC C (checkConstantValAtR C K (view σ) cv allowOp allowReduce allowSorry) σ

/-- **The value checks, marking**: `Arms.valueM` with `resolveAtR` and `inferVal` (a lambda's type is inferred with the declared
type known). -/
def valueMR (cv : CValH) (value : Handle) : AM C Unit := fun σ =>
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
  match resolveAtR C K V value σ.core with
  | .error e => .error e
  | .ok ((), c1) =>
  let σ1 := { σ with core := c1 }
  match C.inferVal V 0 value cv.type σ1.core with
  | .error e => .error e
  | .ok ((vt, _), c2) =>
  match C.defeq V 0 vt cv.type c2 with
  | .error e => .error e
  | .ok (false, _) => .error .reject
  | .ok (true, c3) => .ok ((), { σ1 with core := c3 })

/-- **The `.defnDecl` arm, marking**: `Arms.defnM` with the `R` checks. -/
def defnMR (cv : CValH) (value : Handle) (hint : ReducibilityHint) : AM C Unit := fun σ =>
  match checkConstantValMR C K cv true false false σ with
  | .error e => .error e
  | .ok ((), σ1) =>
  match valueMR C K cv value σ1 with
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

/-- **The `.thmDecl` arm, marking**: `Arms.thmM` with the `R` checks. -/
def thmMR (cv : CValH) (value : Handle) : AM C Unit := fun σ =>
  match checkConstantValMR C K cv false false false σ with
  | .error e => .error e
  | .ok ((), σ1) =>
  match propM C cv σ1 with
  | .error e => .error e
  | .ok ((), σ2) =>
  match valueMR C K cv value σ2 with
  | .error e => .error e
  | .ok ((), σ3) => installH C (.thmInfo cv) σ3

/-- **The `.opaqueDecl` arm, marking**: `Arms.opaqueM` with the `R` checks. -/
def opaqueMR (cv : CValH) (value : Handle) : AM C Unit := fun σ =>
  match checkConstantValMR C K cv false true false σ with
  | .error e => .error e
  | .ok ((), σ1) =>
  match valueMR C K cv value σ1 with
  | .error e => .error e
  | .ok ((), σ2) =>
  let ci := CInfoH.axiomInfo cv
  match (if reduceOpNamesH σ2.wk cv.name then
           liftC C (K.reducePinH σ2.wk (EnvV.ofT σ2.env σ2.wk) ci value) σ2
         else .ok ((), σ2)) with
  | .error e => .error e
  | .ok ((), σ3) => installH C ci σ3

/-- **The `.axiomDecl` arm, marking**: `Arms.axiomM` with `checkConstantValMR`. -/
def axiomMR (cv : CValH) : AM C Unit := fun σ =>
  if nameIs σ.wk cv.name .quotSoundName then quotM C K .sound cv σ else
  match checkConstantValMR C K cv false false true σ with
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

/-- **A declaration's stretch passed over**, before its checks: the state's cursor goes on to the later of the declaration's type and value. No node of the stretch is marked: the marks are
those of the checks behind it (`markV`, the marks of a whole stretch, is not asked here). -/
def markM (cv : CValH) (value : Handle) : DS C → DS C := fun σ => { σ with cur := max σ.cur (max cv.type value) }

/-- The `.defnDecl` arm behind the pass over its stretch. -/
def defnMS (cv : CValH) (value : Handle) (hint : ReducibilityHint) : AM C Unit := fun σ => defnMR C K cv value hint (markM C cv value σ)

/-- The `.thmDecl` arm behind the pass over its stretch. -/
def thmMS (cv : CValH) (value : Handle) : AM C Unit := fun σ => thmMR C K cv value (markM C cv value σ)

/-- The `.opaqueDecl` arm behind the pass over its stretch. -/
def opaqueMS (cv : CValH) (value : Handle) : AM C Unit := fun σ => opaqueMR C K cv value (markM C cv value σ)

/-- The tier's context on the core's state, marking: M4b's `indCtx` at `checkConstantValAtR`. -/
@[reducible] def indCtxR : Ind.IndCtx C.CS := Ind.IndCtx.ofCore C (checkConstantValAtR C K)

/-- **The inductive arm, marking**: M4b's `indArmH` at `indCtxR`. -/
def indArmHR (b : List CInfoH) (nP : Nat) : AM C Unit := fun σ =>
  match @Ind.checkIndDelta C.CS (indCtxR C K) (EnvV.ofT σ.env σ.wk) b nP σ.core with
  | .error e => .error e
  | .ok ((L, Q), c') =>
    let σ₁ : DS C := { σ with core := c' }
    match L.foldlM (m := Except Exit) (fun (s : DS C) c =>
        match installH C c s with
        | .ok ((), s') => Except.ok s'
        | .error e => Except.error e) σ₁ with
    | .error e => .error e
    | .ok σ₂ => .ok ((), { σ₂ with env := { σ₂.env with tables := σ₂.env.tables ++ Q.toArray } })

variable {C} {K}

/-- A pin step does not move the cursor. -/
theorem pinC_cur {m : C.CS → Except Exit (Pins.PinSt × C.CS)} {σ σ' : DS C} (h : pinC C m σ = .ok ((), σ')) : σ'.cur = σ.cur := by
  unfold pinC at h
  split at h
  · cases h; rfl
  · cases h

/-- **An accepted marking resolve is the walk with its store written back.** -/
theorem resolveAtR_store {V : EnvV} {h : Handle} {c c' : C.CS} {u : Unit}
    (hr : resolveAtR C K V h c = .ok (u, c')) :
    ∃ st', resMarkH (C.store c) V (natLitH (C.store c) V V.wk) (litFlagsH (C.store c) V V.wk) h =
      some (true, st') ∧ c' = C.withStore c st' := by
  simp only [resolveAtR] at hr
  split at hr
  · rename_i st' hm
    cases hr
    exact ⟨st', hm, rfl⟩
  · cases hr
  · cases hr

/-- **The store after an accepted marking resolve** is the walk's, for a core whose `store` reads back what
`withStore` wrote (`CoreSpec.store_with`). -/
theorem resolveAtR_store_of {V : EnvV} {h : Handle} {c c' : C.CS} {u : Unit}
    (hsw : ∀ (s : C.CS) (st : Store), C.store (C.withStore s st) = st)
    (hr : resolveAtR C K V h c = .ok (u, c')) :
    ∃ ln ls p, resMarkH (C.store c) V ln ls h = some p ∧ C.store c' = p.2 := by
  obtain ⟨st', hm, rfl⟩ := resolveAtR_store hr
  exact ⟨_, _, _, hm, hsw c st'⟩

end ConLecheX86.Model.Arms

namespace ConLecheX86.Model

open ConLeche

variable (C : CoreI) (K : ColdI C)

/-- **The dispatch by kind, marking**: M4a's `kindPartsH` with the `R` arms. -/
def kindPartsHR (indArm : List CInfoH → Nat → AM C Unit) : KindParts (DS C) DeclH where
  kindOf _ r := r.kindH
  defnArm r := match r with
    | .defnDecl cv v h => Arms.defnMS C K cv v h
    | _ => fun _ => .error .exhausted
  thmArm r := match r with
    | .thmDecl cv v => Arms.thmMS C K cv v
    | _ => fun _ => .error .exhausted
  opaqueArm r := match r with
    | .opaqueDecl cv v => Arms.opaqueMS C K cv v
    | _ => fun _ => .error .exhausted
  axiomArm r := match r with
    | .axiomDecl cv => Arms.axiomMR C K cv
    | _ => fun _ => .error .exhausted
  quotArm r := match r with
    | .quotDecl k cv => Arms.quotM C K k cv
    | _ => fun _ => .error .exhausted
  indArm r := match r with
    | .indDecl b nP => indArm b nP
    | _ => fun _ => .error .exhausted

/-- **The working model's parts, marking** (the front and the inductive arm as parameters). -/
def thePartsR (indArm : List CInfoH → Nat → AM C Unit)
    (front : ByteArray → ByteArray → Except Exit (DS C × List DeclH)) : Parts where
  St := DS C
  Rec := DeclH
  front := front
  basisOk σ r := K.basisNamesOkH (C.store σ.core) r
  gateBefore r := fun σ =>
    Arms.pinC C (K.strGateBeforeH σ.pins σ.pst σ.inl σ.wk (EnvV.ofT σ.env σ.wk) r) σ
  kind := (kindPartsHR C K indArm).kind
  gateAfter σ r := K.strGateAfterH (C.store σ.core) (EnvV.ofT σ.env σ.wk) r
  factsOk σ σ' _ := Kept.factsOkH (C.store σ'.core) σ.env σ'.env σ.wk

end ConLecheX86.Model
