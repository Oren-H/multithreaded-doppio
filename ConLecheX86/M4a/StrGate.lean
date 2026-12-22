module

public import ConLecheX86.M4a.TeleCert
public import ConLecheX86.M4a.EnvTest
public import ConLeche.Kernel.CheckDecl

@[expose] public section

namespace ConLecheX86.Model.StrGate

open ConLeche ConLecheX86.Model.NatPins

/-! ## The statements and the places of the data -/

/-- The UTF-8 certificates' statements (`strCertStmts`): the variables `n : Nat` and `l : List UInt8` are binders 0 and
1, the hypotheses follow; every one is checked at depth 4. -/
def strStmts : List CStmt :=
  strCertStmts.map fun q =>
    ⟨if q.1 = 0 then [] else .const natName [] :: .app (.const listName [.zero]) (.const uint8Name []) :: q.2.1, 4,
      q.2.2⟩

/-- The statements of a list of telescope certificates, each checked at the depth of its binders. -/
def teleStmts (l : List (List Expr × Expr)) : List CStmt := l.map fun q => ⟨q.1, q.1.length, q.2⟩

/-- The statements of `String.ofList`'s certificates, over the constant. -/
def ofListStmts : List CStmt := teleStmts (ofListCertStmts (.const stringOfListName []))

/-- The statements of `Char.ofNat`'s certificates, over the constant. -/
def charStmts : List CStmt := teleStmts (charOfNatCertStmts (.const charOfNatName []))

/-- The UTF-8 certificates' data in a variant. -/
def strFld : GateFld := ⟨(·.stringProofs), (·.stringTypePins), (·.stringPin)⟩

/-- `String.ofList`'s data in a variant. -/
def ofListFld : GateFld := ⟨(·.ofListProofs), (·.ofListTypePins), (·.ofListPin)⟩

/-- `Char.ofNat`'s data in a variant (it has no pin). -/
def charFld : GateFld := ⟨(·.charOfNatProofs), (·.charOfNatTypePins), fun _ => .sort .zero⟩

/-! ## The gates -/

variable (C : CoreI)

/-- The stored value of `List.utf8Encode`, if it is a definition. -/
def utf8StoredH (V : EnvV) : WM C.CS (Option Handle) := do
  match ← NatPins.findN C V listUtf8EncodeName with
  | some (.defnInfo _ v _) => pure (some v)
  | _ => pure none

def strCertPinH (pins : List NatOpPinSet) (pst : Pins.PinSt) (inl : Handle × Handle) (V : EnvV) :
    WM C.CS Pins.PinSt := do
  if ← envTestH C V strCertEnvGuard then
    match ← utf8StoredH C V with
    | some u =>
      let fl ← NatPins.litFlagsH C V
      gateLoopH C V fl none strStmts (some u) strFld inl 0 pst pins
    | none => exitW .exhausted
  else exitW .decline

/-- `ofListEnvOk` at the view `V` and the view `V₂` with the definition stored. -/
def ofListEnvH (V V₂ : EnvV) (N : Name) : WM C.CS Bool := fun s =>
  match V.decode (C.store s), V₂.decode (C.store s) with
  | some env, some env₂ => .ok (ofListEnvOk env env₂ N, s)
  | _, _ => .error .exhausted

def ofListGateH (pins : List NatOpPinSet) (pst : Pins.PinSt) (inl : Handle × Handle) (V : EnvV) (ci : CInfoH)
    (c : Handle) : WM C.CS Pins.PinSt := do
  let N ← NatPins.nameOf C c
  if ← ofListEnvH C V (V.pushOvl ci) N then
    match ← NatPins.findHd C (V.pushOvl ci) c with
    | some (.defnInfo _ v _) =>
      let fl ← NatPins.litFlagsH C V
      if N = stringOfListName then
        match ← utf8StoredH C V with
        | some u =>
          let l ← stH C (some (c, v)) (ofListBytesEq (.const stringOfListName [])).1
          let r ← NatPins.exprH C (ofListBytesEq (.const stringOfListName [])).2
          if ← C.defeq V 1 l r then
            gateLoopH C V fl (some (c, v)) ofListStmts (some u) ofListFld inl 0 pst pins
          else exitW .decline
        | none => exitW .exhausted
      else gateLoopH C V fl (some (c, v)) charStmts none charFld inl 0 pst pins
    | _ => exitW .exhausted
  else exitW .decline

/-! ## The gates of a declaration record -/

def strGateBeforeH (pins : List NatOpPinSet) (pst : Pins.PinSt) (inl : Handle × Handle) (V : EnvV) (r : DeclH) :
    WM C.CS Pins.PinSt := fun s =>
  match (C.store s).decD r with
  | some d => if declStoresString d then strCertPinH C pins pst inl V s else .ok (pst, s)
  | none => .error .exhausted

def strGateAfterH (st : Store) (V : EnvV) (r : DeclH) : Option Exit :=
  match st.decD r, V.decode st with
  | some d, some env => if declStoresString d && !strGateOk env then some .decline else none
  | _, _ => some .exhausted

end ConLecheX86.Model.StrGate
