module

public import ConLecheX86.M4a.Env
public import ConLecheX86.M4a.WkBase
public import ConLeche.Kernel.CoreDefs
public import ConLeche.Kernel.FEnv
public import ConLeche.Kernel.TrustAxioms
public import ConLeche.Kernel.StdAxioms
public import ConLeche.Kernel.Basis
public import ConLeche.Kernel.Basis.Eq
public import ConLeche.Kernel.Basis.Nat
public import ConLeche.Kernel.Basis.Empty
public import ConLeche.Kernel.Basis.False
public import ConLeche.Kernel.Inductives.IotaRead

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

/-! ## Interning a name -/

/-- **A con-leche name interned into the store**, prefix first (the string component's STRING node
before the NAME node). Found nodes are reused (M1's find-or-add). Gives up (`none`) only where M1's
`intern` does. -/
def internName (st : Store) : Name → Option (Handle × Store)
  | .anonymous => st.mkNAnon
  | .str p s =>
    match internName st p with
    | none => none
    | some (hp, st₁) =>
      match st₁.internS s with
      | none => none
      | some (hs, st₂) => st₂.mkNStr hp hs
  | .num p k =>
    match internName st p with
    | none => none
    | some (hp, st₁) => st₁.mkNNum hp k

/-- The loop of `internWk`: each name of the list interned in turn, its handle written at its index. -/
def internWkGo : Store → Array Handle → List WkN → Option (Array Handle × Store)
  | st, acc, [] => some (acc, st)
  | st, acc, k :: ks =>
    match internName st k.name with
    | none => none
    | some (h, st₁) => internWkGo st₁ (acc.setIfInBounds k.idx h) ks

/-- **Every well-known name interned**, in the order of `WkN.all`; `hs[k.idx]` is `k`'s handle, and the entries
at no name's index are `0`. -/
def internWk (st : Store) : Option (Wk × Store) :=
  match internWkGo st (Array.replicate WkN.idxBound 0) WkN.all with
  | none => none
  | some (hs, st') => some (⟨hs⟩, st')

/-! ## Name tests on handles (one handle compare each: names are hash-consed, L-HC) -/

/-- Is the name handle `h` the well-known name `k`. -/
@[inline] def nameIs (wk : Wk) (h : Handle) (k : WkN) : Bool := h == wk.get k

/-- Membership of a name handle in a list of well-known names. -/
@[inline] def nameIn (wk : Wk) (h : Handle) (ks : List WkN) : Bool := ks.any (nameIs wk h)

/-- `natOpNames.contains`. -/
def natOpNamesH (wk : Wk) (h : Handle) : Bool := nameIn wk h WkN.natOpNames

/-- `natDivModNames.contains`. -/
def natDivModNamesH (wk : Wk) (h : Handle) : Bool := nameIn wk h WkN.natDivModNames

/-- `reduceOpNames.contains`. -/
def reduceOpNamesH (wk : Wk) (h : Handle) : Bool := nameIn wk h WkN.reduceOpNames

/-- `reservedBasisNames.contains`. -/
def reservedBasisNamesH (wk : Wk) (h : Handle) : Bool := nameIn wk h WkN.reservedBasisNames

/-- `byteOpNames.contains`. -/
def byteOpNamesH (wk : Wk) (h : Handle) : Bool := nameIn wk h WkN.byteOpNames

/-- `ofListGateNames.contains`. -/
def ofListGateNamesH (wk : Wk) (h : Handle) : Bool := nameIn wk h WkN.ofListGateNames

/-- `litGuardNames.contains`. -/
def litGuardNamesH (wk : Wk) (h : Handle) : Bool := nameIn wk h WkN.litGuardNames

/-- con-leche's `natOpName`, in its order. -/
def natOpNameH (wk : Wk) (h : Handle) : Bool :=
  natOpNamesH wk h || natDivModNamesH wk h || byteOpNamesH wk h || ofListGateNamesH wk h

/-- con-leche's `sorryAxNameAt`. -/
def sorryAxNameAtH (wk : Wk) (h : Handle) : Bool := nameIs wk h .sorryAxName

/-- The names the literal flags read: con-leche's `litName`, in its order, and `Char.ofNat`
(`strLitKept`). -/
def litNameH (wk : Wk) (h : Handle) : Bool :=
  nameIs wk h .natName || nameIs wk h .natZeroName || nameIs wk h .natSuccName ||
    nameIs wk h .byteArrayName || nameIs wk h .byteArrayMkName || nameIs wk h .arrayName ||
    nameIs wk h .arrayMkName || nameIs wk h .uint8Name || nameIs wk h .uint8OfNatName ||
    nameIs wk h .listName || nameIs wk h .listNilName || nameIs wk h .listConsName ||
    nameIs wk h .stringName || nameIs wk h .stringOfByteArrayName || nameIs wk h .charOfNatName

/-- con-leche's `reservedRecName`, in its order. -/
def reservedRecNameH (wk : Wk) (h : Handle) : Bool :=
  litGuardNamesH wk h || natOpNamesH wk h || natDivModNamesH wk h || byteOpNamesH wk h ||
    ofListGateNamesH wk h ||
    nameIs wk h .boolName || nameIs wk h .boolTrueName || nameIs wk h .boolFalseName

/-- con-leche's `Cached.builtinAxiomName`, in its order. -/
def builtinAxiomNameH (wk : Wk) (h : Handle) : Bool :=
  nameIs wk h .propextName || nameIs wk h .choiceName || nameIs wk h .quotSoundName ||
    nameIs wk h .sorryAxName || nameIs wk h .trustCompilerName || nameIs wk h .ofReduceNatName ||
    nameIs wk h .ofReduceBoolName

/-! ## The literal flags at a view -/

/-- **Are `Nat` literals expandable at the view**: con-leche's `natLitStoredBy`
with the view's lookup by handle; three lookups. -/
def natLitH (st : Store) (V : EnvV) (wk : Wk) : Bool :=
  (V.findV st (wk.get .natName)).isSome && (V.findV st (wk.get .natZeroName)).isSome &&
    (V.findV st (wk.get .natSuccName)).isSome

/-- **Are byte array literals readable at the view**: con-leche's `byteLitStoredBy` with
the view's lookup by handle; twelve lookups. -/
def byteLitH (st : Store) (V : EnvV) (wk : Wk) : Bool :=
  natLitH st V wk && (V.findV st (wk.get .byteArrayName)).isSome &&
    (V.findV st (wk.get .byteArrayMkName)).isSome && (V.findV st (wk.get .arrayName)).isSome &&
    (V.findV st (wk.get .arrayMkName)).isSome && (V.findV st (wk.get .uint8Name)).isSome &&
    (V.findV st (wk.get .uint8OfNatName)).isSome && (V.findV st (wk.get .listName)).isSome &&
    (V.findV st (wk.get .listNilName)).isSome && (V.findV st (wk.get .listConsName)).isSome

/-- **Are string literals readable at the view**: `strLitKept` (con-leche's `strLitStored` and `Char.ofNat`) with
the view's lookup by handle: the byte array literal's names, `String`, `String.ofByteArray` and `Char.ofNat`. -/
def strLitH (st : Store) (V : EnvV) (wk : Wk) : Bool :=
  byteLitH st V wk && (V.findV st (wk.get .stringName)).isSome &&
    (V.findV st (wk.get .stringOfByteArrayName)).isSome && (V.findV st (wk.get .charOfNatName)).isSome

/-- The flags of a string and of a byte array literal at the view, in the form of `Store.strRes`. -/
def litFlagsH (st : Store) (V : EnvV) (wk : Wk) : Bool × Bool := (strLitH st V wk, byteLitH st V wk)

end ConLecheX86.Model
