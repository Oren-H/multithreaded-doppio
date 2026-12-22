module

public import ConLecheX86.M1.Store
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

/-! ## The well-known names -/

/-- **The well-known names**: one constructor per con-leche name constant the checker compares a name
with. Constructor names are the con-leche constant's name (`natName` ↦ `.natName`); the four basis
recursors that con-leche names only inline (`eqName.str "rec"`, ...) are named after their pinned
record (`.eqRecA` ↦ `ConLeche.eqRecA.name`). -/
inductive WkN where
  | eqName | eqReflName | eqRecA
  | natName | natZeroName | natSuccName | natRecA
  | emptyName | emptyRecA
  | falseName | falseRecA
  | quotName | quotMkName | quotLiftName | quotIndName | quotSoundName
  | stringName | stringOfListName | listName | listNilName | listConsName | charName | charOfNatName
  | sorryAxName
  | natPredName | natAddName | natSubName | natMulName | natPowName | natBeqName | natBleName
  | natDivName | natModName | natGcdName | natLandName | natLorName | natXorName
  | natShiftLeftName | natShiftRightName
  | boolName | boolTrueName | boolFalseName | eagerReduceName
  | propextName | choiceName | iffName | iffIntroName | iffRecName
  | nonemptyName | nonemptyIntroName | nonemptyRecName
  | trueName | trueIntroName | trustCompilerName | reduceNatName | reduceBoolName
  | ofReduceNatName | ofReduceBoolName
  | optParamName | autoParamName | outParamName | semiOutParamName
  | byteArrayName | byteArrayMkName | arrayName | arrayMkName | uint8Name | uint8OfNatName
  | stringOfByteArrayName | byteArraySizeName | byteArrayGetAsNatName
  | bitVecName | finName | byteArrayIsValidUTF8Name
  deriving DecidableEq, Repr, Inhabited

namespace WkN

/-- The con-leche name of a well-known name. -/
def name : WkN → Name
  | .eqName => ConLeche.eqName
  | .eqReflName => ConLeche.eqReflName
  | .eqRecA => ConLeche.eqRecA.name
  | .natName => ConLeche.natName
  | .natZeroName => ConLeche.natZeroName
  | .natSuccName => ConLeche.natSuccName
  | .natRecA => ConLeche.natRecA.name
  | .emptyName => ConLeche.emptyName
  | .emptyRecA => ConLeche.emptyRecA.name
  | .falseName => ConLeche.falseName
  | .falseRecA => ConLeche.falseRecA.name
  | .quotName => ConLeche.quotName
  | .quotMkName => ConLeche.quotMkName
  | .quotLiftName => ConLeche.quotLiftName
  | .quotIndName => ConLeche.quotIndName
  | .quotSoundName => ConLeche.quotSoundName
  | .stringName => ConLeche.stringName
  | .stringOfListName => ConLeche.stringOfListName
  | .listName => ConLeche.listName
  | .listNilName => ConLeche.listNilName
  | .listConsName => ConLeche.listConsName
  | .charName => ConLeche.charName
  | .charOfNatName => ConLeche.charOfNatName
  | .sorryAxName => ConLeche.sorryAxName
  | .natPredName => ConLeche.natPredName
  | .natAddName => ConLeche.natAddName
  | .natSubName => ConLeche.natSubName
  | .natMulName => ConLeche.natMulName
  | .natPowName => ConLeche.natPowName
  | .natBeqName => ConLeche.natBeqName
  | .natBleName => ConLeche.natBleName
  | .natDivName => ConLeche.natDivName
  | .natModName => ConLeche.natModName
  | .natGcdName => ConLeche.natGcdName
  | .natLandName => ConLeche.natLandName
  | .natLorName => ConLeche.natLorName
  | .natXorName => ConLeche.natXorName
  | .natShiftLeftName => ConLeche.natShiftLeftName
  | .natShiftRightName => ConLeche.natShiftRightName
  | .boolName => ConLeche.boolName
  | .boolTrueName => ConLeche.boolTrueName
  | .boolFalseName => ConLeche.boolFalseName
  | .eagerReduceName => ConLeche.eagerReduceName
  | .propextName => ConLeche.propextName
  | .choiceName => ConLeche.choiceName
  | .iffName => ConLeche.iffName
  | .iffIntroName => ConLeche.iffIntroName
  | .iffRecName => ConLeche.iffRecName
  | .nonemptyName => ConLeche.nonemptyName
  | .nonemptyIntroName => ConLeche.nonemptyIntroName
  | .nonemptyRecName => ConLeche.nonemptyRecName
  | .trueName => ConLeche.trueName
  | .trueIntroName => ConLeche.trueIntroName
  | .trustCompilerName => ConLeche.trustCompilerName
  | .reduceNatName => ConLeche.reduceNatName
  | .reduceBoolName => ConLeche.reduceBoolName
  | .ofReduceNatName => ConLeche.ofReduceNatName
  | .ofReduceBoolName => ConLeche.ofReduceBoolName
  | .optParamName => ConLeche.optParamName
  | .autoParamName => ConLeche.autoParamName
  | .outParamName => ConLeche.outParamName
  | .semiOutParamName => ConLeche.semiOutParamName
  | .byteArrayName => ConLeche.byteArrayName
  | .byteArrayMkName => ConLeche.byteArrayMkName
  | .arrayName => ConLeche.arrayName
  | .arrayMkName => ConLeche.arrayMkName
  | .uint8Name => ConLeche.uint8Name
  | .uint8OfNatName => ConLeche.uint8OfNatName
  | .stringOfByteArrayName => ConLeche.stringOfByteArrayName
  | .byteArraySizeName => ConLeche.byteArraySizeName
  | .byteArrayGetAsNatName => ConLeche.byteArrayGetAsNatName
  | .bitVecName => ConLeche.bitVecName
  | .finName => ConLeche.finName
  | .byteArrayIsValidUTF8Name => ConLeche.byteArrayIsValidUTF8Name

/-- Every well-known name once, in constructor order (the order `internWk` interns them in). -/
def all : List WkN :=
  [.eqName, .eqReflName, .eqRecA,
   .natName, .natZeroName, .natSuccName, .natRecA,
   .emptyName, .emptyRecA,
   .falseName, .falseRecA,
   .quotName, .quotMkName, .quotLiftName, .quotIndName, .quotSoundName,
   .stringName, .stringOfListName, .listName, .listNilName, .listConsName, .charName,
   .charOfNatName,
   .sorryAxName,
   .natPredName, .natAddName, .natSubName, .natMulName, .natPowName, .natBeqName, .natBleName,
   .natDivName, .natModName, .natGcdName, .natLandName, .natLorName, .natXorName,
   .natShiftLeftName, .natShiftRightName,
   .boolName, .boolTrueName, .boolFalseName, .eagerReduceName,
   .propextName, .choiceName, .iffName, .iffIntroName, .iffRecName,
   .nonemptyName, .nonemptyIntroName, .nonemptyRecName,
   .trueName, .trueIntroName, .trustCompilerName, .reduceNatName, .reduceBoolName,
   .ofReduceNatName, .ofReduceBoolName,
   .optParamName, .autoParamName, .outParamName, .semiOutParamName,
   .byteArrayName, .byteArrayMkName, .arrayName, .arrayMkName, .uint8Name, .uint8OfNatName,
   .stringOfByteArrayName, .byteArraySizeName, .byteArrayGetAsNatName,
   .bitVecName, .finName, .byteArrayIsValidUTF8Name]

def idx : WkN → Nat
  | .eqName => 0 | .eqReflName => 1 | .eqRecA => 2
  | .natName => 3 | .natZeroName => 4 | .natSuccName => 5 | .natRecA => 6
  | .emptyName => 7 | .emptyRecA => 8
  | .falseName => 9 | .falseRecA => 10
  | .quotName => 11 | .quotMkName => 12 | .quotLiftName => 13 | .quotIndName => 14
  | .quotSoundName => 15
  | .stringName => 16 | .stringOfListName => 17 | .listName => 18 | .listNilName => 19
  | .listConsName => 20 | .charName => 21 | .charOfNatName => 22
  | .sorryAxName => 24
  | .natPredName => 27 | .natAddName => 28 | .natSubName => 29 | .natMulName => 30
  | .natPowName => 31 | .natBeqName => 32 | .natBleName => 33
  | .natDivName => 34 | .natModName => 35 | .natGcdName => 36 | .natLandName => 37
  | .natLorName => 38 | .natXorName => 39
  | .natShiftLeftName => 40 | .natShiftRightName => 41
  | .boolName => 42 | .boolTrueName => 43 | .boolFalseName => 44 | .eagerReduceName => 45
  | .propextName => 46 | .choiceName => 47 | .iffName => 48 | .iffIntroName => 49
  | .iffRecName => 50
  | .nonemptyName => 51 | .nonemptyIntroName => 52 | .nonemptyRecName => 53
  | .trueName => 54 | .trueIntroName => 55 | .trustCompilerName => 56 | .reduceNatName => 57
  | .reduceBoolName => 58
  | .ofReduceNatName => 59 | .ofReduceBoolName => 60
  | .optParamName => 61 | .autoParamName => 62 | .outParamName => 63 | .semiOutParamName => 64
  | .byteArrayName => 94 | .byteArrayMkName => 95 | .arrayName => 96 | .arrayMkName => 97
  | .uint8Name => 98 | .uint8OfNatName => 99 | .stringOfByteArrayName => 100
  | .byteArraySizeName => 101 | .byteArrayGetAsNatName => 102
  | .bitVecName => 1701 | .finName => 1702 | .byteArrayIsValidUTF8Name => 1703

/-- One past the largest index. -/
def idxBound : Nat := 1704

/-- `natOpNames`. -/
def natOpNames : List WkN :=
  [.natPredName, .natAddName, .natSubName, .natMulName, .natPowName, .natBeqName, .natBleName]

/-- `natDivModNames`. -/
def natDivModNames : List WkN :=
  [.natDivName, .natModName, .natGcdName, .natLandName, .natLorName, .natXorName,
   .natShiftLeftName, .natShiftRightName]

/-- `reduceOpNames`. -/
def reduceOpNames : List WkN := [.reduceNatName, .reduceBoolName]

/-- `reservedBasisNames`. -/
def reservedBasisNames : List WkN :=
  [.eqName, .eqReflName, .eqRecA,
   .natName, .natZeroName, .natSuccName, .natRecA,
   .emptyName, .emptyRecA,
   .falseName, .falseRecA,
   .quotName, .quotMkName, .quotLiftName, .quotIndName, .quotSoundName]

/-- `byteOpNames`: the certified byte array operations. -/
def byteOpNames : List WkN := [.byteArraySizeName, .byteArrayGetAsNatName, .uint8OfNatName]

/-- `ofListGateNames`: the names certified for the old string-literal rule. -/
def ofListGateNames : List WkN := [.stringOfListName, .charOfNatName]

/-- `litGuardNames`: the names whose declarations `litShapeOk` pins. -/
def litGuardNames : List WkN :=
  [.natName, .natZeroName, .natSuccName,
   .stringName, .stringOfByteArrayName, .listName, .listNilName, .listConsName,
   .byteArrayName, .byteArrayMkName, .arrayName, .arrayMkName, .uint8Name, .uint8OfNatName]

/-- `strLitNames`: the names the literal flags read. -/
def strLitNames : List WkN :=
  [.natName, .natZeroName, .natSuccName,
   .byteArrayName, .byteArrayMkName, .arrayName, .arrayMkName, .uint8Name, .uint8OfNatName,
   .listName, .listNilName, .listConsName, .stringName, .stringOfByteArrayName]

end WkN

/-- **The handles of the well-known names**, indexed by `WkN.idx` (the machine: a table of fixed size in the
work region, filled once at start; the entries at no name's index are not read). -/
structure Wk where
  hs : Array Handle
  deriving Inhabited, Repr

/-- The handle of a well-known name (`0`, NONE, if the table is short: never under `WkOK`). -/
@[inline] def Wk.get (wk : Wk) (k : WkN) : Handle := wk.hs.getD k.idx 0

/-- **The well-known table is right in a store**: every entry decodes to its name. -/
def WkOK (st : Store) (wk : Wk) : Prop := ∀ k : WkN, st.decodeN (wk.get k) = some k.name

end ConLecheX86.Model
