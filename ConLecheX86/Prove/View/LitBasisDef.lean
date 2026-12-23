import ConLecheX86.M4a.Env
import ConLecheX86.Prove.Store.Views

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.View

/-- The three names of the `Nat` basis. -/
def natWk : List WkN := [.natName, .natZeroName, .natSuccName]

/-- The nine further names of a byte array literal. -/
def byteWk : List WkN :=
  [.byteArrayName, .byteArrayMkName, .arrayName, .arrayMkName, .uint8Name, .uint8OfNatName, .listName, .listNilName,
    .listConsName]

/-- The three further names of a string literal. -/
def strWk : List WkN := [.stringName, .stringOfByteArrayName, .charOfNatName]

/-- Every name of `ks` is found in the table (no overlay), its handle read from `fe.wk`. -/
def foundBaseWk (st : Store) (fe : EnvV) (ks : List WkN) : Bool :=
  ks.all fun k => (fe.base.findH st (fe.wk.get k)).isSome

def LitBasisWk (st : Store) (fe : EnvV) (lr : BitVec 64) : Prop :=
  lr.getLsbD 0 = foundBaseWk st fe natWk ∧
    (lr.getLsbD 1, lr.getLsbD 2) =
      (foundBaseWk st fe (natWk ++ byteWk ++ strWk), foundBaseWk st fe (natWk ++ byteWk))

end ConLecheX86.Prove.View
