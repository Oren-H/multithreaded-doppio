import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.DpinsCallees

open Kraken.X64

namespace ConLecheX86.F2.Prove.F11.Pins
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Pins

variable (V : ConLecheX86.F2.Prove.F7.KView)

/-- The 36 names of con-leche's `reservedRecName`, each once, in the order of the compares. -/
def resNames : List ConLeche.Name :=
  [ConLeche.natName, ConLeche.natZeroName, ConLeche.natSuccName, ConLeche.stringName, ConLeche.stringOfListName,
   ConLeche.listName, ConLeche.listNilName, ConLeche.listConsName, ConLeche.stringOfByteArrayName,
   ConLeche.byteArrayName, ConLeche.byteArrayMkName, ConLeche.arrayName, ConLeche.arrayMkName, ConLeche.uint8Name,
   ConLeche.uint8OfNatName, ConLeche.byteArraySizeName, ConLeche.byteArrayGetAsNatName, ConLeche.charOfNatName] ++
  ConLeche.natOpNames ++ ConLeche.natDivModNames ++ [ConLeche.boolName, ConLeche.boolTrueName, ConLeche.boolFalseName]

/-- Their slots in the H area (`(BI_N_* - 8192) / 4`), in the same order. -/
def resSlots : List Nat :=
  [3, 4, 5, 16, 17, 18, 19, 20, 100, 94, 95, 96, 97, 98, 99, 101, 102, 22, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37,
   38, 39, 40, 41, 42, 43, 44]

/-- **The reserved names' slots** (one hypothesis on the view): 4096 slots, slot `resSlots[i]` a handle of the
name `resNames[i]`. -/
def ResSlots : Prop :=
  ∀ fe st hs, V.hOK fe st hs → hs.length = 4096 ∧
    ∀ i, i < 36 → st.decodeN (ConLecheX86.Prove.F11.Pins.hslot hs (resSlots.getD i 0)) = some (resNames.getD i .anonymous)

end ConLecheX86.F2.Prove.F11.Pins
