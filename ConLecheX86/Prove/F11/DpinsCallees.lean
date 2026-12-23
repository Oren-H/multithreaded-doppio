import ConLecheX86.Prove.F11.Tier
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.Prove.Store.GenView
import ConLecheX86.M3a.RedBase
import ConLecheX86.M4b.Shim
import ConLecheX86.Prove.F11.KCallees
import ConLecheX86.Prove.F11.G0.Contracts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Pins

/-! ## `ib_name_nodup` -/

export ConLecheX86.Prove.F11.G0 (NArgs StackMem nameNodupC)

variable (V : KView) [XHost]

/-! ## The reserved names' H slots -/

def resNames : List ConLeche.Name :=
  [ConLeche.natName, ConLeche.natZeroName, ConLeche.natSuccName, ConLeche.stringName, ConLeche.stringOfListName,
   ConLeche.listName, ConLeche.listNilName, ConLeche.listConsName, ConLeche.charName, ConLeche.charOfNatName] ++
    ConLeche.natOpNames ++ ConLeche.natDivModNames ++
    [ConLeche.boolName, ConLeche.boolTrueName, ConLeche.boolFalseName]

/-- Their H slots (`(BI_N_* - 8192) / 4`), in the same order: the text compares with them in this order. -/
def resSlots : List Nat :=
  [3, 4, 5, 16, 17, 18, 19, 20, 21, 22, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44]

/-- The handle in slot `j` of the H area. -/
abbrev hslot (hs : List (BitVec 32)) (j : Nat) : Nat := (hs.getD j 0#32).toNat

/-- **The reserved names' slots** (one hypothesis on the view): 4096 slots, slot `resSlots[i]` a handle of the
name `resNames[i]`. -/
def ResSlots : Prop :=
  ∀ fe st hs, V.hOK fe st hs → hs.length = 4096 ∧
    ∀ i, i < 28 → st.decodeN (hslot hs (resSlots.getD i 0)) = some (resNames.getD i .anonymous)

end ConLecheX86.Prove.F11.Pins
