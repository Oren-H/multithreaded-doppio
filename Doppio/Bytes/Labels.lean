module

public import Kraken.Layout

/-!
# The labels of a binary: its symbols

`SymbolTree.address` gives a label the address of the symbol of that name in a table of symbols. The theorems about the
bytes of a binary are proved with these labels. What they say does not rest on the table being right: `Holds`
(`Doppio/Bytes/Walk.lean`) asks of every label of the program that its address here is the address the layout reaches
(`step`), so a wrong address in the table would make the theorems false.

A name is looked up by its number (`nameKey`), because Lean's kernel compares numbers fast and strings slowly.
-/

@[expose] public section

namespace Doppio.Bytes

/-- **A name as a number**: the bytes of the name after a leading 1, the first byte the most significant. -/
def nameKey (l : String) : Nat :=
  l.toByteArray.data.toList.foldl (fun n b => Nat.add (Nat.mul n 256) b.toNat) 1

/-- **A table of symbols**: a search tree over the numbers of the names. -/
inductive SymbolTree where
  | leaf
  /-- The number of a name, its address, the names with smaller numbers, the names with larger numbers. -/
  | node (key address : Nat) (left right : SymbolTree)

/-- The address beside the number `k`. -/
def SymbolTree.find (k : Nat) : SymbolTree → Option Nat
  | .leaf => none
  | .node key address left right =>
    bif Nat.beq k key then some address else bif Nat.ble k key then left.find k else right.find k

/-- **The address of the symbol named `l`.** -/
def SymbolTree.address (t : SymbolTree) (l : Kraken.Label) : Option Int64 :=
  (t.find (nameKey l)).map Int64.ofNat

end Doppio.Bytes
