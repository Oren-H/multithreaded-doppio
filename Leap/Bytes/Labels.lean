module

public import Kraken.Layout
public import Leap.Bytes.Binary.Symbols

/-!
# The labels of the binary of record: its symbols

`Binary.labels` gives a label the address of the symbol of that name in the binary's symbol table
(`Leap/Bytes/Binary/Symbols.lean`). The theorems of `Leap/Bytes/Theorems.lean` are stated with these labels. What
they say does not rest on the table being right: `Holds` asks of every label of the program that its address here
is the address the layout reaches (`step`), so a wrong address in the table would make the theorems false.

A name is looked up by its number (`nameKey`), because Lean's kernel compares numbers fast and strings slowly, and
the table is in the order of those numbers, so that a lookup reads one row of it. `symbols_keys`
(`Leap/Bytes/Theorems.lean`) says that the number written beside every name in the table is the number of that
name.
-/

@[expose] public section

namespace Leap.Bytes

/-- **A name as a number**: the bytes of the name after a leading 1, the first byte the most significant. Two names
have the same number only when they are the same name. -/
def nameKey (l : String) : Nat :=
  l.toByteArray.data.toList.foldl (fun n b => n * 256 + b.toNat) 1

/-- **The address of the symbol named `l`** in the binary's symbol table, by the name's number `k`. The rows of the
table are in descending order of their first number and ascending inside, so the row of `k` is the first row whose
first number is at most `k`; the rows before it are passed over by their first number alone. -/
def symbolAddr (l : Kraken.Label) : Option Int64 :=
  let k := nameKey l
  (Binary.symbols.findSome? fun row =>
    match row with
    | (_, k₀, _) :: _ =>
      if k₀ ≤ k then row.findSome? fun (_, k', a) => if k' = k then some a else none else none
    | [] => none).map Int64.ofNat

/-- **The address of the name `l` in a table of symbols**, by the name's number: `symbolAddr` for any table of
the shape and the order that `checker/maker/bytes_lean.py` writes (rows of name, number of the name, address; the
rows in descending order of their first number and ascending inside). The labels of a second binary are read
from its own table with it (`Leap/Bytes/LeapAsm/Labels.lean`). -/
def symbolAddrIn (table : List (List (String × Nat × Nat))) (l : Kraken.Label) : Option Int64 :=
  let k := nameKey l
  (table.findSome? fun row =>
    match row with
    | (_, k₀, _) :: _ =>
      if k₀ ≤ k then row.findSome? fun (_, k', a) => if k' = k then some a else none else none
    | [] => none).map Int64.ofNat

/-- `symbolAddr` is `symbolAddrIn` at the table of the binary of record. -/
theorem symbolAddr_eq (l : Kraken.Label) : symbolAddr l = symbolAddrIn Binary.symbols l := rfl

/-- **The labels of the binary of record**: a label is the symbol of its name. -/
@[instance_reducible] def Binary.labels : Kraken.Labels := ⟨symbolAddr⟩

end Leap.Bytes
