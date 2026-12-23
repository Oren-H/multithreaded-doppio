module

public import Kraken.X64.Syntax
public import ConLecheX86Text.Version14
public import Leap.Start.Text

/-!
# The two texts that the binary was linked from

The names under which the proofs about the bytes know the checker's text and the start code.

Written by `checker/maker/bytes_layer.py`; not to be edited.
-/

@[expose] public section

namespace Leap.Bytes.Binary

open Kraken.X64

/-- The checker's code. -/
noncomputable abbrev checkerCode : Program := ConLecheX86.Text.Version14.code

/-- The checker's tables. -/
noncomputable abbrev checkerRodata : Program := ConLecheX86.Text.Version14.rodata

/-- The start code. -/
noncomputable abbrev startCode : Program := ConLecheX86.Text.Start.code

/-- The tables of the start code. -/
noncomputable abbrev startTables : Program := ConLecheX86.Text.Start.rodata

end Leap.Bytes.Binary
