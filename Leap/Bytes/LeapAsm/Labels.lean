module

public import Leap.Bytes.Labels
public import Leap.Bytes.LeapAsm.Symbols

/-!
# The labels of the binary `leap-asm`: its symbols

`LeapAsm.labels` gives a label the address of the symbol of that name in the symbol table of
`checker/bin/leap-asm` (`Leap/Bytes/LeapAsm/Symbols.lean`): the symbols of its four sections, those of the start
code and of the six system-call routines (`.text`, `.rodata`) and those of the checker (`.hand.text`,
`.hand.rodata`). It is the one `Kraken.Labels` of the theorems of `Leap/Bytes/LeapAsm/Theorems.lean`, for all four
sections. As for the binary of record, what the theorems say does not rest on the table being right: `Holds` asks
of every label of a text that its address here is the address the layout reaches.
-/

@[expose] public section

namespace Leap.Bytes

/-- **The labels of the binary `leap-asm`**: a label is the symbol of its name. -/
@[instance_reducible] def LeapAsm.labels : Kraken.Labels := ⟨symbolAddrIn LeapAsm.symbols⟩

end Leap.Bytes
