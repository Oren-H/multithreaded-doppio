module

public import Leap.Bytes.Theorems
public import Leap.Bytes.Meaning

/-!
# The bytes of the binary of record

`lake build Leap.Bytes` checks the theorems of `Leap/Bytes/Theorems.lean` (the two written sections of
`checker/bin/leap`, read back, are the program the theorems of `Challenge.lean` are about) and of
`Leap/Bytes/Meaning.lean` (replacing the labels of an instruction by their addresses keeps its meaning).
`Leap/Bytes/README.md` describes the files; `checker/bytes.sh` runs every check.
-/
