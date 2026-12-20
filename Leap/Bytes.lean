module

public import Leap.Bytes.Theorems
public import Leap.Bytes.Meaning
public import Leap.Bytes.LeapAsm.Theorems

/-!
# The bytes of the binaries

`lake build Leap.Bytes` checks the theorems of `Leap/Bytes/Theorems.lean` (the two written sections of
`checker/bin/leap`, read back, are the program the theorems of `Challenge.lean` are about), of
`Leap/Bytes/Meaning.lean` (replacing the labels of an instruction by their addresses keeps its meaning) and of
`Leap/Bytes/LeapAsm/Theorems.lean` (the four sections of `checker/bin/leap-asm`, read back, are that program, the
start code and the six system-call routines). `Leap/Bytes/README.md` describes the files; `checker/bytes.sh` runs
every check.
-/
