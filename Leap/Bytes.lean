module

public import Leap.Bytes.Theorems
public import Leap.Bytes.Meaning
public import Leap.Bytes.LeapAsm.Theorems
public import Leap.Bytes.Binary.FileTheorems
public import Leap.Bytes.LeapAsm.FileTheorems
public import Leap.Bytes.FileSegment

/-!
# The bytes of the binaries

`lake build Leap.Bytes` checks the theorems of `Leap/Bytes/Theorems.lean` (the two written sections of
`checker/bin/leap`, read back, are the program the theorems of `Challenge.lean` are about), of
`Leap/Bytes/Meaning.lean` (replacing the labels of an instruction by their addresses keeps its meaning) and of
`Leap/Bytes/LeapAsm/Theorems.lean` (the four sections of `checker/bin/leap-asm`, read back, are that program, the
start code and the six system-call routines). `Leap/Bytes/README.md` describes the files; `checker/bytes.sh` runs
every check.

It also checks that the data files of the sections are the two files: `Leap/Bytes/Binary/FileTheorems.lean` and
`Leap/Bytes/LeapAsm/FileTheorems.lean` (the bytes Lean holds of each binary have the file's SHA-256, and each
section is a loaded segment of the file by the file's own program headers) and `Leap/Bytes/FileSegment.lean` (a
byte of a section that is a segment is the byte of the file at the segment's offset). `Leap/Bytes/FILE.md`
describes these; `checker/file.sh` runs their checks.
-/
