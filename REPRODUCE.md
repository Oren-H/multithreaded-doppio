# Reproduce

From a fresh clone to the final check:

```
./check.sh
```

builds everything from nothing, reads the statement, exports the theorem and has con-leche and Leap check the export.
`VERIFY.md` says what it needs, what each step establishes, and the time and memory it took where we ran it. The build
alone is `lake build`; the binary is made again by the command in `VERIFY.md` under "The binary".

Before this tree goes out, the project checks the same files with a gate of its own; that gate and the record of its
check lie in a folder `gate/` of the proof repository, which is not part of the public one.
