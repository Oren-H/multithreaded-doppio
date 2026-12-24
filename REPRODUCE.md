# Reproduce

From a fresh clone to the final check:

```
./check.sh
```

builds everything from nothing, reads the statement, exports the theorem and has con-leche and Doppio check the export.
`VERIFY.md` says what it needs and what each step establishes. The build alone is `lake build`; the binary is made
again by the command in `VERIFY.md` under "The binary".

The project checks the same files with a gate of its own as well. That gate is a folder `gate/` of the proof
repository, which is not part of the public one.
