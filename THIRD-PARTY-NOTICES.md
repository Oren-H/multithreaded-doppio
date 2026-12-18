# Third-party material in the export of the proofs

The export of the proofs (`proof.ndjson`, `VERIFY.md`) is closed under dependencies. Besides the proofs it holds, as
terms of the Lean kernel, the declarations of three public projects that the statements and the proofs use. They were
read from a build of those sources and written in the export format unchanged; each stays under its own licence.

| Project | In the export | Licence | Copy of the licence |
|---|---:|---|---|
| Lean 4, release v4.36.0 (https://github.com/leanprover/lean4): its libraries `Init` and `Std` | 13,308 declarations | Apache License 2.0 | `LICENSES/Lean-LICENSE` |
| con-leche at commit `0cc8c865ade2fa816108de13383d024f3fffac2d` (https://github.com/leanprover/con-leche) | 10,421 declarations | Apache License 2.0 | `LICENSES/con-leche-LICENSE` |
| Kraken at commit `5d7685b828054c8e13c46061889c62ba64091da6` (https://github.com/AeneasVerif/kraken) | 1,713 declarations | MIT License, Copyright (c) 2026 AeneasVerif | `LICENSES/Kraken-LICENSE` |

The other 182,274 declarations of the export are this work's: the statements' own definitions and the proofs.

Material of public projects that is in this repository as a file: con-leche's pin data. The assembly file
`checker/asm/pn_data.s` holds, as data lines, the bytes of con-leche's four pin files (`pins/` of con-leche at the
commit above, in the order of its `natOpPinSets`), each after its byte length as one 8-byte little-endian word;
`checker/maker/PIN-DATA.tsv` records their length and sha256. They are under con-leche's licence (Apache License
2.0, `LICENSES/con-leche-LICENSE`); the binary holds them.

The export was written by an exporter derived from `leanexport` of Lean 4 (Apache License 2.0).
