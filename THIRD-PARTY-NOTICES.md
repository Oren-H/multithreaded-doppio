# Third-party material in the export of the proofs

The export of the proofs (`proof.ndjson`, `VERIFY.md`) is closed under dependencies. Besides the proofs it holds, as
terms of the Lean kernel, the declarations of three public projects that the statements and the proofs use. They were
read from a build of those sources and written in the export format unchanged; each stays under its own licence.

| Project | In the export | Licence | Copy of the licence |
|---|---:|---|---|
| Lean 4, release v4.36.0 (https://github.com/leanprover/lean4): its libraries `Init` and `Std` | 13,292 declarations | Apache License 2.0 | `LICENSES/Lean-LICENSE` |
| con-leche at commit `0cc8c865ade2fa816108de13383d024f3fffac2d` (https://github.com/leanprover/con-leche) | 10,245 declarations | Apache License 2.0 | `LICENSES/con-leche-LICENSE` |
| Kraken at commit `5d7685b828054c8e13c46061889c62ba64091da6` (https://github.com/AeneasVerif/kraken) | 1,713 declarations | MIT License, Copyright (c) 2026 AeneasVerif | `LICENSES/Kraken-LICENSE` |

The other 168,413 declarations of the export are this work's: the statements' own definitions and the proofs.

Files of public projects that are in this folder as files: con-leche's four pin files under
`assembly/harness/pins/`, copied unchanged, with their licence (`assembly/harness/pins/LICENSE`, Apache License 2.0)
and a note of origin (`assembly/harness/pins/ORIGIN.md`); the binary embeds them.

The export was written by an exporter derived from `leanexport` of Lean 4 (Apache License 2.0).
