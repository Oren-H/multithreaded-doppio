# Third-party material in this repository

Six public projects are used here. This page says what of each is in the repository as a file, and what is only
fetched or built.

| Project | What is here | Licence |
|---|---|---|
| con-leche (https://github.com/leanprover/con-leche), commit `e3f386afa3429c9cae6e8f1280710eb23a120683` | its tables of pinned definitions, as data lines of the assembly file `checker/asm/pn_data.s`, and so in the binary `checker/bin/leap` and in its bytes as Lean data (`Leap/Bytes/Binary/`). The library itself is fetched by Lake and not copied | Apache License 2.0, `LICENSES/con-leche-LICENSE` |
| con-ron (https://github.com/leanprover/con-ron), commit `27711c4d1d27fbde2db91f499705f6bb8f504dde` | parts of the proof of the checker follow its proofs: 71 Lean files name it in a line at their head | Apache License 2.0, `LICENSES/con-ron-LICENSE` |
| con-agua (https://github.com/leanprover/con-agua), commit `1dece27ea7fc485b4aa679bd5d4b24e2f224f69c` | one Lean file of the proof of the checker says in a line at its head that it follows it in part | Apache License 2.0, `LICENSES/con-agua-LICENSE` |
| Batteries (https://github.com/leanprover-community/batteries), commit `b4b25a3886a16daacaf6615c2eea7170a6e8f458` | three Lean files of the proof of the checker hold lemmas or a definition taken over from it; each names it in a line at its head. The library itself is not used | Apache License 2.0, `LICENSES/Batteries-LICENSE` |
| Kraken (https://github.com/AeneasVerif/kraken), commit `5d7685b828054c8e13c46061889c62ba64091da6` | a copy of the commit, `kraken/5d7685b8-lean-4.37.0/`, with two lines of one proof replaced by three so that it builds under Lean 4.37.0; every statement and definition is the commit's. The file `ORIGIN` there has the SHA-256 of every file; the change alone is `footing/kraken-5d7685b8-lean-4.37.0.diff` | MIT License, Copyright (c) 2026 AeneasVerif, `LICENSES/Kraken-LICENSE` |
| Lean 4 (https://github.com/leanprover/lean4), release v4.37.0 | nothing; elan installs it | Apache License 2.0, `LICENSES/Lean-LICENSE` |

The export that `check.sh` makes holds declarations of Lean's library, of con-leche and of Kraken as kernel terms. It
is made on your machine and is not part of the repository; whoever passes it on passes these licences on with it.
