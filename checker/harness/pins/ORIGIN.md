# Origin of the pin files

Copied unchanged from con-leche (https://github.com/leanprover/con-leche, Apache License 2.0, `LICENSE` beside this
file) at commit `0cc8c865ade2fa816108de13383d024f3fffac2d`. They are con-leche's own pin dumps, in the order of
con-leche's `natOpPinSets`. The harness embeds them (`pins.S`) as the default pin buffer: each file preceded by its
byte length as one 64-bit little-endian word, concatenated, nothing else.

| Order | File | sha256 |
|---|---|---|
| 1 | leanprover-lean4-nightly-nightly-2026-11-16.json | d190e991221cf0f99def728e1d70ff3cba059ac6b5304b0e1ed893242b049908 |
| 2 | leanprover-lean4-nightly-nightly-2026-09-10.json | 5d203b71ae962b39ad94c186e05360655aab2eb8ee65d81505016645e162f0e3 |
| 3 | leanprover-lean4-v4.34.0-rc2.json | 79020ca8f352ae1a9b81c03caa7658a9a1a6d3ceeef145cac86ff4b5fc8efdbb |
| 4 | leanprover-lean4-v4.33.0.json | d47e79b548dd7b8fd9f180b1960ed75f4d44270bcf9d71ca60edc497e49245b1 |
