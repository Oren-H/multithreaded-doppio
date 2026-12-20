module

public import Leap.Bytes.Binary.File

/-!
# The SHA-256 of the file, the chunks 1408 to 1535

Written by `checker/maker/file_lean.py` from `checker/bin/leap`,
sha256 `287a0f1d4ebb4363391d1501699422317b9c301a72bf23f06031b6fb4b1b4aa5`. Not to be edited:
`python3 -I -B checker/maker/file_lean.py --check` compares this file with what the script writes.

File 12 of 23. Each theorem says what the hash value is after 16 more chunks of `file` (16 blocks to a
chunk); Lean's kernel checks it by running `Leap.Bytes.Sha256.hashChunks`.
-/

public section

namespace Leap.Bytes.Binary.FileSha

open Leap.Bytes

theorem part88 :
    Sha256.hashChunks file.chunk 16 1408
      0x757cb3b7d729607d002d492f9a2d91a6714579125039c3945bf47bda44d3792d =
      0xc11e9211ebbd33553f4a65f1357459a51da52cd978fdbad9b5d6820ac37b06a1 := by
  decide +kernel

theorem part89 :
    Sha256.hashChunks file.chunk 16 1424
      0xc11e9211ebbd33553f4a65f1357459a51da52cd978fdbad9b5d6820ac37b06a1 =
      0x8087bf4fea0e718d839ee984c50bc4a361e459bc27f797fe986a170e06d999dd := by
  decide +kernel

theorem part90 :
    Sha256.hashChunks file.chunk 16 1440
      0x8087bf4fea0e718d839ee984c50bc4a361e459bc27f797fe986a170e06d999dd =
      0x5616f98cce2cbb9903b60169786e177b1e2aab8fd72eabcb60e42f87d85b3ffd := by
  decide +kernel

theorem part91 :
    Sha256.hashChunks file.chunk 16 1456
      0x5616f98cce2cbb9903b60169786e177b1e2aab8fd72eabcb60e42f87d85b3ffd =
      0x470429d63a2033b2c2deface3f2e534c6974c9a031d458685a6ba0054f6ed5b0 := by
  decide +kernel

theorem part92 :
    Sha256.hashChunks file.chunk 16 1472
      0x470429d63a2033b2c2deface3f2e534c6974c9a031d458685a6ba0054f6ed5b0 =
      0x3affed4f4510f39a9e99a2bcb60315beb0a45b516615efdad1fb401d6237c5c2 := by
  decide +kernel

theorem part93 :
    Sha256.hashChunks file.chunk 16 1488
      0x3affed4f4510f39a9e99a2bcb60315beb0a45b516615efdad1fb401d6237c5c2 =
      0x994a9dd477f94e298b415421abecf4f2f9cabb03bddeb811c19518aa3dc32615 := by
  decide +kernel

theorem part94 :
    Sha256.hashChunks file.chunk 16 1504
      0x994a9dd477f94e298b415421abecf4f2f9cabb03bddeb811c19518aa3dc32615 =
      0x35504420907f7e7cb44219ad07a3168fb6b00217b9a65fdf8cad7cb7944bea44 := by
  decide +kernel

theorem part95 :
    Sha256.hashChunks file.chunk 16 1520
      0x35504420907f7e7cb44219ad07a3168fb6b00217b9a65fdf8cad7cb7944bea44 =
      0xd271bb8f72667aee315c60532018436ae1920ced6609e106fc439920e9c364b0 := by
  decide +kernel

end Leap.Bytes.Binary.FileSha
