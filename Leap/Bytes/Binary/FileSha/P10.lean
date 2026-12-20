module

public import Leap.Bytes.Binary.File

/-!
# The SHA-256 of the file, the chunks 1280 to 1407

Written by `checker/maker/file_lean.py` from `checker/bin/leap`,
sha256 `287a0f1d4ebb4363391d1501699422317b9c301a72bf23f06031b6fb4b1b4aa5`. Not to be edited:
`python3 -I -B checker/maker/file_lean.py --check` compares this file with what the script writes.

File 11 of 23. Each theorem says what the hash value is after 16 more chunks of `file` (16 blocks to a
chunk); Lean's kernel checks it by running `Leap.Bytes.Sha256.hashChunks`.
-/

public section

namespace Leap.Bytes.Binary.FileSha

open Leap.Bytes

theorem part80 :
    Sha256.hashChunks file.chunk 16 1280
      0x5fa0f738c682f25036ba777716fda63f5595fbaf1efe9ef61090d47eb6d0884b =
      0x5782c029833c9ab499d5c53b8a6ed5f517735dac4cebc0742b88ea0f7dac38c1 := by
  decide +kernel

theorem part81 :
    Sha256.hashChunks file.chunk 16 1296
      0x5782c029833c9ab499d5c53b8a6ed5f517735dac4cebc0742b88ea0f7dac38c1 =
      0xade62219333fabfb3a3c6b2b2f6a5e3d815046186802c30c53cad02177e4b0fd := by
  decide +kernel

theorem part82 :
    Sha256.hashChunks file.chunk 16 1312
      0xade62219333fabfb3a3c6b2b2f6a5e3d815046186802c30c53cad02177e4b0fd =
      0x1b28e7851fd88e3cc83f5251bdf0f26514b90288ea0ec0189676ef37fb1e56cb := by
  decide +kernel

theorem part83 :
    Sha256.hashChunks file.chunk 16 1328
      0x1b28e7851fd88e3cc83f5251bdf0f26514b90288ea0ec0189676ef37fb1e56cb =
      0x6cf509e29a4608cd16988919bbef1fb841d5dfae186e2ddad456ae80ed4b834f := by
  decide +kernel

theorem part84 :
    Sha256.hashChunks file.chunk 16 1344
      0x6cf509e29a4608cd16988919bbef1fb841d5dfae186e2ddad456ae80ed4b834f =
      0x91a21b680cc01a54768935f0f97d42691f7856c3f325dadc90a69aadbb4060d0 := by
  decide +kernel

theorem part85 :
    Sha256.hashChunks file.chunk 16 1360
      0x91a21b680cc01a54768935f0f97d42691f7856c3f325dadc90a69aadbb4060d0 =
      0x1cdfd85e377599b4abf4f174dfe3521dcd70471f102bdc97cfc5cda4994a45ed := by
  decide +kernel

theorem part86 :
    Sha256.hashChunks file.chunk 16 1376
      0x1cdfd85e377599b4abf4f174dfe3521dcd70471f102bdc97cfc5cda4994a45ed =
      0x7b2b4544441e261d3ab2446986e123b75f9cee9c3653024f712bb8742e355089 := by
  decide +kernel

theorem part87 :
    Sha256.hashChunks file.chunk 16 1392
      0x7b2b4544441e261d3ab2446986e123b75f9cee9c3653024f712bb8742e355089 =
      0x757cb3b7d729607d002d492f9a2d91a6714579125039c3945bf47bda44d3792d := by
  decide +kernel

end Leap.Bytes.Binary.FileSha
