module

public import Leap.Bytes.Binary.File

/-!
# The SHA-256 of the file, the chunks 256 to 383

Written by `checker/maker/file_lean.py` from `checker/bin/leap`,
sha256 `287a0f1d4ebb4363391d1501699422317b9c301a72bf23f06031b6fb4b1b4aa5`. Not to be edited:
`python3 -I -B checker/maker/file_lean.py --check` compares this file with what the script writes.

File 3 of 23. Each theorem says what the hash value is after 16 more chunks of `file` (16 blocks to a
chunk); Lean's kernel checks it by running `Leap.Bytes.Sha256.hashChunks`.
-/

public section

namespace Leap.Bytes.Binary.FileSha

open Leap.Bytes

theorem part16 :
    Sha256.hashChunks file.chunk 16 256
      0xcc0bb4bd57748ceadb0ecf51b1c61b047b280662cdd69863f84d1afa5cca016e =
      0x1b795cc0f2067105ca65875e8e265a8557602b50c8a9233bc23d2060f6adc15c := by
  decide +kernel

theorem part17 :
    Sha256.hashChunks file.chunk 16 272
      0x1b795cc0f2067105ca65875e8e265a8557602b50c8a9233bc23d2060f6adc15c =
      0xd07418aaae9b39f174f075618ed771b0f629c1b6f7881bcf4a99fb58b080b0e8 := by
  decide +kernel

theorem part18 :
    Sha256.hashChunks file.chunk 16 288
      0xd07418aaae9b39f174f075618ed771b0f629c1b6f7881bcf4a99fb58b080b0e8 =
      0xbde47e772eed8d38c78e81219433da069b2bad5892fb7acc1f503f361ec31b31 := by
  decide +kernel

theorem part19 :
    Sha256.hashChunks file.chunk 16 304
      0xbde47e772eed8d38c78e81219433da069b2bad5892fb7acc1f503f361ec31b31 =
      0x1e0703d2ec9f0006fa482eeb66808cc47aea4eed3279bf3244a0c2267a8da439 := by
  decide +kernel

theorem part20 :
    Sha256.hashChunks file.chunk 16 320
      0x1e0703d2ec9f0006fa482eeb66808cc47aea4eed3279bf3244a0c2267a8da439 =
      0xdbc56538c35ee88d11b30e7d1ff26f512237139a98b6678c5b5723c1b7537fa9 := by
  decide +kernel

theorem part21 :
    Sha256.hashChunks file.chunk 16 336
      0xdbc56538c35ee88d11b30e7d1ff26f512237139a98b6678c5b5723c1b7537fa9 =
      0xa0ca432a74b4c1c63bb43c37dc0562dde3ad8b8e9046e955e479a979f3648dde := by
  decide +kernel

theorem part22 :
    Sha256.hashChunks file.chunk 16 352
      0xa0ca432a74b4c1c63bb43c37dc0562dde3ad8b8e9046e955e479a979f3648dde =
      0x9c9fc9479c949d1c3d3b3fe166a2f54126e8d761532ae92da2063538a9cf6466 := by
  decide +kernel

theorem part23 :
    Sha256.hashChunks file.chunk 16 368
      0x9c9fc9479c949d1c3d3b3fe166a2f54126e8d761532ae92da2063538a9cf6466 =
      0xead754af291f5c532caae3d7624ff42627704dae902fcac70224da94543bc6cd := by
  decide +kernel

end Leap.Bytes.Binary.FileSha
