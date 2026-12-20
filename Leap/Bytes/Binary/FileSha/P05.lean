module

public import Leap.Bytes.Binary.File

/-!
# The SHA-256 of the file, the chunks 640 to 767

Written by `checker/maker/file_lean.py` from `checker/bin/leap`,
sha256 `287a0f1d4ebb4363391d1501699422317b9c301a72bf23f06031b6fb4b1b4aa5`. Not to be edited:
`python3 -I -B checker/maker/file_lean.py --check` compares this file with what the script writes.

File 6 of 23. Each theorem says what the hash value is after 16 more chunks of `file` (16 blocks to a
chunk); Lean's kernel checks it by running `Leap.Bytes.Sha256.hashChunks`.
-/

public section

namespace Leap.Bytes.Binary.FileSha

open Leap.Bytes

theorem part40 :
    Sha256.hashChunks file.chunk 16 640
      0xc9aed7c5605fb58de1a5fe7cf8abdd26f78f08ad0ae512f7f5b1c8252207c2a6 =
      0x7c7a10cd8e5e04a87ac02c1cb3632ec178831969716dcd1f4d9430412c2b69e2 := by
  decide +kernel

theorem part41 :
    Sha256.hashChunks file.chunk 16 656
      0x7c7a10cd8e5e04a87ac02c1cb3632ec178831969716dcd1f4d9430412c2b69e2 =
      0x4990a2d03028c7a050af93fba4eb274ff8303680680b9c82d3e5710ac2ce1b75 := by
  decide +kernel

theorem part42 :
    Sha256.hashChunks file.chunk 16 672
      0x4990a2d03028c7a050af93fba4eb274ff8303680680b9c82d3e5710ac2ce1b75 =
      0xb30a374b9181f2fbf8c66c5321f0010e3fe4207e78c7c85a31d1fdd8c5dc0286 := by
  decide +kernel

theorem part43 :
    Sha256.hashChunks file.chunk 16 688
      0xb30a374b9181f2fbf8c66c5321f0010e3fe4207e78c7c85a31d1fdd8c5dc0286 =
      0x5828da38b47f4cb811be8c2e89b8b6d2e001217f8fd0710b871fd3e0bf12bf52 := by
  decide +kernel

theorem part44 :
    Sha256.hashChunks file.chunk 16 704
      0x5828da38b47f4cb811be8c2e89b8b6d2e001217f8fd0710b871fd3e0bf12bf52 =
      0x1cf5394e7d57b3e51b871e869877ef979fc6eede863bfa65d4bf9de855135a50 := by
  decide +kernel

theorem part45 :
    Sha256.hashChunks file.chunk 16 720
      0x1cf5394e7d57b3e51b871e869877ef979fc6eede863bfa65d4bf9de855135a50 =
      0x6a90a9ae208cc277d8a4ff3a5fa7ed617b68c3b35e47e345786d99ad71beb5f2 := by
  decide +kernel

theorem part46 :
    Sha256.hashChunks file.chunk 16 736
      0x6a90a9ae208cc277d8a4ff3a5fa7ed617b68c3b35e47e345786d99ad71beb5f2 =
      0x14f88cdd9eb6acfbf7f7423e9e106d4414f99f6ea3b0407963e09a3b9b220ef5 := by
  decide +kernel

theorem part47 :
    Sha256.hashChunks file.chunk 16 752
      0x14f88cdd9eb6acfbf7f7423e9e106d4414f99f6ea3b0407963e09a3b9b220ef5 =
      0x21c60dc1e5e0c585e918ad2f64fcd83c46b7df065447ddcb958dbc9d0d700251 := by
  decide +kernel

end Leap.Bytes.Binary.FileSha
