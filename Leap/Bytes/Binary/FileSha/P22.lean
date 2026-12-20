module

public import Leap.Bytes.Binary.File

/-!
# The SHA-256 of the file, the chunks 2816 to 2913

Written by `checker/maker/file_lean.py` from `checker/bin/leap`,
sha256 `287a0f1d4ebb4363391d1501699422317b9c301a72bf23f06031b6fb4b1b4aa5`. Not to be edited:
`python3 -I -B checker/maker/file_lean.py --check` compares this file with what the script writes.

File 23 of 23. Each theorem says what the hash value is after 16 more chunks of `file` (16 blocks to a
chunk); Lean's kernel checks it by running `Leap.Bytes.Sha256.hashChunks`.
-/

public section

namespace Leap.Bytes.Binary.FileSha

open Leap.Bytes

theorem part176 :
    Sha256.hashChunks file.chunk 16 2816
      0x7cada967973805ee61ee3012c698c49ba2a20b4f48926cf82aca17520ae6ddcc =
      0x88db2a61c10b80eb4bcfe169dd49f3ae472d892db37cf302c4f097f0d6f56d64 := by
  decide +kernel

theorem part177 :
    Sha256.hashChunks file.chunk 16 2832
      0x88db2a61c10b80eb4bcfe169dd49f3ae472d892db37cf302c4f097f0d6f56d64 =
      0xd7fead8c925c77c8f9e10145d1870d3c46220b524e4954deaca559fad281d899 := by
  decide +kernel

theorem part178 :
    Sha256.hashChunks file.chunk 16 2848
      0xd7fead8c925c77c8f9e10145d1870d3c46220b524e4954deaca559fad281d899 =
      0xbf41d10014fa0dd7afc0c7ab5875b12f7219aac7de361539eb7e9d42f6cc6a3a := by
  decide +kernel

theorem part179 :
    Sha256.hashChunks file.chunk 16 2864
      0xbf41d10014fa0dd7afc0c7ab5875b12f7219aac7de361539eb7e9d42f6cc6a3a =
      0x472eb496d8261a59b4f231c1ab80c5e5bae174fcd1773c9eea2fa732ca5d3c8b := by
  decide +kernel

theorem part180 :
    Sha256.hashChunks file.chunk 16 2880
      0x472eb496d8261a59b4f231c1ab80c5e5bae174fcd1773c9eea2fa732ca5d3c8b =
      0x2eb79eb5e435a48604095ca9e89eeb0692f95380d8c2a6d591dad06808088aed := by
  decide +kernel

theorem part181 :
    Sha256.hashChunks file.chunk 16 2896
      0x2eb79eb5e435a48604095ca9e89eeb0692f95380d8c2a6d591dad06808088aed =
      0xea706048c98f1e64e29fb494f0909ef630cfc17848923420f296be264838a7b6 := by
  decide +kernel

theorem part182 :
    Sha256.hashChunks file.chunk 2 2912
      0xea706048c98f1e64e29fb494f0909ef630cfc17848923420f296be264838a7b6 =
      0x397360e30ad3ac6cb98f29d7ebcd8b2917817ce6b623664386202a985dc75ab4 := by
  decide +kernel

end Leap.Bytes.Binary.FileSha
