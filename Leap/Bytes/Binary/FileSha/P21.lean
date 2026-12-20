module

public import Leap.Bytes.Binary.File

/-!
# The SHA-256 of the file, the chunks 2688 to 2815

Written by `checker/maker/file_lean.py` from `checker/bin/leap`,
sha256 `287a0f1d4ebb4363391d1501699422317b9c301a72bf23f06031b6fb4b1b4aa5`. Not to be edited:
`python3 -I -B checker/maker/file_lean.py --check` compares this file with what the script writes.

File 22 of 23. Each theorem says what the hash value is after 16 more chunks of `file` (16 blocks to a
chunk); Lean's kernel checks it by running `Leap.Bytes.Sha256.hashChunks`.
-/

public section

namespace Leap.Bytes.Binary.FileSha

open Leap.Bytes

theorem part168 :
    Sha256.hashChunks file.chunk 16 2688
      0xd6bc441f859b130e912e872fcf7fb85c75546e67e9ce07bd6b1a2aae6d58bbd5 =
      0x225e1f35a323a315d8bc7d749c1b9a97dfbc0470b9a2264d27e71f34fd8d1036 := by
  decide +kernel

theorem part169 :
    Sha256.hashChunks file.chunk 16 2704
      0x225e1f35a323a315d8bc7d749c1b9a97dfbc0470b9a2264d27e71f34fd8d1036 =
      0x8e2626d52663ddd2d77bd077da59e4998147b2058b8d45ff78a32dfbfbe96606 := by
  decide +kernel

theorem part170 :
    Sha256.hashChunks file.chunk 16 2720
      0x8e2626d52663ddd2d77bd077da59e4998147b2058b8d45ff78a32dfbfbe96606 =
      0x9a78bc4d6ed54597fe183ad36bfab4c3ee95ee299e6822655f669639a17976ad := by
  decide +kernel

theorem part171 :
    Sha256.hashChunks file.chunk 16 2736
      0x9a78bc4d6ed54597fe183ad36bfab4c3ee95ee299e6822655f669639a17976ad =
      0x94c2e5ccc85f90ad51eaa1d7f5aa83fb44314094f6a0f4c88ebb772ef782316f := by
  decide +kernel

theorem part172 :
    Sha256.hashChunks file.chunk 16 2752
      0x94c2e5ccc85f90ad51eaa1d7f5aa83fb44314094f6a0f4c88ebb772ef782316f =
      0xce010540ef140afb51d36dc02bf43902a7bdf245d4b93c678965ba5faf1159ed := by
  decide +kernel

theorem part173 :
    Sha256.hashChunks file.chunk 16 2768
      0xce010540ef140afb51d36dc02bf43902a7bdf245d4b93c678965ba5faf1159ed =
      0xe6f452f7f0b79a2d3103f8aed852be67b09dbefc65144d5e95d5346a5b4af207 := by
  decide +kernel

theorem part174 :
    Sha256.hashChunks file.chunk 16 2784
      0xe6f452f7f0b79a2d3103f8aed852be67b09dbefc65144d5e95d5346a5b4af207 =
      0x91f97611e318806af0c5df1021c0e2ed658b62f9c653fbccd93857954f88f1b8 := by
  decide +kernel

theorem part175 :
    Sha256.hashChunks file.chunk 16 2800
      0x91f97611e318806af0c5df1021c0e2ed658b62f9c653fbccd93857954f88f1b8 =
      0x7cada967973805ee61ee3012c698c49ba2a20b4f48926cf82aca17520ae6ddcc := by
  decide +kernel

end Leap.Bytes.Binary.FileSha
