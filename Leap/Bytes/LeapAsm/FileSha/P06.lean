module

public import Leap.Bytes.LeapAsm.File

/-!
# The SHA-256 of the file, the chunks 768 to 895

Written by `checker/maker/file_lean.py` from `checker/bin/leap-asm`,
sha256 `f00ffb0aad291c9fc285c9c23d96e3ff2b0d7ac0c708f8337fec8017f86976df`. Not to be edited:
`python3 -I -B checker/maker/file_lean.py --check` compares this file with what the script writes.

File 7 of 23. Each theorem says what the hash value is after 16 more chunks of `file` (16 blocks to a
chunk); Lean's kernel checks it by running `Leap.Bytes.Sha256.hashChunks`.
-/

public section

namespace Leap.Bytes.LeapAsm.FileSha

open Leap.Bytes

theorem part48 :
    Sha256.hashChunks file.chunk 16 768
      0x5da3f541275599cf923d368721ec17199304ff4d2f8f7d8ae6a182ed02936628 =
      0xe82e0ebaa8051ee53111e5d3994e683fbf1983d7007151e6227598a2343db165 := by
  decide +kernel

theorem part49 :
    Sha256.hashChunks file.chunk 16 784
      0xe82e0ebaa8051ee53111e5d3994e683fbf1983d7007151e6227598a2343db165 =
      0x98761525d4abf7eed95168d6b75e3cc88769375785c924ce039def60654a0931 := by
  decide +kernel

theorem part50 :
    Sha256.hashChunks file.chunk 16 800
      0x98761525d4abf7eed95168d6b75e3cc88769375785c924ce039def60654a0931 =
      0x542d03a64c656e51dd1367be4da7f77f34a2b04c8956569684b0f9d95b7d1599 := by
  decide +kernel

theorem part51 :
    Sha256.hashChunks file.chunk 16 816
      0x542d03a64c656e51dd1367be4da7f77f34a2b04c8956569684b0f9d95b7d1599 =
      0x0e5bf2502372bfa5b776a3698908a7de49ed7310f85838345f1fef234ec61f69 := by
  decide +kernel

theorem part52 :
    Sha256.hashChunks file.chunk 16 832
      0x0e5bf2502372bfa5b776a3698908a7de49ed7310f85838345f1fef234ec61f69 =
      0x00009d2f941c48e56ba1da4f09f9629a9775a9e8732351dcdbb63a4a794ff6d3 := by
  decide +kernel

theorem part53 :
    Sha256.hashChunks file.chunk 16 848
      0x00009d2f941c48e56ba1da4f09f9629a9775a9e8732351dcdbb63a4a794ff6d3 =
      0x1d482ecefbc812ddc0098f0829fb92ddaf08d478543670e6268a7f5a8cdc3ff2 := by
  decide +kernel

theorem part54 :
    Sha256.hashChunks file.chunk 16 864
      0x1d482ecefbc812ddc0098f0829fb92ddaf08d478543670e6268a7f5a8cdc3ff2 =
      0x61797ae16649fd1d9ba5aa3f707c021d701643e339041a5eae8226bf13a4712b := by
  decide +kernel

theorem part55 :
    Sha256.hashChunks file.chunk 16 880
      0x61797ae16649fd1d9ba5aa3f707c021d701643e339041a5eae8226bf13a4712b =
      0x25afc9d3511ca116e48f175789bc47840396a736d09ec98b19118b10cf29ec1f := by
  decide +kernel

end Leap.Bytes.LeapAsm.FileSha
