module

public import Leap.Bytes.LeapAsm.File

/-!
# The SHA-256 of the file, the chunks 1664 to 1791

Written by `checker/maker/file_lean.py` from `checker/bin/leap-asm`,
sha256 `f00ffb0aad291c9fc285c9c23d96e3ff2b0d7ac0c708f8337fec8017f86976df`. Not to be edited:
`python3 -I -B checker/maker/file_lean.py --check` compares this file with what the script writes.

File 14 of 23. Each theorem says what the hash value is after 16 more chunks of `file` (16 blocks to a
chunk); Lean's kernel checks it by running `Leap.Bytes.Sha256.hashChunks`.
-/

public section

namespace Leap.Bytes.LeapAsm.FileSha

open Leap.Bytes

theorem part104 :
    Sha256.hashChunks file.chunk 16 1664
      0x0282baa64be87e1f911ace5d4d233ad9d7be69dbf280440f9fe971e4090e59d8 =
      0x33abe7bbd69c1f0088861d2ad51f9421e8b1bb93ac8eb99c1814609670a10c13 := by
  decide +kernel

theorem part105 :
    Sha256.hashChunks file.chunk 16 1680
      0x33abe7bbd69c1f0088861d2ad51f9421e8b1bb93ac8eb99c1814609670a10c13 =
      0x9fbf70ff953b720d395beeb4f26a05b62d88d1a252c69f526b7445f0b680d0e7 := by
  decide +kernel

theorem part106 :
    Sha256.hashChunks file.chunk 16 1696
      0x9fbf70ff953b720d395beeb4f26a05b62d88d1a252c69f526b7445f0b680d0e7 =
      0x880a9c74930fc5a509db0b289f630694500f31c34748d5ccaf31a05d5d7d5667 := by
  decide +kernel

theorem part107 :
    Sha256.hashChunks file.chunk 16 1712
      0x880a9c74930fc5a509db0b289f630694500f31c34748d5ccaf31a05d5d7d5667 =
      0xb46d018920c7938be7c1459d7c50b5a8a1be4fea75b32fb35f62bc430134685b := by
  decide +kernel

theorem part108 :
    Sha256.hashChunks file.chunk 16 1728
      0xb46d018920c7938be7c1459d7c50b5a8a1be4fea75b32fb35f62bc430134685b =
      0x75cf0b29a7085537b1ad250c86483782df83454522ca468ad2a0c41e79cfb524 := by
  decide +kernel

theorem part109 :
    Sha256.hashChunks file.chunk 16 1744
      0x75cf0b29a7085537b1ad250c86483782df83454522ca468ad2a0c41e79cfb524 =
      0xf900e4fc7c5eb323f95b105763e6e64c8b9d782f85a55c64a6a96f3fb2e6534f := by
  decide +kernel

theorem part110 :
    Sha256.hashChunks file.chunk 16 1760
      0xf900e4fc7c5eb323f95b105763e6e64c8b9d782f85a55c64a6a96f3fb2e6534f =
      0xda5674398d78c34484dc2eb191bada3f705bba97b7a6acec207210a4a8b1f6ae := by
  decide +kernel

theorem part111 :
    Sha256.hashChunks file.chunk 16 1776
      0xda5674398d78c34484dc2eb191bada3f705bba97b7a6acec207210a4a8b1f6ae =
      0xe15eaa498fd4e48a33cdbd096cbedd0910189d14d2dbdc0735c7361d77994208 := by
  decide +kernel

end Leap.Bytes.LeapAsm.FileSha
