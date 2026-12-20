module

public import Leap.Bytes.LeapAsm.File

/-!
# The SHA-256 of the file, the chunks 1536 to 1663

Written by `checker/maker/file_lean.py` from `checker/bin/leap-asm`,
sha256 `f00ffb0aad291c9fc285c9c23d96e3ff2b0d7ac0c708f8337fec8017f86976df`. Not to be edited:
`python3 -I -B checker/maker/file_lean.py --check` compares this file with what the script writes.

File 13 of 23. Each theorem says what the hash value is after 16 more chunks of `file` (16 blocks to a
chunk); Lean's kernel checks it by running `Leap.Bytes.Sha256.hashChunks`.
-/

public section

namespace Leap.Bytes.LeapAsm.FileSha

open Leap.Bytes

theorem part96 :
    Sha256.hashChunks file.chunk 16 1536
      0x0a1bcbc5147a337df6ab0b4cc7d681f27d5755cf591a7202218adf03339a8b67 =
      0x47a3f6a9b1a4b05056bf11b4ba052182bd7ccebfbb9d5cd8d1d59ff62ba15d16 := by
  decide +kernel

theorem part97 :
    Sha256.hashChunks file.chunk 16 1552
      0x47a3f6a9b1a4b05056bf11b4ba052182bd7ccebfbb9d5cd8d1d59ff62ba15d16 =
      0x12956e08de62711759805968217d5c1efdfa07643ae49f57f1de6e504d20bf60 := by
  decide +kernel

theorem part98 :
    Sha256.hashChunks file.chunk 16 1568
      0x12956e08de62711759805968217d5c1efdfa07643ae49f57f1de6e504d20bf60 =
      0x6e42b0db7a28ab74adcf3fb6dd85147539ed65243b01de852b32165f5815483f := by
  decide +kernel

theorem part99 :
    Sha256.hashChunks file.chunk 16 1584
      0x6e42b0db7a28ab74adcf3fb6dd85147539ed65243b01de852b32165f5815483f =
      0x57828a7c1175d146bbb8628f76f037cc4326143c9fa6b8c3f9f278691849b3bd := by
  decide +kernel

theorem part100 :
    Sha256.hashChunks file.chunk 16 1600
      0x57828a7c1175d146bbb8628f76f037cc4326143c9fa6b8c3f9f278691849b3bd =
      0x64cb10e34672362059be26becda7a54c7a0c2ddf1deb1cbd5e5d3ad82b6c483d := by
  decide +kernel

theorem part101 :
    Sha256.hashChunks file.chunk 16 1616
      0x64cb10e34672362059be26becda7a54c7a0c2ddf1deb1cbd5e5d3ad82b6c483d =
      0x4e7c0ca3d9de3750549233185c40d91332e79e0408cef6e6cb4fcdaf0e68d505 := by
  decide +kernel

theorem part102 :
    Sha256.hashChunks file.chunk 16 1632
      0x4e7c0ca3d9de3750549233185c40d91332e79e0408cef6e6cb4fcdaf0e68d505 =
      0xe3ba8c7a2992b6ab711c23823ee9548292072aa2500019fe73d239febfeee290 := by
  decide +kernel

theorem part103 :
    Sha256.hashChunks file.chunk 16 1648
      0xe3ba8c7a2992b6ab711c23823ee9548292072aa2500019fe73d239febfeee290 =
      0x0282baa64be87e1f911ace5d4d233ad9d7be69dbf280440f9fe971e4090e59d8 := by
  decide +kernel

end Leap.Bytes.LeapAsm.FileSha
