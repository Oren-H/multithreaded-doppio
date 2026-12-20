module

public import Leap.Bytes.LeapAsm.File

/-!
# The SHA-256 of the file, the chunks 2816 to 2915

Written by `checker/maker/file_lean.py` from `checker/bin/leap-asm`,
sha256 `f00ffb0aad291c9fc285c9c23d96e3ff2b0d7ac0c708f8337fec8017f86976df`. Not to be edited:
`python3 -I -B checker/maker/file_lean.py --check` compares this file with what the script writes.

File 23 of 23. Each theorem says what the hash value is after 16 more chunks of `file` (16 blocks to a
chunk); Lean's kernel checks it by running `Leap.Bytes.Sha256.hashChunks`.
-/

public section

namespace Leap.Bytes.LeapAsm.FileSha

open Leap.Bytes

theorem part176 :
    Sha256.hashChunks file.chunk 16 2816
      0xc534791a5099832c282006f8bd63bce132ca3db734dfc673afeebbdd38129634 =
      0xdd0a1c0055e1df4863b56c6048f0c050239b1520e9b4d3690c7fcf80f95438d3 := by
  decide +kernel

theorem part177 :
    Sha256.hashChunks file.chunk 16 2832
      0xdd0a1c0055e1df4863b56c6048f0c050239b1520e9b4d3690c7fcf80f95438d3 =
      0x3caec7c098d4a4247964e2b29c00a39756ac2e80eb4f5a6bc50cf2bdfb517124 := by
  decide +kernel

theorem part178 :
    Sha256.hashChunks file.chunk 16 2848
      0x3caec7c098d4a4247964e2b29c00a39756ac2e80eb4f5a6bc50cf2bdfb517124 =
      0x579a382b20860016d0d75f6cffdb7e8dd5407ed5ba2c3188298cbcad05be4891 := by
  decide +kernel

theorem part179 :
    Sha256.hashChunks file.chunk 16 2864
      0x579a382b20860016d0d75f6cffdb7e8dd5407ed5ba2c3188298cbcad05be4891 =
      0x4962f2f10e6acd5e800b4431053a422ad37678c4c071f1a46b186d932eb34280 := by
  decide +kernel

theorem part180 :
    Sha256.hashChunks file.chunk 16 2880
      0x4962f2f10e6acd5e800b4431053a422ad37678c4c071f1a46b186d932eb34280 =
      0xe5e81fdb6e788cc3f8d7630723967096552fe0905aaf46c3fa398944ef575c56 := by
  decide +kernel

theorem part181 :
    Sha256.hashChunks file.chunk 16 2896
      0xe5e81fdb6e788cc3f8d7630723967096552fe0905aaf46c3fa398944ef575c56 =
      0xf178c5ec001222eb01ef6a960b311c719de155e89c36e3ba7b052e2b334d3d57 := by
  decide +kernel

theorem part182 :
    Sha256.hashChunks file.chunk 4 2912
      0xf178c5ec001222eb01ef6a960b311c719de155e89c36e3ba7b052e2b334d3d57 =
      0x82373be602fb480a1d3dcc07b0f520099ba42d6c24b598b787a515e800b8b58a := by
  decide +kernel

end Leap.Bytes.LeapAsm.FileSha
