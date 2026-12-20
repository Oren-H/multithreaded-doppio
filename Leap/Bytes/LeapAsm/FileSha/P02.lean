module

public import Leap.Bytes.LeapAsm.File

/-!
# The SHA-256 of the file, the chunks 256 to 383

Written by `checker/maker/file_lean.py` from `checker/bin/leap-asm`,
sha256 `f00ffb0aad291c9fc285c9c23d96e3ff2b0d7ac0c708f8337fec8017f86976df`. Not to be edited:
`python3 -I -B checker/maker/file_lean.py --check` compares this file with what the script writes.

File 3 of 23. Each theorem says what the hash value is after 16 more chunks of `file` (16 blocks to a
chunk); Lean's kernel checks it by running `Leap.Bytes.Sha256.hashChunks`.
-/

public section

namespace Leap.Bytes.LeapAsm.FileSha

open Leap.Bytes

theorem part16 :
    Sha256.hashChunks file.chunk 16 256
      0x105987b63887d6b4611cc1277cd21175da2dee1a17a4f816ab94b762e0ac2a08 =
      0xe2c4a326020aec67290c9c18e4b2448a7167c3a3dccb9493d677984a2734ac37 := by
  decide +kernel

theorem part17 :
    Sha256.hashChunks file.chunk 16 272
      0xe2c4a326020aec67290c9c18e4b2448a7167c3a3dccb9493d677984a2734ac37 =
      0x0605ac0dafc54daf98e1650e7abac0bd0a7ae0c416c4d8c0f03c92378d441703 := by
  decide +kernel

theorem part18 :
    Sha256.hashChunks file.chunk 16 288
      0x0605ac0dafc54daf98e1650e7abac0bd0a7ae0c416c4d8c0f03c92378d441703 =
      0x0099ccbcf99860509edd97f37d68ce045cd5556090ef88b2c8c31c551d77f907 := by
  decide +kernel

theorem part19 :
    Sha256.hashChunks file.chunk 16 304
      0x0099ccbcf99860509edd97f37d68ce045cd5556090ef88b2c8c31c551d77f907 =
      0x67441fac33c5e455c263bae1eecd58a14020e747dffb94eac7fc54d99ad27ba5 := by
  decide +kernel

theorem part20 :
    Sha256.hashChunks file.chunk 16 320
      0x67441fac33c5e455c263bae1eecd58a14020e747dffb94eac7fc54d99ad27ba5 =
      0xbcbb1bf3e25293ddd6598e961e3d806674dfab8e738f4bb44e3c1d4d0ad7be7e := by
  decide +kernel

theorem part21 :
    Sha256.hashChunks file.chunk 16 336
      0xbcbb1bf3e25293ddd6598e961e3d806674dfab8e738f4bb44e3c1d4d0ad7be7e =
      0xc1fc45846f268f4db5412d221690c7991653c7f595e9a4494610281c565f1517 := by
  decide +kernel

theorem part22 :
    Sha256.hashChunks file.chunk 16 352
      0xc1fc45846f268f4db5412d221690c7991653c7f595e9a4494610281c565f1517 =
      0x92fa054c627d9982c1f957fa2d7166d22320b2150c1473124f755217d5065b52 := by
  decide +kernel

theorem part23 :
    Sha256.hashChunks file.chunk 16 368
      0x92fa054c627d9982c1f957fa2d7166d22320b2150c1473124f755217d5065b52 =
      0x6c7185d0dc770413a92f554aca618de180d9294bed93a325da986abd2b1b8f79 := by
  decide +kernel

end Leap.Bytes.LeapAsm.FileSha
