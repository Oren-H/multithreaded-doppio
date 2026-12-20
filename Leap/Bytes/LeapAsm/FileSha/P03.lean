module

public import Leap.Bytes.LeapAsm.File

/-!
# The SHA-256 of the file, the chunks 384 to 511

Written by `checker/maker/file_lean.py` from `checker/bin/leap-asm`,
sha256 `f00ffb0aad291c9fc285c9c23d96e3ff2b0d7ac0c708f8337fec8017f86976df`. Not to be edited:
`python3 -I -B checker/maker/file_lean.py --check` compares this file with what the script writes.

File 4 of 23. Each theorem says what the hash value is after 16 more chunks of `file` (16 blocks to a
chunk); Lean's kernel checks it by running `Leap.Bytes.Sha256.hashChunks`.
-/

public section

namespace Leap.Bytes.LeapAsm.FileSha

open Leap.Bytes

theorem part24 :
    Sha256.hashChunks file.chunk 16 384
      0x6c7185d0dc770413a92f554aca618de180d9294bed93a325da986abd2b1b8f79 =
      0x7685845143f7500af6508da31e763aab29788e0d428de619a997dac0dde5abdd := by
  decide +kernel

theorem part25 :
    Sha256.hashChunks file.chunk 16 400
      0x7685845143f7500af6508da31e763aab29788e0d428de619a997dac0dde5abdd =
      0xae680c420d57074f57a9f554bc2c0fcfaaf29ea0495b92f0d0ebb9652153cf16 := by
  decide +kernel

theorem part26 :
    Sha256.hashChunks file.chunk 16 416
      0xae680c420d57074f57a9f554bc2c0fcfaaf29ea0495b92f0d0ebb9652153cf16 =
      0x21d1dc07d905cc2a87968e76f0f1d3d3e6c800eee2a8a21372ee20ee252ac32e := by
  decide +kernel

theorem part27 :
    Sha256.hashChunks file.chunk 16 432
      0x21d1dc07d905cc2a87968e76f0f1d3d3e6c800eee2a8a21372ee20ee252ac32e =
      0x09865707a99d91ee81812db3f62e4ac2e9148223115d70834088abffb5ac690a := by
  decide +kernel

theorem part28 :
    Sha256.hashChunks file.chunk 16 448
      0x09865707a99d91ee81812db3f62e4ac2e9148223115d70834088abffb5ac690a =
      0x53e44a04b5197ecc76f81d6d4a8874b404727147bce941160cf7030000d0897e := by
  decide +kernel

theorem part29 :
    Sha256.hashChunks file.chunk 16 464
      0x53e44a04b5197ecc76f81d6d4a8874b404727147bce941160cf7030000d0897e =
      0x5487cb50ee7f568dfc5e2d12f9679c8cbc5413a6c730e441f7be71c69788ffb8 := by
  decide +kernel

theorem part30 :
    Sha256.hashChunks file.chunk 16 480
      0x5487cb50ee7f568dfc5e2d12f9679c8cbc5413a6c730e441f7be71c69788ffb8 =
      0xcf0dcf5863887bd2f05e0d87f3d06fdaeabc9daf3cce42337703cb807a7ee471 := by
  decide +kernel

theorem part31 :
    Sha256.hashChunks file.chunk 16 496
      0xcf0dcf5863887bd2f05e0d87f3d06fdaeabc9daf3cce42337703cb807a7ee471 =
      0x0c336721d8e3d755cbc5ea2a20fda543d17ec4e5fd97490a166a6797b7a91687 := by
  decide +kernel

end Leap.Bytes.LeapAsm.FileSha
