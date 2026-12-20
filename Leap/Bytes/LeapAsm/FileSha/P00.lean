module

public import Leap.Bytes.LeapAsm.File

/-!
# The SHA-256 of the file, the chunks 0 to 127

Written by `checker/maker/file_lean.py` from `checker/bin/leap-asm`,
sha256 `f00ffb0aad291c9fc285c9c23d96e3ff2b0d7ac0c708f8337fec8017f86976df`. Not to be edited:
`python3 -I -B checker/maker/file_lean.py --check` compares this file with what the script writes.

File 1 of 23. Each theorem says what the hash value is after 16 more chunks of `file` (16 blocks to a
chunk); Lean's kernel checks it by running `Leap.Bytes.Sha256.hashChunks`.
-/

public section

namespace Leap.Bytes.LeapAsm.FileSha

open Leap.Bytes

theorem part0 :
    Sha256.hashChunks file.chunk 16 0
      0x6a09e667bb67ae853c6ef372a54ff53a510e527f9b05688c1f83d9ab5be0cd19 =
      0xa013c1207d09019c1cb6a4f9ffd558f2814dc484cc711485d5656ccb8f82fde6 := by
  decide +kernel

theorem part1 :
    Sha256.hashChunks file.chunk 16 16
      0xa013c1207d09019c1cb6a4f9ffd558f2814dc484cc711485d5656ccb8f82fde6 =
      0x05c303bd1b933e0064dee02025039dfd7b4c7a735fecde59768329e8de01a1e9 := by
  decide +kernel

theorem part2 :
    Sha256.hashChunks file.chunk 16 32
      0x05c303bd1b933e0064dee02025039dfd7b4c7a735fecde59768329e8de01a1e9 =
      0x98eaa36de9fe2b18fbd0ddf54d5e5f7df629a4d06df03af3361d2b3a5a38f3af := by
  decide +kernel

theorem part3 :
    Sha256.hashChunks file.chunk 16 48
      0x98eaa36de9fe2b18fbd0ddf54d5e5f7df629a4d06df03af3361d2b3a5a38f3af =
      0x348683d16d746a254ea63d90d654e76b2c7d678ab0c8e0ed851d1f4039107515 := by
  decide +kernel

theorem part4 :
    Sha256.hashChunks file.chunk 16 64
      0x348683d16d746a254ea63d90d654e76b2c7d678ab0c8e0ed851d1f4039107515 =
      0xc148fd7a9cdfef43ff1e26723eb6c9a3779a7ae2641923e8323343fbaf987330 := by
  decide +kernel

theorem part5 :
    Sha256.hashChunks file.chunk 16 80
      0xc148fd7a9cdfef43ff1e26723eb6c9a3779a7ae2641923e8323343fbaf987330 =
      0x8c40edc02229fbf2c81776d8db7b4fb512c8488bd8b78c8f50039a44541ffa9b := by
  decide +kernel

theorem part6 :
    Sha256.hashChunks file.chunk 16 96
      0x8c40edc02229fbf2c81776d8db7b4fb512c8488bd8b78c8f50039a44541ffa9b =
      0x9f31a4c218738c85a3e7a4779b1cc514faffa5fb2c4702bfd50f0ba7c8aa2de6 := by
  decide +kernel

theorem part7 :
    Sha256.hashChunks file.chunk 16 112
      0x9f31a4c218738c85a3e7a4779b1cc514faffa5fb2c4702bfd50f0ba7c8aa2de6 =
      0xef1c2c8624319eca1a37ceae1688b03f786b08d786ab92c5d7cdcaad02aead2f := by
  decide +kernel

end Leap.Bytes.LeapAsm.FileSha
