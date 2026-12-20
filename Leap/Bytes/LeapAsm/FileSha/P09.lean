module

public import Leap.Bytes.LeapAsm.File

/-!
# The SHA-256 of the file, the chunks 1152 to 1279

Written by `checker/maker/file_lean.py` from `checker/bin/leap-asm`,
sha256 `f00ffb0aad291c9fc285c9c23d96e3ff2b0d7ac0c708f8337fec8017f86976df`. Not to be edited:
`python3 -I -B checker/maker/file_lean.py --check` compares this file with what the script writes.

File 10 of 23. Each theorem says what the hash value is after 16 more chunks of `file` (16 blocks to a
chunk); Lean's kernel checks it by running `Leap.Bytes.Sha256.hashChunks`.
-/

public section

namespace Leap.Bytes.LeapAsm.FileSha

open Leap.Bytes

theorem part72 :
    Sha256.hashChunks file.chunk 16 1152
      0x0eb409307b9a76f2c5bcebdfbc546d85be23ae27f8345782cea65313f63e884b =
      0xf6104c6a3a9dbbb5c75b8f912cab0b83598c0a44aca374d4bcfe26964487d582 := by
  decide +kernel

theorem part73 :
    Sha256.hashChunks file.chunk 16 1168
      0xf6104c6a3a9dbbb5c75b8f912cab0b83598c0a44aca374d4bcfe26964487d582 =
      0x801339d374ae5a3508b21dc01d3f098d19498a09343eb74b428a4712d64f6c7e := by
  decide +kernel

theorem part74 :
    Sha256.hashChunks file.chunk 16 1184
      0x801339d374ae5a3508b21dc01d3f098d19498a09343eb74b428a4712d64f6c7e =
      0x0404e659a7a8ff200f193509fe7cc9e6fc0c02211b275b0a370163d190592232 := by
  decide +kernel

theorem part75 :
    Sha256.hashChunks file.chunk 16 1200
      0x0404e659a7a8ff200f193509fe7cc9e6fc0c02211b275b0a370163d190592232 =
      0x8b4069e3c1af99d253567e108cebd1108105c9d29e56b76f34178207cb2a0729 := by
  decide +kernel

theorem part76 :
    Sha256.hashChunks file.chunk 16 1216
      0x8b4069e3c1af99d253567e108cebd1108105c9d29e56b76f34178207cb2a0729 =
      0x366454f59e79c31a162d0e6d333c2da5cccc184d3d5198712dd8be7379368336 := by
  decide +kernel

theorem part77 :
    Sha256.hashChunks file.chunk 16 1232
      0x366454f59e79c31a162d0e6d333c2da5cccc184d3d5198712dd8be7379368336 =
      0x898465a67097e9ac106cef04105edc1508974fc7e0e2803a6100fdf01ccd7cd4 := by
  decide +kernel

theorem part78 :
    Sha256.hashChunks file.chunk 16 1248
      0x898465a67097e9ac106cef04105edc1508974fc7e0e2803a6100fdf01ccd7cd4 =
      0xc948147b75dd15ba813eae4d9db8acc1b3eeb403809ad4e1498ddc145d29f337 := by
  decide +kernel

theorem part79 :
    Sha256.hashChunks file.chunk 16 1264
      0xc948147b75dd15ba813eae4d9db8acc1b3eeb403809ad4e1498ddc145d29f337 =
      0x18ff87e9612f44fc80c575af9d13712e2816fe5e4f5457e18b97c94ce2b19ee2 := by
  decide +kernel

end Leap.Bytes.LeapAsm.FileSha
