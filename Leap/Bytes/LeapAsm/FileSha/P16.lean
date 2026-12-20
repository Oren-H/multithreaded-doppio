module

public import Leap.Bytes.LeapAsm.File

/-!
# The SHA-256 of the file, the chunks 2048 to 2175

Written by `checker/maker/file_lean.py` from `checker/bin/leap-asm`,
sha256 `f00ffb0aad291c9fc285c9c23d96e3ff2b0d7ac0c708f8337fec8017f86976df`. Not to be edited:
`python3 -I -B checker/maker/file_lean.py --check` compares this file with what the script writes.

File 17 of 23. Each theorem says what the hash value is after 16 more chunks of `file` (16 blocks to a
chunk); Lean's kernel checks it by running `Leap.Bytes.Sha256.hashChunks`.
-/

public section

namespace Leap.Bytes.LeapAsm.FileSha

open Leap.Bytes

theorem part128 :
    Sha256.hashChunks file.chunk 16 2048
      0x60ea3bdc918afa13eb38f8cec8ac89def7b05b601ce3fd2b2d866959b9b6f634 =
      0x7cd13fe20c2fd2d3a5ff32915b640e43495bbaa381342a1cb9e661972c3a9f7c := by
  decide +kernel

theorem part129 :
    Sha256.hashChunks file.chunk 16 2064
      0x7cd13fe20c2fd2d3a5ff32915b640e43495bbaa381342a1cb9e661972c3a9f7c =
      0xa2f4288e1c672395918958e625ad3cf9066b68580b82c987231f317b1ecbe4f5 := by
  decide +kernel

theorem part130 :
    Sha256.hashChunks file.chunk 16 2080
      0xa2f4288e1c672395918958e625ad3cf9066b68580b82c987231f317b1ecbe4f5 =
      0x2d0c51e8d9648c6b6b97e8df46a898bf773cbff78a8f034374898a0d278bb952 := by
  decide +kernel

theorem part131 :
    Sha256.hashChunks file.chunk 16 2096
      0x2d0c51e8d9648c6b6b97e8df46a898bf773cbff78a8f034374898a0d278bb952 =
      0xcd24d035fed89eed47817be218581ed88a8121ace434de5774102f2ac1b1a4a0 := by
  decide +kernel

theorem part132 :
    Sha256.hashChunks file.chunk 16 2112
      0xcd24d035fed89eed47817be218581ed88a8121ace434de5774102f2ac1b1a4a0 =
      0x12d404c3c8504617282bf910da0da0b68cd42181cd7138d8eaae7eb3fe0d85c0 := by
  decide +kernel

theorem part133 :
    Sha256.hashChunks file.chunk 16 2128
      0x12d404c3c8504617282bf910da0da0b68cd42181cd7138d8eaae7eb3fe0d85c0 =
      0x31c501f7e3ac6662ed252b7d2c014c290714123db1a4b3d3fcc48b9b77961bda := by
  decide +kernel

theorem part134 :
    Sha256.hashChunks file.chunk 16 2144
      0x31c501f7e3ac6662ed252b7d2c014c290714123db1a4b3d3fcc48b9b77961bda =
      0xc5e71922eab08b4460c099998e01603d4b4e887c2b0198c0b7f01f0fb8e66e10 := by
  decide +kernel

theorem part135 :
    Sha256.hashChunks file.chunk 16 2160
      0xc5e71922eab08b4460c099998e01603d4b4e887c2b0198c0b7f01f0fb8e66e10 =
      0xa2dd5434f63aa0bda3e3b7361f84133a7535220433d8ecafa1a6e07803bfd4cb := by
  decide +kernel

end Leap.Bytes.LeapAsm.FileSha
