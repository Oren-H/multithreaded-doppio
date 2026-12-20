module

public import Leap.Bytes.LeapAsm.File

/-!
# The SHA-256 of the file, the chunks 896 to 1023

Written by `checker/maker/file_lean.py` from `checker/bin/leap-asm`,
sha256 `f00ffb0aad291c9fc285c9c23d96e3ff2b0d7ac0c708f8337fec8017f86976df`. Not to be edited:
`python3 -I -B checker/maker/file_lean.py --check` compares this file with what the script writes.

File 8 of 23. Each theorem says what the hash value is after 16 more chunks of `file` (16 blocks to a
chunk); Lean's kernel checks it by running `Leap.Bytes.Sha256.hashChunks`.
-/

public section

namespace Leap.Bytes.LeapAsm.FileSha

open Leap.Bytes

theorem part56 :
    Sha256.hashChunks file.chunk 16 896
      0x25afc9d3511ca116e48f175789bc47840396a736d09ec98b19118b10cf29ec1f =
      0xf8ba118352faeafabc9ad7ae665e977daf8837441b7ab5798459d144f43903e1 := by
  decide +kernel

theorem part57 :
    Sha256.hashChunks file.chunk 16 912
      0xf8ba118352faeafabc9ad7ae665e977daf8837441b7ab5798459d144f43903e1 =
      0x46b976dc178fadff117de9f718d3b724d17d737cceb61a92993edfa193b6a1c6 := by
  decide +kernel

theorem part58 :
    Sha256.hashChunks file.chunk 16 928
      0x46b976dc178fadff117de9f718d3b724d17d737cceb61a92993edfa193b6a1c6 =
      0x618cf38b43e6616a9115029024d1bdee19e1b82d188650ea1c5ac890c48dd22b := by
  decide +kernel

theorem part59 :
    Sha256.hashChunks file.chunk 16 944
      0x618cf38b43e6616a9115029024d1bdee19e1b82d188650ea1c5ac890c48dd22b =
      0xfbe9ee332e6ddbe5d4d434f64a194c609e6598ad3ed473d07d6e902904f499d1 := by
  decide +kernel

theorem part60 :
    Sha256.hashChunks file.chunk 16 960
      0xfbe9ee332e6ddbe5d4d434f64a194c609e6598ad3ed473d07d6e902904f499d1 =
      0xf22c8a357265400a6c599e6fe12c6963de8a0bda4188a5553bc309b15449cc39 := by
  decide +kernel

theorem part61 :
    Sha256.hashChunks file.chunk 16 976
      0xf22c8a357265400a6c599e6fe12c6963de8a0bda4188a5553bc309b15449cc39 =
      0xfc945a499f5ff0ca0c60b8964973ac5f8aa079741a33e57400684a63b7ed07e5 := by
  decide +kernel

theorem part62 :
    Sha256.hashChunks file.chunk 16 992
      0xfc945a499f5ff0ca0c60b8964973ac5f8aa079741a33e57400684a63b7ed07e5 =
      0x0fc0685b614735ac6bbf029d984cfceaf63122621e5b9811a4a9815d0ec3d18e := by
  decide +kernel

theorem part63 :
    Sha256.hashChunks file.chunk 16 1008
      0x0fc0685b614735ac6bbf029d984cfceaf63122621e5b9811a4a9815d0ec3d18e =
      0x166155a5ef215968825a1510d473bcf1f60facdc2e67ff7b0d1aacba6a075d7b := by
  decide +kernel

end Leap.Bytes.LeapAsm.FileSha
