module

public import Leap.Bytes.LeapAsm.File

/-!
# The SHA-256 of the file, the chunks 1920 to 2047

Written by `checker/maker/file_lean.py` from `checker/bin/leap-asm`,
sha256 `f00ffb0aad291c9fc285c9c23d96e3ff2b0d7ac0c708f8337fec8017f86976df`. Not to be edited:
`python3 -I -B checker/maker/file_lean.py --check` compares this file with what the script writes.

File 16 of 23. Each theorem says what the hash value is after 16 more chunks of `file` (16 blocks to a
chunk); Lean's kernel checks it by running `Leap.Bytes.Sha256.hashChunks`.
-/

public section

namespace Leap.Bytes.LeapAsm.FileSha

open Leap.Bytes

theorem part120 :
    Sha256.hashChunks file.chunk 16 1920
      0x8f78515dda34e69a7979de008072646b7bf1c26019515bc3ec6f309ea86af5c7 =
      0x7b0d8c8a84380b2b3a1467d961d88bc747dfbe37bf461d1b279aa2d99023750c := by
  decide +kernel

theorem part121 :
    Sha256.hashChunks file.chunk 16 1936
      0x7b0d8c8a84380b2b3a1467d961d88bc747dfbe37bf461d1b279aa2d99023750c =
      0xec2add9bae1bd6b5a762f93f18820818ec5c3390d5f2e8394e45bc90e6e2bfbc := by
  decide +kernel

theorem part122 :
    Sha256.hashChunks file.chunk 16 1952
      0xec2add9bae1bd6b5a762f93f18820818ec5c3390d5f2e8394e45bc90e6e2bfbc =
      0x526e9ed88c8c8f6c6e378af88fd24df39517140af4078db5eba4f3ad8e70e346 := by
  decide +kernel

theorem part123 :
    Sha256.hashChunks file.chunk 16 1968
      0x526e9ed88c8c8f6c6e378af88fd24df39517140af4078db5eba4f3ad8e70e346 =
      0x00ba8a15bef9662ec49bb48adbd9fa3994b455ecf89cf0c748b7e6857e7cb5f9 := by
  decide +kernel

theorem part124 :
    Sha256.hashChunks file.chunk 16 1984
      0x00ba8a15bef9662ec49bb48adbd9fa3994b455ecf89cf0c748b7e6857e7cb5f9 =
      0x374609e55a79d44037c1c61807663a5566b03ab574876fec13c69e008e326b14 := by
  decide +kernel

theorem part125 :
    Sha256.hashChunks file.chunk 16 2000
      0x374609e55a79d44037c1c61807663a5566b03ab574876fec13c69e008e326b14 =
      0x25190cc0e93a2cd9266adb3d273e1074c2257be984d991fad1a6b95efa9cba1c := by
  decide +kernel

theorem part126 :
    Sha256.hashChunks file.chunk 16 2016
      0x25190cc0e93a2cd9266adb3d273e1074c2257be984d991fad1a6b95efa9cba1c =
      0x6db4662e8068c63630ca3af548b8ca65934d24e5c278fb4a091c789319875b55 := by
  decide +kernel

theorem part127 :
    Sha256.hashChunks file.chunk 16 2032
      0x6db4662e8068c63630ca3af548b8ca65934d24e5c278fb4a091c789319875b55 =
      0x60ea3bdc918afa13eb38f8cec8ac89def7b05b601ce3fd2b2d866959b9b6f634 := by
  decide +kernel

end Leap.Bytes.LeapAsm.FileSha
