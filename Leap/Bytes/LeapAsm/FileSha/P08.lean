module

public import Leap.Bytes.LeapAsm.File

/-!
# The SHA-256 of the file, the chunks 1024 to 1151

Written by `checker/maker/file_lean.py` from `checker/bin/leap-asm`,
sha256 `f00ffb0aad291c9fc285c9c23d96e3ff2b0d7ac0c708f8337fec8017f86976df`. Not to be edited:
`python3 -I -B checker/maker/file_lean.py --check` compares this file with what the script writes.

File 9 of 23. Each theorem says what the hash value is after 16 more chunks of `file` (16 blocks to a
chunk); Lean's kernel checks it by running `Leap.Bytes.Sha256.hashChunks`.
-/

public section

namespace Leap.Bytes.LeapAsm.FileSha

open Leap.Bytes

theorem part64 :
    Sha256.hashChunks file.chunk 16 1024
      0x166155a5ef215968825a1510d473bcf1f60facdc2e67ff7b0d1aacba6a075d7b =
      0x65ee80a40d12fdd0bbd2b7726d132f92727f9223d531c2c5ad59685b3f8313ce := by
  decide +kernel

theorem part65 :
    Sha256.hashChunks file.chunk 16 1040
      0x65ee80a40d12fdd0bbd2b7726d132f92727f9223d531c2c5ad59685b3f8313ce =
      0x7ade53c697c57574bd18e4301e306ea25226fb7652a7a2b34a62746319f20c03 := by
  decide +kernel

theorem part66 :
    Sha256.hashChunks file.chunk 16 1056
      0x7ade53c697c57574bd18e4301e306ea25226fb7652a7a2b34a62746319f20c03 =
      0x49414994e0401405ebe0a0c745c78223ee8acbd24a4a73cb14532d2865be0b1b := by
  decide +kernel

theorem part67 :
    Sha256.hashChunks file.chunk 16 1072
      0x49414994e0401405ebe0a0c745c78223ee8acbd24a4a73cb14532d2865be0b1b =
      0x35ba0e698367dd51b51819f9f8ada41aa6eb544f8db1111bc7924f9691ca4b4e := by
  decide +kernel

theorem part68 :
    Sha256.hashChunks file.chunk 16 1088
      0x35ba0e698367dd51b51819f9f8ada41aa6eb544f8db1111bc7924f9691ca4b4e =
      0x0311c1720c2bc48df716e21f32dd02bebca8e696c0515c516193051aea8ca45a := by
  decide +kernel

theorem part69 :
    Sha256.hashChunks file.chunk 16 1104
      0x0311c1720c2bc48df716e21f32dd02bebca8e696c0515c516193051aea8ca45a =
      0x298d4e4f06ee0270347dce16f9d88b2fccc05be7b6db3d33ce144ff12fa20bf1 := by
  decide +kernel

theorem part70 :
    Sha256.hashChunks file.chunk 16 1120
      0x298d4e4f06ee0270347dce16f9d88b2fccc05be7b6db3d33ce144ff12fa20bf1 =
      0xea0ecc4ac9c52f02ab87065882c29e9d03a556a9e426c910eb139a68c7b90eb8 := by
  decide +kernel

theorem part71 :
    Sha256.hashChunks file.chunk 16 1136
      0xea0ecc4ac9c52f02ab87065882c29e9d03a556a9e426c910eb139a68c7b90eb8 =
      0x0eb409307b9a76f2c5bcebdfbc546d85be23ae27f8345782cea65313f63e884b := by
  decide +kernel

end Leap.Bytes.LeapAsm.FileSha
