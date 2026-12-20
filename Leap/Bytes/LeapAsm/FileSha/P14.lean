module

public import Leap.Bytes.LeapAsm.File

/-!
# The SHA-256 of the file, the chunks 1792 to 1919

Written by `checker/maker/file_lean.py` from `checker/bin/leap-asm`,
sha256 `f00ffb0aad291c9fc285c9c23d96e3ff2b0d7ac0c708f8337fec8017f86976df`. Not to be edited:
`python3 -I -B checker/maker/file_lean.py --check` compares this file with what the script writes.

File 15 of 23. Each theorem says what the hash value is after 16 more chunks of `file` (16 blocks to a
chunk); Lean's kernel checks it by running `Leap.Bytes.Sha256.hashChunks`.
-/

public section

namespace Leap.Bytes.LeapAsm.FileSha

open Leap.Bytes

theorem part112 :
    Sha256.hashChunks file.chunk 16 1792
      0xe15eaa498fd4e48a33cdbd096cbedd0910189d14d2dbdc0735c7361d77994208 =
      0xf80f0871368ca9f79030654a9346586f0085ba87b383d629d3aad4d6f0e67bdf := by
  decide +kernel

theorem part113 :
    Sha256.hashChunks file.chunk 16 1808
      0xf80f0871368ca9f79030654a9346586f0085ba87b383d629d3aad4d6f0e67bdf =
      0xe127f00e2b63a671768a5111e54959e1fa24fc20dc59af96525141dc282d01fc := by
  decide +kernel

theorem part114 :
    Sha256.hashChunks file.chunk 16 1824
      0xe127f00e2b63a671768a5111e54959e1fa24fc20dc59af96525141dc282d01fc =
      0x09b1c8ff0a6166d3c075417caa9cb5e3ce4ad9a7d7fae27b710ec3d6354ac53b := by
  decide +kernel

theorem part115 :
    Sha256.hashChunks file.chunk 16 1840
      0x09b1c8ff0a6166d3c075417caa9cb5e3ce4ad9a7d7fae27b710ec3d6354ac53b =
      0x2c732edbc71a4fb60308fd6071c8d99cf0e558b449aa84ada3fa3f814192f570 := by
  decide +kernel

theorem part116 :
    Sha256.hashChunks file.chunk 16 1856
      0x2c732edbc71a4fb60308fd6071c8d99cf0e558b449aa84ada3fa3f814192f570 =
      0xb89273053462983440611fe86fae60d6a1ba39d1d127990c05793e48de710e7d := by
  decide +kernel

theorem part117 :
    Sha256.hashChunks file.chunk 16 1872
      0xb89273053462983440611fe86fae60d6a1ba39d1d127990c05793e48de710e7d =
      0xa7f5867829191ec6c4ec851be82744be4dafe1263fcd20b323d64f7264cf1944 := by
  decide +kernel

theorem part118 :
    Sha256.hashChunks file.chunk 16 1888
      0xa7f5867829191ec6c4ec851be82744be4dafe1263fcd20b323d64f7264cf1944 =
      0x3b0d077df719f22d88176685a5effcd1bda74150e389d055c6c62e5c2406a7d7 := by
  decide +kernel

theorem part119 :
    Sha256.hashChunks file.chunk 16 1904
      0x3b0d077df719f22d88176685a5effcd1bda74150e389d055c6c62e5c2406a7d7 =
      0x8f78515dda34e69a7979de008072646b7bf1c26019515bc3ec6f309ea86af5c7 := by
  decide +kernel

end Leap.Bytes.LeapAsm.FileSha
