module

public import Leap.Bytes.LeapAsm.File

/-!
# The SHA-256 of the file, the chunks 512 to 639

Written by `checker/maker/file_lean.py` from `checker/bin/leap-asm`,
sha256 `f00ffb0aad291c9fc285c9c23d96e3ff2b0d7ac0c708f8337fec8017f86976df`. Not to be edited:
`python3 -I -B checker/maker/file_lean.py --check` compares this file with what the script writes.

File 5 of 23. Each theorem says what the hash value is after 16 more chunks of `file` (16 blocks to a
chunk); Lean's kernel checks it by running `Leap.Bytes.Sha256.hashChunks`.
-/

public section

namespace Leap.Bytes.LeapAsm.FileSha

open Leap.Bytes

theorem part32 :
    Sha256.hashChunks file.chunk 16 512
      0x0c336721d8e3d755cbc5ea2a20fda543d17ec4e5fd97490a166a6797b7a91687 =
      0x92bc525d421fe6da2d2cbdac1c51bcb44635780a54dc11fb55a86557c9d53029 := by
  decide +kernel

theorem part33 :
    Sha256.hashChunks file.chunk 16 528
      0x92bc525d421fe6da2d2cbdac1c51bcb44635780a54dc11fb55a86557c9d53029 =
      0xdc70fcbc47f6f074a9fbd324fa45ebd330149a38186b34d1e4c47048759145b5 := by
  decide +kernel

theorem part34 :
    Sha256.hashChunks file.chunk 16 544
      0xdc70fcbc47f6f074a9fbd324fa45ebd330149a38186b34d1e4c47048759145b5 =
      0xf558e43aeb9adf4e97550b5ccd05cf64b756f82d45dac174813639a0fb90c789 := by
  decide +kernel

theorem part35 :
    Sha256.hashChunks file.chunk 16 560
      0xf558e43aeb9adf4e97550b5ccd05cf64b756f82d45dac174813639a0fb90c789 =
      0x004211bea2bcc85b4c99eacb3178956b6e6c135b3ac6018a651f33cdf55c7aef := by
  decide +kernel

theorem part36 :
    Sha256.hashChunks file.chunk 16 576
      0x004211bea2bcc85b4c99eacb3178956b6e6c135b3ac6018a651f33cdf55c7aef =
      0xf29c3999b733fafce6df6b2e6973da29a91049c252d1c34f4ac59c8c8a5b4667 := by
  decide +kernel

theorem part37 :
    Sha256.hashChunks file.chunk 16 592
      0xf29c3999b733fafce6df6b2e6973da29a91049c252d1c34f4ac59c8c8a5b4667 =
      0xd8c35772481253b6a085bc64999c2061b519da3a3379ba6cde7196277bbef351 := by
  decide +kernel

theorem part38 :
    Sha256.hashChunks file.chunk 16 608
      0xd8c35772481253b6a085bc64999c2061b519da3a3379ba6cde7196277bbef351 =
      0x5cd21c7a27c537bf177ce891155d4f748ed61b5a74f8d9ae7a4c4fd0c74e56f4 := by
  decide +kernel

theorem part39 :
    Sha256.hashChunks file.chunk 16 624
      0x5cd21c7a27c537bf177ce891155d4f748ed61b5a74f8d9ae7a4c4fd0c74e56f4 =
      0x3c6bf58a3f06f954900db4475b979c4f2cb39091d2c13fbbc9ffb8b54f87e0e5 := by
  decide +kernel

end Leap.Bytes.LeapAsm.FileSha
