module

public import Leap.Bytes.Binary.File

/-!
# The SHA-256 of the file, the chunks 512 to 639

Written by `checker/maker/file_lean.py` from `checker/bin/leap`,
sha256 `287a0f1d4ebb4363391d1501699422317b9c301a72bf23f06031b6fb4b1b4aa5`. Not to be edited:
`python3 -I -B checker/maker/file_lean.py --check` compares this file with what the script writes.

File 5 of 23. Each theorem says what the hash value is after 16 more chunks of `file` (16 blocks to a
chunk); Lean's kernel checks it by running `Leap.Bytes.Sha256.hashChunks`.
-/

public section

namespace Leap.Bytes.Binary.FileSha

open Leap.Bytes

theorem part32 :
    Sha256.hashChunks file.chunk 16 512
      0x96067e98622b59203a33c109d80a95782947e6d3586e9a85660d9f30d8dcea60 =
      0xb1eaa64b480e1fb243f64ac5eccfd236a5c962f62d0368f925957dbcf30bf579 := by
  decide +kernel

theorem part33 :
    Sha256.hashChunks file.chunk 16 528
      0xb1eaa64b480e1fb243f64ac5eccfd236a5c962f62d0368f925957dbcf30bf579 =
      0xe46a0a053d77c9943e75081430d92f524a708f49c29097efcbbf20e5a6dd4e02 := by
  decide +kernel

theorem part34 :
    Sha256.hashChunks file.chunk 16 544
      0xe46a0a053d77c9943e75081430d92f524a708f49c29097efcbbf20e5a6dd4e02 =
      0x1ca79a8c9381cc58f92385fe6f0fade12978fefe38e3b08e9f4ff34d0bf90eb0 := by
  decide +kernel

theorem part35 :
    Sha256.hashChunks file.chunk 16 560
      0x1ca79a8c9381cc58f92385fe6f0fade12978fefe38e3b08e9f4ff34d0bf90eb0 =
      0x98cc174a9a4d7082af39cf702b347ac9dc415e17f88b8099146211024d4d2110 := by
  decide +kernel

theorem part36 :
    Sha256.hashChunks file.chunk 16 576
      0x98cc174a9a4d7082af39cf702b347ac9dc415e17f88b8099146211024d4d2110 =
      0x4bd24e94e3f589cf9949f1a5d1ab72851cd4295269545f475005f290d22b2111 := by
  decide +kernel

theorem part37 :
    Sha256.hashChunks file.chunk 16 592
      0x4bd24e94e3f589cf9949f1a5d1ab72851cd4295269545f475005f290d22b2111 =
      0x5eda8556d11a131a4a575df0b705e038e6260662b9bc3416898b8022844d1a83 := by
  decide +kernel

theorem part38 :
    Sha256.hashChunks file.chunk 16 608
      0x5eda8556d11a131a4a575df0b705e038e6260662b9bc3416898b8022844d1a83 =
      0x2cebdf4fb1098ce95926e276bb2bf89fc083f4cc0d7e279a82142be678a9345e := by
  decide +kernel

theorem part39 :
    Sha256.hashChunks file.chunk 16 624
      0x2cebdf4fb1098ce95926e276bb2bf89fc083f4cc0d7e279a82142be678a9345e =
      0xc9aed7c5605fb58de1a5fe7cf8abdd26f78f08ad0ae512f7f5b1c8252207c2a6 := by
  decide +kernel

end Leap.Bytes.Binary.FileSha
