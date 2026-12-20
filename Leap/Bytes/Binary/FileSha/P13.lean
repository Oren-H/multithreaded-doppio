module

public import Leap.Bytes.Binary.File

/-!
# The SHA-256 of the file, the chunks 1664 to 1791

Written by `checker/maker/file_lean.py` from `checker/bin/leap`,
sha256 `287a0f1d4ebb4363391d1501699422317b9c301a72bf23f06031b6fb4b1b4aa5`. Not to be edited:
`python3 -I -B checker/maker/file_lean.py --check` compares this file with what the script writes.

File 14 of 23. Each theorem says what the hash value is after 16 more chunks of `file` (16 blocks to a
chunk); Lean's kernel checks it by running `Leap.Bytes.Sha256.hashChunks`.
-/

public section

namespace Leap.Bytes.Binary.FileSha

open Leap.Bytes

theorem part104 :
    Sha256.hashChunks file.chunk 16 1664
      0x66f939b3560661368486d61f470c413ecb149b2b4de9b197c003732c7ecddb4d =
      0x9952c4026d79937f934dcc4117fe853dce77dcbd690d42457c0d03005a64c687 := by
  decide +kernel

theorem part105 :
    Sha256.hashChunks file.chunk 16 1680
      0x9952c4026d79937f934dcc4117fe853dce77dcbd690d42457c0d03005a64c687 =
      0xde129952d460fbd88463ce1b21e0d3935569c9868cb8f4cc309f9bf80852bada := by
  decide +kernel

theorem part106 :
    Sha256.hashChunks file.chunk 16 1696
      0xde129952d460fbd88463ce1b21e0d3935569c9868cb8f4cc309f9bf80852bada =
      0x532cd875c4ab54b2ae17c21970ad30027f2550fc056f08f29782ef889435c79a := by
  decide +kernel

theorem part107 :
    Sha256.hashChunks file.chunk 16 1712
      0x532cd875c4ab54b2ae17c21970ad30027f2550fc056f08f29782ef889435c79a =
      0x72c964080a9f972567c082b7362bba05e663c451ec386492855f3c787f927c9d := by
  decide +kernel

theorem part108 :
    Sha256.hashChunks file.chunk 16 1728
      0x72c964080a9f972567c082b7362bba05e663c451ec386492855f3c787f927c9d =
      0xaddb617f2324c047951a73b1c0d957a4ad0aae53eab34699578e94d3af0f1f4f := by
  decide +kernel

theorem part109 :
    Sha256.hashChunks file.chunk 16 1744
      0xaddb617f2324c047951a73b1c0d957a4ad0aae53eab34699578e94d3af0f1f4f =
      0x123cb85f51fbcd63a7dc44e0baf6e3de04278608c7e9f7a449b4e1ecef16d3b3 := by
  decide +kernel

theorem part110 :
    Sha256.hashChunks file.chunk 16 1760
      0x123cb85f51fbcd63a7dc44e0baf6e3de04278608c7e9f7a449b4e1ecef16d3b3 =
      0x67aa27f2adfe4b4c0243f1dea29496c4d158ee24bc3addcd1f37b039e26cfc36 := by
  decide +kernel

theorem part111 :
    Sha256.hashChunks file.chunk 16 1776
      0x67aa27f2adfe4b4c0243f1dea29496c4d158ee24bc3addcd1f37b039e26cfc36 =
      0xebe44a07809e6148c8e508ce537b038e7e0631ff54e2cf05b8e1e589b809b4da := by
  decide +kernel

end Leap.Bytes.Binary.FileSha
