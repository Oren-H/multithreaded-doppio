module

public import Leap.Bytes.Binary.File

/-!
# The SHA-256 of the file, the chunks 2432 to 2559

Written by `checker/maker/file_lean.py` from `checker/bin/leap`,
sha256 `287a0f1d4ebb4363391d1501699422317b9c301a72bf23f06031b6fb4b1b4aa5`. Not to be edited:
`python3 -I -B checker/maker/file_lean.py --check` compares this file with what the script writes.

File 20 of 23. Each theorem says what the hash value is after 16 more chunks of `file` (16 blocks to a
chunk); Lean's kernel checks it by running `Leap.Bytes.Sha256.hashChunks`.
-/

public section

namespace Leap.Bytes.Binary.FileSha

open Leap.Bytes

theorem part152 :
    Sha256.hashChunks file.chunk 16 2432
      0x1a7ff4394ed03068700307e37bf531d324c112021a9eeacea76da96ee460d1f7 =
      0x0064e615bcce0db9b8485928d0550f32470c420c7472012f7baec1fa7d0ba628 := by
  decide +kernel

theorem part153 :
    Sha256.hashChunks file.chunk 16 2448
      0x0064e615bcce0db9b8485928d0550f32470c420c7472012f7baec1fa7d0ba628 =
      0x386a72770ccf7db963469e822eec5b7771d3d054e055a992e8cea2e26f8086c8 := by
  decide +kernel

theorem part154 :
    Sha256.hashChunks file.chunk 16 2464
      0x386a72770ccf7db963469e822eec5b7771d3d054e055a992e8cea2e26f8086c8 =
      0x3a4a297922350baf8b003ec4669a1759159f2a6e772e0a560efafc3ddef55f25 := by
  decide +kernel

theorem part155 :
    Sha256.hashChunks file.chunk 16 2480
      0x3a4a297922350baf8b003ec4669a1759159f2a6e772e0a560efafc3ddef55f25 =
      0xf58c840cbde353e5d2d853c90a0261e9b3d326fb4a8a27ba1f19fd963d7c1b3a := by
  decide +kernel

theorem part156 :
    Sha256.hashChunks file.chunk 16 2496
      0xf58c840cbde353e5d2d853c90a0261e9b3d326fb4a8a27ba1f19fd963d7c1b3a =
      0x2032ebb67c5d8cb5b063c983d10ee867aa328b52a271e4d1c4cc37397a5acc20 := by
  decide +kernel

theorem part157 :
    Sha256.hashChunks file.chunk 16 2512
      0x2032ebb67c5d8cb5b063c983d10ee867aa328b52a271e4d1c4cc37397a5acc20 =
      0x153adc412c16d0165ad604d3b28dc1796f8b0d8a994807200afea37f103fc3d2 := by
  decide +kernel

theorem part158 :
    Sha256.hashChunks file.chunk 16 2528
      0x153adc412c16d0165ad604d3b28dc1796f8b0d8a994807200afea37f103fc3d2 =
      0xc58c2e6efc0f620418e59f7072c7c2ec0d5e503ffcd49c242ec81a7e9f9e9bc6 := by
  decide +kernel

theorem part159 :
    Sha256.hashChunks file.chunk 16 2544
      0xc58c2e6efc0f620418e59f7072c7c2ec0d5e503ffcd49c242ec81a7e9f9e9bc6 =
      0x1919b0b32f665f1963b0e92b0c6df7df045b9f9356165f9fdef6ff1e44a8e6a9 := by
  decide +kernel

end Leap.Bytes.Binary.FileSha
