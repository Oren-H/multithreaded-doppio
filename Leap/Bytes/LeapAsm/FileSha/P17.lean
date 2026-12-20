module

public import Leap.Bytes.LeapAsm.File

/-!
# The SHA-256 of the file, the chunks 2176 to 2303

Written by `checker/maker/file_lean.py` from `checker/bin/leap-asm`,
sha256 `f00ffb0aad291c9fc285c9c23d96e3ff2b0d7ac0c708f8337fec8017f86976df`. Not to be edited:
`python3 -I -B checker/maker/file_lean.py --check` compares this file with what the script writes.

File 18 of 23. Each theorem says what the hash value is after 16 more chunks of `file` (16 blocks to a
chunk); Lean's kernel checks it by running `Leap.Bytes.Sha256.hashChunks`.
-/

public section

namespace Leap.Bytes.LeapAsm.FileSha

open Leap.Bytes

theorem part136 :
    Sha256.hashChunks file.chunk 16 2176
      0xa2dd5434f63aa0bda3e3b7361f84133a7535220433d8ecafa1a6e07803bfd4cb =
      0x4da672cb142eb447962839a074d50553cf5d9422d630068ce236e12ce7c95e9e := by
  decide +kernel

theorem part137 :
    Sha256.hashChunks file.chunk 16 2192
      0x4da672cb142eb447962839a074d50553cf5d9422d630068ce236e12ce7c95e9e =
      0xa90c81734b77f14a0eec1ad4748c25c7549aa6e894c21b5506f904a44e2d1aa6 := by
  decide +kernel

theorem part138 :
    Sha256.hashChunks file.chunk 16 2208
      0xa90c81734b77f14a0eec1ad4748c25c7549aa6e894c21b5506f904a44e2d1aa6 =
      0x1786e603008341c76ece81b4e69e8b8f63ca3ebc1d405c026337300ce6388abf := by
  decide +kernel

theorem part139 :
    Sha256.hashChunks file.chunk 16 2224
      0x1786e603008341c76ece81b4e69e8b8f63ca3ebc1d405c026337300ce6388abf =
      0xb103aa7b62e23b42c1d213a4762a7d2f5475b282260c74ef090c56032915e21a := by
  decide +kernel

theorem part140 :
    Sha256.hashChunks file.chunk 16 2240
      0xb103aa7b62e23b42c1d213a4762a7d2f5475b282260c74ef090c56032915e21a =
      0xdc7c29173b4236f90533e7a89dc6ecf1f185885b015813c38589d45c7fdda15e := by
  decide +kernel

theorem part141 :
    Sha256.hashChunks file.chunk 16 2256
      0xdc7c29173b4236f90533e7a89dc6ecf1f185885b015813c38589d45c7fdda15e =
      0xdbadf818429b1219788dbaffbb96bb966df7e68b9211aab041723e4815971cc4 := by
  decide +kernel

theorem part142 :
    Sha256.hashChunks file.chunk 16 2272
      0xdbadf818429b1219788dbaffbb96bb966df7e68b9211aab041723e4815971cc4 =
      0x1430a12a278f0370f13f1d6097e82b22b3a0ca6f29e58f1aa62d47301a1f48e6 := by
  decide +kernel

theorem part143 :
    Sha256.hashChunks file.chunk 16 2288
      0x1430a12a278f0370f13f1d6097e82b22b3a0ca6f29e58f1aa62d47301a1f48e6 =
      0x0e644e62b04323060f8b9f15ddafbbca4cf90258f0cc29fc8bbe681c46a4eb14 := by
  decide +kernel

end Leap.Bytes.LeapAsm.FileSha
