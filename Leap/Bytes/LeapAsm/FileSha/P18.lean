module

public import Leap.Bytes.LeapAsm.File

/-!
# The SHA-256 of the file, the chunks 2304 to 2431

Written by `checker/maker/file_lean.py` from `checker/bin/leap-asm`,
sha256 `f00ffb0aad291c9fc285c9c23d96e3ff2b0d7ac0c708f8337fec8017f86976df`. Not to be edited:
`python3 -I -B checker/maker/file_lean.py --check` compares this file with what the script writes.

File 19 of 23. Each theorem says what the hash value is after 16 more chunks of `file` (16 blocks to a
chunk); Lean's kernel checks it by running `Leap.Bytes.Sha256.hashChunks`.
-/

public section

namespace Leap.Bytes.LeapAsm.FileSha

open Leap.Bytes

theorem part144 :
    Sha256.hashChunks file.chunk 16 2304
      0x0e644e62b04323060f8b9f15ddafbbca4cf90258f0cc29fc8bbe681c46a4eb14 =
      0xccef1b514268a60a0267459d30a6e7d456a11eb2b5a2269c868f148226f2abdd := by
  decide +kernel

theorem part145 :
    Sha256.hashChunks file.chunk 16 2320
      0xccef1b514268a60a0267459d30a6e7d456a11eb2b5a2269c868f148226f2abdd =
      0x1b1bc4a971fc9fc7c52d375d0dbbc9195d14425dec75d39485cfb5a5bd89a0f9 := by
  decide +kernel

theorem part146 :
    Sha256.hashChunks file.chunk 16 2336
      0x1b1bc4a971fc9fc7c52d375d0dbbc9195d14425dec75d39485cfb5a5bd89a0f9 =
      0xf75ea888e1785d352c077c4bed1ab200c7f4fc4401262e804c9456497ea5a52e := by
  decide +kernel

theorem part147 :
    Sha256.hashChunks file.chunk 16 2352
      0xf75ea888e1785d352c077c4bed1ab200c7f4fc4401262e804c9456497ea5a52e =
      0x62f1e5c4d2e93ba46a6ea7f934ee97f92551f8ce33cf9d95136b34d9f985becf := by
  decide +kernel

theorem part148 :
    Sha256.hashChunks file.chunk 16 2368
      0x62f1e5c4d2e93ba46a6ea7f934ee97f92551f8ce33cf9d95136b34d9f985becf =
      0x087978cec926434a59364ab5de020b70aa77391358ca5bfec2871588bcf1217b := by
  decide +kernel

theorem part149 :
    Sha256.hashChunks file.chunk 16 2384
      0x087978cec926434a59364ab5de020b70aa77391358ca5bfec2871588bcf1217b =
      0xf3ee226f745fc5350ba002c8e1a2ccbe41fea1afef20b718a5c1471bb5d961c6 := by
  decide +kernel

theorem part150 :
    Sha256.hashChunks file.chunk 16 2400
      0xf3ee226f745fc5350ba002c8e1a2ccbe41fea1afef20b718a5c1471bb5d961c6 =
      0x9e7c7fa94e6999db1062df05958e6a9a844ad4780d0c86a0398dcfcf88080625 := by
  decide +kernel

theorem part151 :
    Sha256.hashChunks file.chunk 16 2416
      0x9e7c7fa94e6999db1062df05958e6a9a844ad4780d0c86a0398dcfcf88080625 =
      0xb8f6838761d8ef52a47e815f70f34a8fa79da03b5a1597d50578712e385e84b2 := by
  decide +kernel

end Leap.Bytes.LeapAsm.FileSha
