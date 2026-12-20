module

public import Leap.Bytes.Binary.File

/-!
# The SHA-256 of the file, the chunks 1536 to 1663

Written by `checker/maker/file_lean.py` from `checker/bin/leap`,
sha256 `287a0f1d4ebb4363391d1501699422317b9c301a72bf23f06031b6fb4b1b4aa5`. Not to be edited:
`python3 -I -B checker/maker/file_lean.py --check` compares this file with what the script writes.

File 13 of 23. Each theorem says what the hash value is after 16 more chunks of `file` (16 blocks to a
chunk); Lean's kernel checks it by running `Leap.Bytes.Sha256.hashChunks`.
-/

public section

namespace Leap.Bytes.Binary.FileSha

open Leap.Bytes

theorem part96 :
    Sha256.hashChunks file.chunk 16 1536
      0xd271bb8f72667aee315c60532018436ae1920ced6609e106fc439920e9c364b0 =
      0x0dac21859f1f05a9eb83d54a2780b80b8e90270de788971f9f5b434f3fd197d5 := by
  decide +kernel

theorem part97 :
    Sha256.hashChunks file.chunk 16 1552
      0x0dac21859f1f05a9eb83d54a2780b80b8e90270de788971f9f5b434f3fd197d5 =
      0x974899538f10a1eeaa9835dd46e20cd5bb5b195dca5a0931336c9989bd188640 := by
  decide +kernel

theorem part98 :
    Sha256.hashChunks file.chunk 16 1568
      0x974899538f10a1eeaa9835dd46e20cd5bb5b195dca5a0931336c9989bd188640 =
      0x714bbc057636a4eda7257549d73b16825733c6aa5bb07c8f8ce5d679f3214d32 := by
  decide +kernel

theorem part99 :
    Sha256.hashChunks file.chunk 16 1584
      0x714bbc057636a4eda7257549d73b16825733c6aa5bb07c8f8ce5d679f3214d32 =
      0xb1c29c185ba41486c657d735502cde635a5bb8bdf1b9ac5567bf50ac0a6c425d := by
  decide +kernel

theorem part100 :
    Sha256.hashChunks file.chunk 16 1600
      0xb1c29c185ba41486c657d735502cde635a5bb8bdf1b9ac5567bf50ac0a6c425d =
      0x2a20a0313463f1987500d1c3ffe91ea4e44a2f3b4cdd94beb2893c4f73382f36 := by
  decide +kernel

theorem part101 :
    Sha256.hashChunks file.chunk 16 1616
      0x2a20a0313463f1987500d1c3ffe91ea4e44a2f3b4cdd94beb2893c4f73382f36 =
      0xabc845046e58318fde598c7277416ed0559ca4c5bc5740e53b3a3d261d5d39c5 := by
  decide +kernel

theorem part102 :
    Sha256.hashChunks file.chunk 16 1632
      0xabc845046e58318fde598c7277416ed0559ca4c5bc5740e53b3a3d261d5d39c5 =
      0xbd983d6a9d1e338351559ad0f8df6a51ca3b40a2f94309d289bcc438ca7561bd := by
  decide +kernel

theorem part103 :
    Sha256.hashChunks file.chunk 16 1648
      0xbd983d6a9d1e338351559ad0f8df6a51ca3b40a2f94309d289bcc438ca7561bd =
      0x66f939b3560661368486d61f470c413ecb149b2b4de9b197c003732c7ecddb4d := by
  decide +kernel

end Leap.Bytes.Binary.FileSha
