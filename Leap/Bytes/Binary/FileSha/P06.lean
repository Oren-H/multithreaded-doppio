module

public import Leap.Bytes.Binary.File

/-!
# The SHA-256 of the file, the chunks 768 to 895

Written by `checker/maker/file_lean.py` from `checker/bin/leap`,
sha256 `287a0f1d4ebb4363391d1501699422317b9c301a72bf23f06031b6fb4b1b4aa5`. Not to be edited:
`python3 -I -B checker/maker/file_lean.py --check` compares this file with what the script writes.

File 7 of 23. Each theorem says what the hash value is after 16 more chunks of `file` (16 blocks to a
chunk); Lean's kernel checks it by running `Leap.Bytes.Sha256.hashChunks`.
-/

public section

namespace Leap.Bytes.Binary.FileSha

open Leap.Bytes

theorem part48 :
    Sha256.hashChunks file.chunk 16 768
      0x21c60dc1e5e0c585e918ad2f64fcd83c46b7df065447ddcb958dbc9d0d700251 =
      0x5756760c8a0a8c42fd9e34fd24249643489d7f4350cfd8bb2d2a06717a7c0f03 := by
  decide +kernel

theorem part49 :
    Sha256.hashChunks file.chunk 16 784
      0x5756760c8a0a8c42fd9e34fd24249643489d7f4350cfd8bb2d2a06717a7c0f03 =
      0x7742d875ef505b9c9c7804a7f46102fe0aa02d71af45c9c4ec36878ddf255319 := by
  decide +kernel

theorem part50 :
    Sha256.hashChunks file.chunk 16 800
      0x7742d875ef505b9c9c7804a7f46102fe0aa02d71af45c9c4ec36878ddf255319 =
      0xc84b46fa4601c3f2624e96f34cd84e453201bf80c146d3fbb45fe0387af96d85 := by
  decide +kernel

theorem part51 :
    Sha256.hashChunks file.chunk 16 816
      0xc84b46fa4601c3f2624e96f34cd84e453201bf80c146d3fbb45fe0387af96d85 =
      0xf78ad70ac750e64ac8c580ebdaf0a24307a9194978769740190df9dfc8f77bdc := by
  decide +kernel

theorem part52 :
    Sha256.hashChunks file.chunk 16 832
      0xf78ad70ac750e64ac8c580ebdaf0a24307a9194978769740190df9dfc8f77bdc =
      0x2aaeb584e0f2c2ae4cb1c4dbaa5d7d98a9d791e48d7928e29b37d612a76a22b7 := by
  decide +kernel

theorem part53 :
    Sha256.hashChunks file.chunk 16 848
      0x2aaeb584e0f2c2ae4cb1c4dbaa5d7d98a9d791e48d7928e29b37d612a76a22b7 =
      0x94d42026251eb72bb846d43e46496ee8ddb440d95407bf1d3c9a5d14059469bd := by
  decide +kernel

theorem part54 :
    Sha256.hashChunks file.chunk 16 864
      0x94d42026251eb72bb846d43e46496ee8ddb440d95407bf1d3c9a5d14059469bd =
      0xfd33651d88e11053908cfac2a56e2d93be10629bb626bf1836ebc87579b05409 := by
  decide +kernel

theorem part55 :
    Sha256.hashChunks file.chunk 16 880
      0xfd33651d88e11053908cfac2a56e2d93be10629bb626bf1836ebc87579b05409 =
      0x099f21f2c54b6b9c69a5c1fffd5ae7d215dafce5c3b8b25e1e5bcb838df3abd5 := by
  decide +kernel

end Leap.Bytes.Binary.FileSha
