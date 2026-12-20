module

public import Leap.Bytes.Binary.File

/-!
# The SHA-256 of the file, the chunks 1024 to 1151

Written by `checker/maker/file_lean.py` from `checker/bin/leap`,
sha256 `287a0f1d4ebb4363391d1501699422317b9c301a72bf23f06031b6fb4b1b4aa5`. Not to be edited:
`python3 -I -B checker/maker/file_lean.py --check` compares this file with what the script writes.

File 9 of 23. Each theorem says what the hash value is after 16 more chunks of `file` (16 blocks to a
chunk); Lean's kernel checks it by running `Leap.Bytes.Sha256.hashChunks`.
-/

public section

namespace Leap.Bytes.Binary.FileSha

open Leap.Bytes

theorem part64 :
    Sha256.hashChunks file.chunk 16 1024
      0xf9373d9196f7b02e496dc0ebf98223b6342b89f4794874fd4b58e3b7226349e2 =
      0xf7921795c696a8e6bc09c5ddc869fdc8c7ea03a17a25efcf34751b05054b0f48 := by
  decide +kernel

theorem part65 :
    Sha256.hashChunks file.chunk 16 1040
      0xf7921795c696a8e6bc09c5ddc869fdc8c7ea03a17a25efcf34751b05054b0f48 =
      0x3961eb27d4488d9fde8a1e0347dece7cc5b34a2cfd1c1f8894afb7aa754d624b := by
  decide +kernel

theorem part66 :
    Sha256.hashChunks file.chunk 16 1056
      0x3961eb27d4488d9fde8a1e0347dece7cc5b34a2cfd1c1f8894afb7aa754d624b =
      0xa3e00b6cc504375459611b132260e7f3df1e3489471ab2930524c3b7ed68302c := by
  decide +kernel

theorem part67 :
    Sha256.hashChunks file.chunk 16 1072
      0xa3e00b6cc504375459611b132260e7f3df1e3489471ab2930524c3b7ed68302c =
      0x79ef612c2a29b1410dcb99176a2372990a97ab17ef211d784ae563a65a97eb1f := by
  decide +kernel

theorem part68 :
    Sha256.hashChunks file.chunk 16 1088
      0x79ef612c2a29b1410dcb99176a2372990a97ab17ef211d784ae563a65a97eb1f =
      0xbfc75ac3079cce970c4a43c359ba4d766e5d69b1f71e69b2086de268c366bfd0 := by
  decide +kernel

theorem part69 :
    Sha256.hashChunks file.chunk 16 1104
      0xbfc75ac3079cce970c4a43c359ba4d766e5d69b1f71e69b2086de268c366bfd0 =
      0xade88a050fb6dcad3790c63a0c0ca42c3732ad461026825f27d8859b71f70d88 := by
  decide +kernel

theorem part70 :
    Sha256.hashChunks file.chunk 16 1120
      0xade88a050fb6dcad3790c63a0c0ca42c3732ad461026825f27d8859b71f70d88 =
      0xb02f94f237ecbea9bd57eeaf6a6d5d20190cf6e5798dd0f66bd1574bc3c412af := by
  decide +kernel

theorem part71 :
    Sha256.hashChunks file.chunk 16 1136
      0xb02f94f237ecbea9bd57eeaf6a6d5d20190cf6e5798dd0f66bd1574bc3c412af =
      0x60ce8077c8cf0d8199b7e3894e86984ab64828a7e1afd1b2d2706491d22c05d8 := by
  decide +kernel

end Leap.Bytes.Binary.FileSha
