module

public import Leap.Bytes.Binary.File

/-!
# The SHA-256 of the file, the chunks 384 to 511

Written by `checker/maker/file_lean.py` from `checker/bin/leap`,
sha256 `287a0f1d4ebb4363391d1501699422317b9c301a72bf23f06031b6fb4b1b4aa5`. Not to be edited:
`python3 -I -B checker/maker/file_lean.py --check` compares this file with what the script writes.

File 4 of 23. Each theorem says what the hash value is after 16 more chunks of `file` (16 blocks to a
chunk); Lean's kernel checks it by running `Leap.Bytes.Sha256.hashChunks`.
-/

public section

namespace Leap.Bytes.Binary.FileSha

open Leap.Bytes

theorem part24 :
    Sha256.hashChunks file.chunk 16 384
      0xead754af291f5c532caae3d7624ff42627704dae902fcac70224da94543bc6cd =
      0x5ed0b1674944c4defaa238ac138119256d9cb73420a6d8faf79a2a4b44859339 := by
  decide +kernel

theorem part25 :
    Sha256.hashChunks file.chunk 16 400
      0x5ed0b1674944c4defaa238ac138119256d9cb73420a6d8faf79a2a4b44859339 =
      0x19a9de21b4999ee41f0bd0efeab760c6b0977735a0aef6dd7b6099e36d6a1b2b := by
  decide +kernel

theorem part26 :
    Sha256.hashChunks file.chunk 16 416
      0x19a9de21b4999ee41f0bd0efeab760c6b0977735a0aef6dd7b6099e36d6a1b2b =
      0xc6aa645cfb976353a4abec38752c2ee3043b54833075276dbc2b38d07f4a1c2a := by
  decide +kernel

theorem part27 :
    Sha256.hashChunks file.chunk 16 432
      0xc6aa645cfb976353a4abec38752c2ee3043b54833075276dbc2b38d07f4a1c2a =
      0xf8eb068b0686cfb284cc51e82704478a1d9bd4c749f61fc8f813f2a8ad018c51 := by
  decide +kernel

theorem part28 :
    Sha256.hashChunks file.chunk 16 448
      0xf8eb068b0686cfb284cc51e82704478a1d9bd4c749f61fc8f813f2a8ad018c51 =
      0xde8d7fe2e999b2cc24cc472716191e48d4634205cb6fd3f65c5c625316f7f7e5 := by
  decide +kernel

theorem part29 :
    Sha256.hashChunks file.chunk 16 464
      0xde8d7fe2e999b2cc24cc472716191e48d4634205cb6fd3f65c5c625316f7f7e5 =
      0x552701fa457b6ce3d186406c0cfbcc6114db163bc64c690e7df37625a0c48fc0 := by
  decide +kernel

theorem part30 :
    Sha256.hashChunks file.chunk 16 480
      0x552701fa457b6ce3d186406c0cfbcc6114db163bc64c690e7df37625a0c48fc0 =
      0xe4240f41727d2da426052c2b8fd56300e85dce3a1546c5304341dc56fc962e4e := by
  decide +kernel

theorem part31 :
    Sha256.hashChunks file.chunk 16 496
      0xe4240f41727d2da426052c2b8fd56300e85dce3a1546c5304341dc56fc962e4e =
      0x96067e98622b59203a33c109d80a95782947e6d3586e9a85660d9f30d8dcea60 := by
  decide +kernel

end Leap.Bytes.Binary.FileSha
