module

public import Leap.Bytes.Binary.File

/-!
# The SHA-256 of the file, the chunks 1152 to 1279

Written by `checker/maker/file_lean.py` from `checker/bin/leap`,
sha256 `287a0f1d4ebb4363391d1501699422317b9c301a72bf23f06031b6fb4b1b4aa5`. Not to be edited:
`python3 -I -B checker/maker/file_lean.py --check` compares this file with what the script writes.

File 10 of 23. Each theorem says what the hash value is after 16 more chunks of `file` (16 blocks to a
chunk); Lean's kernel checks it by running `Leap.Bytes.Sha256.hashChunks`.
-/

public section

namespace Leap.Bytes.Binary.FileSha

open Leap.Bytes

theorem part72 :
    Sha256.hashChunks file.chunk 16 1152
      0x60ce8077c8cf0d8199b7e3894e86984ab64828a7e1afd1b2d2706491d22c05d8 =
      0x36be168713a2d20fa2443de63789585fc05d4998a2957e9db4a71b616e2d3f7e := by
  decide +kernel

theorem part73 :
    Sha256.hashChunks file.chunk 16 1168
      0x36be168713a2d20fa2443de63789585fc05d4998a2957e9db4a71b616e2d3f7e =
      0x2fe19d07a2dd00a78a0d4d357887a90bc53cf5dc364c350aa50a73500821ab0f := by
  decide +kernel

theorem part74 :
    Sha256.hashChunks file.chunk 16 1184
      0x2fe19d07a2dd00a78a0d4d357887a90bc53cf5dc364c350aa50a73500821ab0f =
      0xd69af243f359189847d718c0875f289ff11affe953e50305795aaac077970b51 := by
  decide +kernel

theorem part75 :
    Sha256.hashChunks file.chunk 16 1200
      0xd69af243f359189847d718c0875f289ff11affe953e50305795aaac077970b51 =
      0x947a15de9b5ae6f32e337b6a3395e3f62c1998681389247350ac4efef92d4d3f := by
  decide +kernel

theorem part76 :
    Sha256.hashChunks file.chunk 16 1216
      0x947a15de9b5ae6f32e337b6a3395e3f62c1998681389247350ac4efef92d4d3f =
      0x97a47043515aff8a7447589fdd75b22952f7696d8271d66649782a154f10e2b2 := by
  decide +kernel

theorem part77 :
    Sha256.hashChunks file.chunk 16 1232
      0x97a47043515aff8a7447589fdd75b22952f7696d8271d66649782a154f10e2b2 =
      0xf988fc5976fde1d790728a0380403bfacc28802d16f64ff2cc0dbef8f8c1f62b := by
  decide +kernel

theorem part78 :
    Sha256.hashChunks file.chunk 16 1248
      0xf988fc5976fde1d790728a0380403bfacc28802d16f64ff2cc0dbef8f8c1f62b =
      0xce941ba4cea720a92f6dc0421d9c0724e018991eee01b735fc8c1c00c4efc2f0 := by
  decide +kernel

theorem part79 :
    Sha256.hashChunks file.chunk 16 1264
      0xce941ba4cea720a92f6dc0421d9c0724e018991eee01b735fc8c1c00c4efc2f0 =
      0x5fa0f738c682f25036ba777716fda63f5595fbaf1efe9ef61090d47eb6d0884b := by
  decide +kernel

end Leap.Bytes.Binary.FileSha
