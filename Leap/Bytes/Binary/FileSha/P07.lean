module

public import Leap.Bytes.Binary.File

/-!
# The SHA-256 of the file, the chunks 896 to 1023

Written by `checker/maker/file_lean.py` from `checker/bin/leap`,
sha256 `287a0f1d4ebb4363391d1501699422317b9c301a72bf23f06031b6fb4b1b4aa5`. Not to be edited:
`python3 -I -B checker/maker/file_lean.py --check` compares this file with what the script writes.

File 8 of 23. Each theorem says what the hash value is after 16 more chunks of `file` (16 blocks to a
chunk); Lean's kernel checks it by running `Leap.Bytes.Sha256.hashChunks`.
-/

public section

namespace Leap.Bytes.Binary.FileSha

open Leap.Bytes

theorem part56 :
    Sha256.hashChunks file.chunk 16 896
      0x099f21f2c54b6b9c69a5c1fffd5ae7d215dafce5c3b8b25e1e5bcb838df3abd5 =
      0xefa2e0cee9e235fc2eac40f0291b317a39eeee004f0d5b31d9f04eb7b5813a6c := by
  decide +kernel

theorem part57 :
    Sha256.hashChunks file.chunk 16 912
      0xefa2e0cee9e235fc2eac40f0291b317a39eeee004f0d5b31d9f04eb7b5813a6c =
      0x495729db82bb0b003481391a6a97581afedd106703c4d1c6d9a8f7d2d02932d2 := by
  decide +kernel

theorem part58 :
    Sha256.hashChunks file.chunk 16 928
      0x495729db82bb0b003481391a6a97581afedd106703c4d1c6d9a8f7d2d02932d2 =
      0x41f7ee325c7e54bf4521d866632c0a1575dfc67164656563df57f0848aff2afc := by
  decide +kernel

theorem part59 :
    Sha256.hashChunks file.chunk 16 944
      0x41f7ee325c7e54bf4521d866632c0a1575dfc67164656563df57f0848aff2afc =
      0x362eb5860a32e64f042c5b3717f2d062d9ec3bf23bffb8150743276420aea9b4 := by
  decide +kernel

theorem part60 :
    Sha256.hashChunks file.chunk 16 960
      0x362eb5860a32e64f042c5b3717f2d062d9ec3bf23bffb8150743276420aea9b4 =
      0x349e3b859076c1b40015c4c2056232602adb6f92189ba063a4f99a2226380243 := by
  decide +kernel

theorem part61 :
    Sha256.hashChunks file.chunk 16 976
      0x349e3b859076c1b40015c4c2056232602adb6f92189ba063a4f99a2226380243 =
      0xd3c3c93ad4e490186e3d4d9de7c16ab8e957340071ea3b0a035816106896cd15 := by
  decide +kernel

theorem part62 :
    Sha256.hashChunks file.chunk 16 992
      0xd3c3c93ad4e490186e3d4d9de7c16ab8e957340071ea3b0a035816106896cd15 =
      0xbc1404eee395ab74992e577e0e291ff660de9e49c141f0529652c2f7a7e7bbe5 := by
  decide +kernel

theorem part63 :
    Sha256.hashChunks file.chunk 16 1008
      0xbc1404eee395ab74992e577e0e291ff660de9e49c141f0529652c2f7a7e7bbe5 =
      0xf9373d9196f7b02e496dc0ebf98223b6342b89f4794874fd4b58e3b7226349e2 := by
  decide +kernel

end Leap.Bytes.Binary.FileSha
