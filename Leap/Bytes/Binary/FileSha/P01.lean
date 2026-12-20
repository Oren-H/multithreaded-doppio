module

public import Leap.Bytes.Binary.File

/-!
# The SHA-256 of the file, the chunks 128 to 255

Written by `checker/maker/file_lean.py` from `checker/bin/leap`,
sha256 `287a0f1d4ebb4363391d1501699422317b9c301a72bf23f06031b6fb4b1b4aa5`. Not to be edited:
`python3 -I -B checker/maker/file_lean.py --check` compares this file with what the script writes.

File 2 of 23. Each theorem says what the hash value is after 16 more chunks of `file` (16 blocks to a
chunk); Lean's kernel checks it by running `Leap.Bytes.Sha256.hashChunks`.
-/

public section

namespace Leap.Bytes.Binary.FileSha

open Leap.Bytes

theorem part8 :
    Sha256.hashChunks file.chunk 16 128
      0xb5a1f4210484c481dd9971d93575651033c19c4d14e03bd7ee3edd2573f75540 =
      0x32422e54b6f971250aaecc58b8f98ce890682f82b4db0199ff1ca546f1e8f758 := by
  decide +kernel

theorem part9 :
    Sha256.hashChunks file.chunk 16 144
      0x32422e54b6f971250aaecc58b8f98ce890682f82b4db0199ff1ca546f1e8f758 =
      0x50beb2c0c4b79eeb878d47b6cacea98b244bf2dd1fa8e9b22e6b4f2be6c7a618 := by
  decide +kernel

theorem part10 :
    Sha256.hashChunks file.chunk 16 160
      0x50beb2c0c4b79eeb878d47b6cacea98b244bf2dd1fa8e9b22e6b4f2be6c7a618 =
      0x285704745adc574fb550878d039c80ac452fd8957989914e2dc02707c3e460e6 := by
  decide +kernel

theorem part11 :
    Sha256.hashChunks file.chunk 16 176
      0x285704745adc574fb550878d039c80ac452fd8957989914e2dc02707c3e460e6 =
      0x719345b9315ee9bb0a9a9cba2edaf1375ad88e9b6dfaad5df592f1d7e315221c := by
  decide +kernel

theorem part12 :
    Sha256.hashChunks file.chunk 16 192
      0x719345b9315ee9bb0a9a9cba2edaf1375ad88e9b6dfaad5df592f1d7e315221c =
      0xa7946cf365133b1a717c126384bcc1802da12b74029f5720ae4ef52202db7c47 := by
  decide +kernel

theorem part13 :
    Sha256.hashChunks file.chunk 16 208
      0xa7946cf365133b1a717c126384bcc1802da12b74029f5720ae4ef52202db7c47 =
      0x539c6dc0c2bd3941ac83ffb1c1b2ff2e7927b7a015859e1124c608b905232e3e := by
  decide +kernel

theorem part14 :
    Sha256.hashChunks file.chunk 16 224
      0x539c6dc0c2bd3941ac83ffb1c1b2ff2e7927b7a015859e1124c608b905232e3e =
      0x6215546389337e8e467f413f54f4341246b6cdfcf7eb8dade1f1be21f5bac764 := by
  decide +kernel

theorem part15 :
    Sha256.hashChunks file.chunk 16 240
      0x6215546389337e8e467f413f54f4341246b6cdfcf7eb8dade1f1be21f5bac764 =
      0xcc0bb4bd57748ceadb0ecf51b1c61b047b280662cdd69863f84d1afa5cca016e := by
  decide +kernel

end Leap.Bytes.Binary.FileSha
