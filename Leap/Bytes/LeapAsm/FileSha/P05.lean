module

public import Leap.Bytes.LeapAsm.File

/-!
# The SHA-256 of the file, the chunks 640 to 767

Written by `checker/maker/file_lean.py` from `checker/bin/leap-asm`,
sha256 `f00ffb0aad291c9fc285c9c23d96e3ff2b0d7ac0c708f8337fec8017f86976df`. Not to be edited:
`python3 -I -B checker/maker/file_lean.py --check` compares this file with what the script writes.

File 6 of 23. Each theorem says what the hash value is after 16 more chunks of `file` (16 blocks to a
chunk); Lean's kernel checks it by running `Leap.Bytes.Sha256.hashChunks`.
-/

public section

namespace Leap.Bytes.LeapAsm.FileSha

open Leap.Bytes

theorem part40 :
    Sha256.hashChunks file.chunk 16 640
      0x3c6bf58a3f06f954900db4475b979c4f2cb39091d2c13fbbc9ffb8b54f87e0e5 =
      0xf4b2faceddb0ac567fff54f73f8627acff3a930cb5890772139d9dd4652a81c9 := by
  decide +kernel

theorem part41 :
    Sha256.hashChunks file.chunk 16 656
      0xf4b2faceddb0ac567fff54f73f8627acff3a930cb5890772139d9dd4652a81c9 =
      0x762e291d81570b394a650a7a3f28f5c9a94c247c05e162e4b96b7b782dad2a72 := by
  decide +kernel

theorem part42 :
    Sha256.hashChunks file.chunk 16 672
      0x762e291d81570b394a650a7a3f28f5c9a94c247c05e162e4b96b7b782dad2a72 =
      0x8db11b595b68d4397b4eac926cd6b29ccdd5add777614534eee0edbf367a9f4c := by
  decide +kernel

theorem part43 :
    Sha256.hashChunks file.chunk 16 688
      0x8db11b595b68d4397b4eac926cd6b29ccdd5add777614534eee0edbf367a9f4c =
      0x190fea22efa8850c52b20954bfad8c5bd6549963f16744633db2ae4b97317cfc := by
  decide +kernel

theorem part44 :
    Sha256.hashChunks file.chunk 16 704
      0x190fea22efa8850c52b20954bfad8c5bd6549963f16744633db2ae4b97317cfc =
      0xd6acc8aaf754906e54ccd705b4fcb136d7c77b6b3e2b9ae65e57c15f882d7ce8 := by
  decide +kernel

theorem part45 :
    Sha256.hashChunks file.chunk 16 720
      0xd6acc8aaf754906e54ccd705b4fcb136d7c77b6b3e2b9ae65e57c15f882d7ce8 =
      0x5b0320bfb13f37e3329a0b2102977e2a79a5f3280ebd833cb0e42fbe95a0ceaa := by
  decide +kernel

theorem part46 :
    Sha256.hashChunks file.chunk 16 736
      0x5b0320bfb13f37e3329a0b2102977e2a79a5f3280ebd833cb0e42fbe95a0ceaa =
      0x5ec4007ac4d829cf3310e25f210925a269f5f3fce508164b4ef5e22b34538d16 := by
  decide +kernel

theorem part47 :
    Sha256.hashChunks file.chunk 16 752
      0x5ec4007ac4d829cf3310e25f210925a269f5f3fce508164b4ef5e22b34538d16 =
      0x5da3f541275599cf923d368721ec17199304ff4d2f8f7d8ae6a182ed02936628 := by
  decide +kernel

end Leap.Bytes.LeapAsm.FileSha
