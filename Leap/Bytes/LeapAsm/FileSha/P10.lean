module

public import Leap.Bytes.LeapAsm.File

/-!
# The SHA-256 of the file, the chunks 1280 to 1407

Written by `checker/maker/file_lean.py` from `checker/bin/leap-asm`,
sha256 `f00ffb0aad291c9fc285c9c23d96e3ff2b0d7ac0c708f8337fec8017f86976df`. Not to be edited:
`python3 -I -B checker/maker/file_lean.py --check` compares this file with what the script writes.

File 11 of 23. Each theorem says what the hash value is after 16 more chunks of `file` (16 blocks to a
chunk); Lean's kernel checks it by running `Leap.Bytes.Sha256.hashChunks`.
-/

public section

namespace Leap.Bytes.LeapAsm.FileSha

open Leap.Bytes

theorem part80 :
    Sha256.hashChunks file.chunk 16 1280
      0x18ff87e9612f44fc80c575af9d13712e2816fe5e4f5457e18b97c94ce2b19ee2 =
      0x24432d3aab62cc8fc14b726447f2c8f4e1d05afaa260cade87da8ecac54af6ea := by
  decide +kernel

theorem part81 :
    Sha256.hashChunks file.chunk 16 1296
      0x24432d3aab62cc8fc14b726447f2c8f4e1d05afaa260cade87da8ecac54af6ea =
      0x20830f888a78a4ba1b87cac65a37b005122e1b0521c54b317276722418ad9984 := by
  decide +kernel

theorem part82 :
    Sha256.hashChunks file.chunk 16 1312
      0x20830f888a78a4ba1b87cac65a37b005122e1b0521c54b317276722418ad9984 =
      0x828f0f6cf02ee9b32e48a55a642574bb89e12b47ce9df82f834f383d20e50fd4 := by
  decide +kernel

theorem part83 :
    Sha256.hashChunks file.chunk 16 1328
      0x828f0f6cf02ee9b32e48a55a642574bb89e12b47ce9df82f834f383d20e50fd4 =
      0x3fe58db37bb7619193bcf6bc0831d0a95185a597f60f41bde8a38e8cc5e322a4 := by
  decide +kernel

theorem part84 :
    Sha256.hashChunks file.chunk 16 1344
      0x3fe58db37bb7619193bcf6bc0831d0a95185a597f60f41bde8a38e8cc5e322a4 =
      0xee3950795764d990069061c7ed06afcba3bafdf61df9a4c70eacb0348a5e76dc := by
  decide +kernel

theorem part85 :
    Sha256.hashChunks file.chunk 16 1360
      0xee3950795764d990069061c7ed06afcba3bafdf61df9a4c70eacb0348a5e76dc =
      0xbf2de4b84be6feedda9f5a009aca2f60ad9e3abfa2237e97c9c6ac0ea5869dd8 := by
  decide +kernel

theorem part86 :
    Sha256.hashChunks file.chunk 16 1376
      0xbf2de4b84be6feedda9f5a009aca2f60ad9e3abfa2237e97c9c6ac0ea5869dd8 =
      0xe220715c33679ad846b6c677293497a4218500049b06d2ae6c5cea6731bf6490 := by
  decide +kernel

theorem part87 :
    Sha256.hashChunks file.chunk 16 1392
      0xe220715c33679ad846b6c677293497a4218500049b06d2ae6c5cea6731bf6490 =
      0xd3bdbfda6910a37baa6ad496a21f23097312ddf86204ef89d8b168374bc245b0 := by
  decide +kernel

end Leap.Bytes.LeapAsm.FileSha
