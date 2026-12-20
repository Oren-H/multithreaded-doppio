module

public import Leap.Bytes.LeapAsm.File

/-!
# The SHA-256 of the file, the chunks 1408 to 1535

Written by `checker/maker/file_lean.py` from `checker/bin/leap-asm`,
sha256 `f00ffb0aad291c9fc285c9c23d96e3ff2b0d7ac0c708f8337fec8017f86976df`. Not to be edited:
`python3 -I -B checker/maker/file_lean.py --check` compares this file with what the script writes.

File 12 of 23. Each theorem says what the hash value is after 16 more chunks of `file` (16 blocks to a
chunk); Lean's kernel checks it by running `Leap.Bytes.Sha256.hashChunks`.
-/

public section

namespace Leap.Bytes.LeapAsm.FileSha

open Leap.Bytes

theorem part88 :
    Sha256.hashChunks file.chunk 16 1408
      0xd3bdbfda6910a37baa6ad496a21f23097312ddf86204ef89d8b168374bc245b0 =
      0x8fc31dac36387a22276a05ab95ce6efa8aff8cbf860bf06b014d14905a40af78 := by
  decide +kernel

theorem part89 :
    Sha256.hashChunks file.chunk 16 1424
      0x8fc31dac36387a22276a05ab95ce6efa8aff8cbf860bf06b014d14905a40af78 =
      0x322f0fcfcc76d1d62679229a6dd91ad7878c48b817cd622599b65921fe7f0e5d := by
  decide +kernel

theorem part90 :
    Sha256.hashChunks file.chunk 16 1440
      0x322f0fcfcc76d1d62679229a6dd91ad7878c48b817cd622599b65921fe7f0e5d =
      0x7e208119a8ffe11274544f137d1ed926b4964c35a36afc64b592ef79fc0b8907 := by
  decide +kernel

theorem part91 :
    Sha256.hashChunks file.chunk 16 1456
      0x7e208119a8ffe11274544f137d1ed926b4964c35a36afc64b592ef79fc0b8907 =
      0x034ae7d3e666e93c2f3f4e871df0936b53c599127d59e432d15ef2cc0bc682a9 := by
  decide +kernel

theorem part92 :
    Sha256.hashChunks file.chunk 16 1472
      0x034ae7d3e666e93c2f3f4e871df0936b53c599127d59e432d15ef2cc0bc682a9 =
      0x88c11bd25ec72138ebaaf661276adfe4998809b0cc7b96e1767e58557933ccde := by
  decide +kernel

theorem part93 :
    Sha256.hashChunks file.chunk 16 1488
      0x88c11bd25ec72138ebaaf661276adfe4998809b0cc7b96e1767e58557933ccde =
      0x35a43414bbfe43defbf4d1f2ad9c32827f7ca13ba781652e11e2df65fb5441e4 := by
  decide +kernel

theorem part94 :
    Sha256.hashChunks file.chunk 16 1504
      0x35a43414bbfe43defbf4d1f2ad9c32827f7ca13ba781652e11e2df65fb5441e4 =
      0xf4d7d2558a9e8bc2cab2508773dbbc668f275617f3b5fbb61d9eb895dee59af4 := by
  decide +kernel

theorem part95 :
    Sha256.hashChunks file.chunk 16 1520
      0xf4d7d2558a9e8bc2cab2508773dbbc668f275617f3b5fbb61d9eb895dee59af4 =
      0x0a1bcbc5147a337df6ab0b4cc7d681f27d5755cf591a7202218adf03339a8b67 := by
  decide +kernel

end Leap.Bytes.LeapAsm.FileSha
