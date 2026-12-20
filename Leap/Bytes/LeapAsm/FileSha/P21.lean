module

public import Leap.Bytes.LeapAsm.File

/-!
# The SHA-256 of the file, the chunks 2688 to 2815

Written by `checker/maker/file_lean.py` from `checker/bin/leap-asm`,
sha256 `f00ffb0aad291c9fc285c9c23d96e3ff2b0d7ac0c708f8337fec8017f86976df`. Not to be edited:
`python3 -I -B checker/maker/file_lean.py --check` compares this file with what the script writes.

File 22 of 23. Each theorem says what the hash value is after 16 more chunks of `file` (16 blocks to a
chunk); Lean's kernel checks it by running `Leap.Bytes.Sha256.hashChunks`.
-/

public section

namespace Leap.Bytes.LeapAsm.FileSha

open Leap.Bytes

theorem part168 :
    Sha256.hashChunks file.chunk 16 2688
      0x468a0f5460daad52d5293c6ff2a69b39a92a968d647144353967d8961a69653d =
      0x8db91e9d23f8aa4d3675959424efd8a85b4fca798b1d6c1de50c64542be21ba0 := by
  decide +kernel

theorem part169 :
    Sha256.hashChunks file.chunk 16 2704
      0x8db91e9d23f8aa4d3675959424efd8a85b4fca798b1d6c1de50c64542be21ba0 =
      0x6b9e22584d70c521c6d57e8864b16284da77ebdd9c266de0856decdb5a51ef5c := by
  decide +kernel

theorem part170 :
    Sha256.hashChunks file.chunk 16 2720
      0x6b9e22584d70c521c6d57e8864b16284da77ebdd9c266de0856decdb5a51ef5c =
      0xb162768539987020690a8ddfe316ea3887aef0ec03f0aa67913276c0a1d12d9a := by
  decide +kernel

theorem part171 :
    Sha256.hashChunks file.chunk 16 2736
      0xb162768539987020690a8ddfe316ea3887aef0ec03f0aa67913276c0a1d12d9a =
      0x1ef77583fc9665384716cc0a1fee3095c4ad90c514674b0fe4a648785e38cb34 := by
  decide +kernel

theorem part172 :
    Sha256.hashChunks file.chunk 16 2752
      0x1ef77583fc9665384716cc0a1fee3095c4ad90c514674b0fe4a648785e38cb34 =
      0x9ccfd2bdd1e506cb2d04191b9e4814358a1b9b08578356348dc59dcb70749503 := by
  decide +kernel

theorem part173 :
    Sha256.hashChunks file.chunk 16 2768
      0x9ccfd2bdd1e506cb2d04191b9e4814358a1b9b08578356348dc59dcb70749503 =
      0xc2c84ee95f1c57aaa6adae04a2026e7da5df1e18bad62656af60f7a4e9d24340 := by
  decide +kernel

theorem part174 :
    Sha256.hashChunks file.chunk 16 2784
      0xc2c84ee95f1c57aaa6adae04a2026e7da5df1e18bad62656af60f7a4e9d24340 =
      0xb702337d749ca02eea763e9caf2c43ee15720aa63637b5f7e07159dc2d2335ce := by
  decide +kernel

theorem part175 :
    Sha256.hashChunks file.chunk 16 2800
      0xb702337d749ca02eea763e9caf2c43ee15720aa63637b5f7e07159dc2d2335ce =
      0xc534791a5099832c282006f8bd63bce132ca3db734dfc673afeebbdd38129634 := by
  decide +kernel

end Leap.Bytes.LeapAsm.FileSha
