module

public import Leap.Bytes.Binary.File

/-!
# The SHA-256 of the file, the chunks 0 to 127

Written by `checker/maker/file_lean.py` from `checker/bin/leap`,
sha256 `287a0f1d4ebb4363391d1501699422317b9c301a72bf23f06031b6fb4b1b4aa5`. Not to be edited:
`python3 -I -B checker/maker/file_lean.py --check` compares this file with what the script writes.

File 1 of 23. Each theorem says what the hash value is after 16 more chunks of `file` (16 blocks to a
chunk); Lean's kernel checks it by running `Leap.Bytes.Sha256.hashChunks`.
-/

public section

namespace Leap.Bytes.Binary.FileSha

open Leap.Bytes

theorem part0 :
    Sha256.hashChunks file.chunk 16 0
      0x6a09e667bb67ae853c6ef372a54ff53a510e527f9b05688c1f83d9ab5be0cd19 =
      0x8a16cb07328c9b29ba1c2a5d492c6a5f0ee2e8f6a8a8f9582af7e3af1f1b07ab := by
  decide +kernel

theorem part1 :
    Sha256.hashChunks file.chunk 16 16
      0x8a16cb07328c9b29ba1c2a5d492c6a5f0ee2e8f6a8a8f9582af7e3af1f1b07ab =
      0xcb4970e1205f780940c67df3e4dc79eaa13bce5c714c7cea3c6233c4029b3fac := by
  decide +kernel

theorem part2 :
    Sha256.hashChunks file.chunk 16 32
      0xcb4970e1205f780940c67df3e4dc79eaa13bce5c714c7cea3c6233c4029b3fac =
      0x6ec76f2614212980bea8ccd69a5672298dea7672ed4e90a6edd9f9b6039aa165 := by
  decide +kernel

theorem part3 :
    Sha256.hashChunks file.chunk 16 48
      0x6ec76f2614212980bea8ccd69a5672298dea7672ed4e90a6edd9f9b6039aa165 =
      0xbac56401c3431687de59a24202804358b47198819a4dc0b27bf66ac9c3e2c60e := by
  decide +kernel

theorem part4 :
    Sha256.hashChunks file.chunk 16 64
      0xbac56401c3431687de59a24202804358b47198819a4dc0b27bf66ac9c3e2c60e =
      0x0ee5d999fc3e10def739cb1c4eec1fcaa59f2e47641a60bee08c730360551ea0 := by
  decide +kernel

theorem part5 :
    Sha256.hashChunks file.chunk 16 80
      0x0ee5d999fc3e10def739cb1c4eec1fcaa59f2e47641a60bee08c730360551ea0 =
      0xd05e1e239508d5614963470e3940e2e294efbee6ac30fecb4bc89bc7773ac021 := by
  decide +kernel

theorem part6 :
    Sha256.hashChunks file.chunk 16 96
      0xd05e1e239508d5614963470e3940e2e294efbee6ac30fecb4bc89bc7773ac021 =
      0x1f0a25f428db07ac95828c8cdc0fcec94464f2da85fca48e6201839062cbbfe4 := by
  decide +kernel

theorem part7 :
    Sha256.hashChunks file.chunk 16 112
      0x1f0a25f428db07ac95828c8cdc0fcec94464f2da85fca48e6201839062cbbfe4 =
      0xb5a1f4210484c481dd9971d93575651033c19c4d14e03bd7ee3edd2573f75540 := by
  decide +kernel

end Leap.Bytes.Binary.FileSha
