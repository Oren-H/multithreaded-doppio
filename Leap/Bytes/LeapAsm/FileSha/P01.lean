module

public import Leap.Bytes.LeapAsm.File

/-!
# The SHA-256 of the file, the chunks 128 to 255

Written by `checker/maker/file_lean.py` from `checker/bin/leap-asm`,
sha256 `f00ffb0aad291c9fc285c9c23d96e3ff2b0d7ac0c708f8337fec8017f86976df`. Not to be edited:
`python3 -I -B checker/maker/file_lean.py --check` compares this file with what the script writes.

File 2 of 23. Each theorem says what the hash value is after 16 more chunks of `file` (16 blocks to a
chunk); Lean's kernel checks it by running `Leap.Bytes.Sha256.hashChunks`.
-/

public section

namespace Leap.Bytes.LeapAsm.FileSha

open Leap.Bytes

theorem part8 :
    Sha256.hashChunks file.chunk 16 128
      0xef1c2c8624319eca1a37ceae1688b03f786b08d786ab92c5d7cdcaad02aead2f =
      0xd2042687b03786b35c362359e1113bf5ec645bb9ce6abdba6bfb74dea21db0d5 := by
  decide +kernel

theorem part9 :
    Sha256.hashChunks file.chunk 16 144
      0xd2042687b03786b35c362359e1113bf5ec645bb9ce6abdba6bfb74dea21db0d5 =
      0xb843bc72b52812fac39d4dfd6bb37f0528e4b858a70e061a1d8fd6ecca0c0554 := by
  decide +kernel

theorem part10 :
    Sha256.hashChunks file.chunk 16 160
      0xb843bc72b52812fac39d4dfd6bb37f0528e4b858a70e061a1d8fd6ecca0c0554 =
      0x8b848ae646e158ebc663b86f3346216d757a94c56f2da8970b7d8f4e372048a8 := by
  decide +kernel

theorem part11 :
    Sha256.hashChunks file.chunk 16 176
      0x8b848ae646e158ebc663b86f3346216d757a94c56f2da8970b7d8f4e372048a8 =
      0x11995fac7fceae25f9d9c271980484043193f150a1ace9c546d840d84451d2d6 := by
  decide +kernel

theorem part12 :
    Sha256.hashChunks file.chunk 16 192
      0x11995fac7fceae25f9d9c271980484043193f150a1ace9c546d840d84451d2d6 =
      0x43116beebd8d102b73da2069e551949541b3c16737b49e09430979fd4c1e5b92 := by
  decide +kernel

theorem part13 :
    Sha256.hashChunks file.chunk 16 208
      0x43116beebd8d102b73da2069e551949541b3c16737b49e09430979fd4c1e5b92 =
      0x5e52e8b67f5f44fe26669bf0a6ea2b0a99268251519c6482c39bea3168387589 := by
  decide +kernel

theorem part14 :
    Sha256.hashChunks file.chunk 16 224
      0x5e52e8b67f5f44fe26669bf0a6ea2b0a99268251519c6482c39bea3168387589 =
      0xaa975e57c14c47bda5a719bba8da042836648153b3c8b2136ffffade401063cb := by
  decide +kernel

theorem part15 :
    Sha256.hashChunks file.chunk 16 240
      0xaa975e57c14c47bda5a719bba8da042836648153b3c8b2136ffffade401063cb =
      0x105987b63887d6b4611cc1277cd21175da2dee1a17a4f816ab94b762e0ac2a08 := by
  decide +kernel

end Leap.Bytes.LeapAsm.FileSha
