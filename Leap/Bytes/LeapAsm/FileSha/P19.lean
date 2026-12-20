module

public import Leap.Bytes.LeapAsm.File

/-!
# The SHA-256 of the file, the chunks 2432 to 2559

Written by `checker/maker/file_lean.py` from `checker/bin/leap-asm`,
sha256 `f00ffb0aad291c9fc285c9c23d96e3ff2b0d7ac0c708f8337fec8017f86976df`. Not to be edited:
`python3 -I -B checker/maker/file_lean.py --check` compares this file with what the script writes.

File 20 of 23. Each theorem says what the hash value is after 16 more chunks of `file` (16 blocks to a
chunk); Lean's kernel checks it by running `Leap.Bytes.Sha256.hashChunks`.
-/

public section

namespace Leap.Bytes.LeapAsm.FileSha

open Leap.Bytes

theorem part152 :
    Sha256.hashChunks file.chunk 16 2432
      0xb8f6838761d8ef52a47e815f70f34a8fa79da03b5a1597d50578712e385e84b2 =
      0x9dcd6212f8fa16c86c1cd72456c0d8ca86a719bf785cba659d4404305dbf96f4 := by
  decide +kernel

theorem part153 :
    Sha256.hashChunks file.chunk 16 2448
      0x9dcd6212f8fa16c86c1cd72456c0d8ca86a719bf785cba659d4404305dbf96f4 =
      0xc46f44291ff8fb0c6fba9e5fda23aebc7f4ca9538b9e5bed3f6a26046cd7c82e := by
  decide +kernel

theorem part154 :
    Sha256.hashChunks file.chunk 16 2464
      0xc46f44291ff8fb0c6fba9e5fda23aebc7f4ca9538b9e5bed3f6a26046cd7c82e =
      0x661f2965b660bc29c7bbefc93c84eb613d24cd2915bda5852da80af22151f8a3 := by
  decide +kernel

theorem part155 :
    Sha256.hashChunks file.chunk 16 2480
      0x661f2965b660bc29c7bbefc93c84eb613d24cd2915bda5852da80af22151f8a3 =
      0x30dd217f4fce9d1e91a24867dcf0da2acd989733381d84a44d9104b22ac35b08 := by
  decide +kernel

theorem part156 :
    Sha256.hashChunks file.chunk 16 2496
      0x30dd217f4fce9d1e91a24867dcf0da2acd989733381d84a44d9104b22ac35b08 =
      0xe586cf49ff4213bff68f2b60b5ec0d28a74386e09f45930e81153cc7c0179ed4 := by
  decide +kernel

theorem part157 :
    Sha256.hashChunks file.chunk 16 2512
      0xe586cf49ff4213bff68f2b60b5ec0d28a74386e09f45930e81153cc7c0179ed4 =
      0x57156f08ca469368c5aa17ccbf5f7062973af66cba896ffa3c498c92432fc8ba := by
  decide +kernel

theorem part158 :
    Sha256.hashChunks file.chunk 16 2528
      0x57156f08ca469368c5aa17ccbf5f7062973af66cba896ffa3c498c92432fc8ba =
      0x10c911024f689793d644282f1f0354d8de9ae15e9126bea76a3498e2144ddf08 := by
  decide +kernel

theorem part159 :
    Sha256.hashChunks file.chunk 16 2544
      0x10c911024f689793d644282f1f0354d8de9ae15e9126bea76a3498e2144ddf08 =
      0xee6422be183c21dd05980ea72ba5253b03c2929cb97a8d81264f065dc2637294 := by
  decide +kernel

end Leap.Bytes.LeapAsm.FileSha
