module

public import Leap.Bytes.LeapAsm.File

/-!
# The SHA-256 of the file, the chunks 2560 to 2687

Written by `checker/maker/file_lean.py` from `checker/bin/leap-asm`,
sha256 `f00ffb0aad291c9fc285c9c23d96e3ff2b0d7ac0c708f8337fec8017f86976df`. Not to be edited:
`python3 -I -B checker/maker/file_lean.py --check` compares this file with what the script writes.

File 21 of 23. Each theorem says what the hash value is after 16 more chunks of `file` (16 blocks to a
chunk); Lean's kernel checks it by running `Leap.Bytes.Sha256.hashChunks`.
-/

public section

namespace Leap.Bytes.LeapAsm.FileSha

open Leap.Bytes

theorem part160 :
    Sha256.hashChunks file.chunk 16 2560
      0xee6422be183c21dd05980ea72ba5253b03c2929cb97a8d81264f065dc2637294 =
      0x6b0733faa229a9e1168cb063809160782c84767cd86462c35f91035bb25aa95d := by
  decide +kernel

theorem part161 :
    Sha256.hashChunks file.chunk 16 2576
      0x6b0733faa229a9e1168cb063809160782c84767cd86462c35f91035bb25aa95d =
      0x444bf55f5a8708f82b22148b23169fbae1662fc277100e823acb342a6d8822f4 := by
  decide +kernel

theorem part162 :
    Sha256.hashChunks file.chunk 16 2592
      0x444bf55f5a8708f82b22148b23169fbae1662fc277100e823acb342a6d8822f4 =
      0x45edc0cbceb7b570ba754b0c3af20a7abbe9297d4acb53133d9a9c130ea72cf6 := by
  decide +kernel

theorem part163 :
    Sha256.hashChunks file.chunk 16 2608
      0x45edc0cbceb7b570ba754b0c3af20a7abbe9297d4acb53133d9a9c130ea72cf6 =
      0x0c729942c9f1f5a71146e3246672d8c8b5277c4ca50996569f09376a6b4a68fe := by
  decide +kernel

theorem part164 :
    Sha256.hashChunks file.chunk 16 2624
      0x0c729942c9f1f5a71146e3246672d8c8b5277c4ca50996569f09376a6b4a68fe =
      0x140c8f7ea8765b88a68b28b017022d6a62565b3ea3b54744581fc9b945b25749 := by
  decide +kernel

theorem part165 :
    Sha256.hashChunks file.chunk 16 2640
      0x140c8f7ea8765b88a68b28b017022d6a62565b3ea3b54744581fc9b945b25749 =
      0x4a703658ae59039bf55db52b1344f5f4e8b9fc59f785ede9026a1cab5b28ea6f := by
  decide +kernel

theorem part166 :
    Sha256.hashChunks file.chunk 16 2656
      0x4a703658ae59039bf55db52b1344f5f4e8b9fc59f785ede9026a1cab5b28ea6f =
      0x8e98107b31b9df50f6a4eaac386ec1a683802f1a8b0f28eeae12b3e4f287abf4 := by
  decide +kernel

theorem part167 :
    Sha256.hashChunks file.chunk 16 2672
      0x8e98107b31b9df50f6a4eaac386ec1a683802f1a8b0f28eeae12b3e4f287abf4 =
      0x468a0f5460daad52d5293c6ff2a69b39a92a968d647144353967d8961a69653d := by
  decide +kernel

end Leap.Bytes.LeapAsm.FileSha
