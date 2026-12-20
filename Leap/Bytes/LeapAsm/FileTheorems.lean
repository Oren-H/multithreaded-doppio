module

public import Leap.Bytes.LeapAsm.FileSha

/-!
# The data files are the binary: its SHA-256, its headers, its segments

Written by `checker/maker/file_lean.py` from `checker/bin/leap-asm`,
sha256 `f00ffb0aad291c9fc285c9c23d96e3ff2b0d7ac0c708f8337fec8017f86976df`. Not to be edited:
`python3 -I -B checker/maker/file_lean.py --check` compares this file with what the script writes.

What these theorems say, together: the bytes that Lean holds of `checker/bin/leap-asm`
(`file`: the data files of the sections and `File.lean`) are 2986064 bytes whose SHA-256 is the
sha256 above; read as an ELF-64 file they have 5 program headers; and each of the sections
`.text`, `.rodata`, `.hand.text` and `.hand.rodata` is exactly one loaded segment of that file: its address, its size, its bytes.
The address of the file's first instruction is the address of the section `.text`.

So that the section data files hold the bytes the loader puts at those addresses rests on:
the file you run has that sha256 (`sha256sum`); `Leap/Bytes/Sha256.lean` is SHA-256, and two
different files do not have the same SHA-256; `Leap/Bytes/File.lean` reads the headers as the
ELF format says; and the loader does what the headers say. `checker/maker/bytes_lean.py` and
this script's own reading of the file are not trusted: Lean's kernel checks every theorem
below by evaluation, with no axiom but `propext` and `Quot.sound`.
-/

public section

namespace Leap.Bytes.LeapAsm

open Leap.Bytes

/-- **The bytes Lean holds of the file have the file's SHA-256**, and there are 2986064 of them. -/
theorem file_sha256 :
    file.sha256 = 0xf00ffb0aad291c9fc285c9c23d96e3ff2b0d7ac0c708f8337fec8017f86976df ∧ file.size = 2986064 := by
  refine ⟨?_, by decide +kernel⟩
  rw [File.sha256, Sha256.sha256_of_chunks (chunk := file.chunk) (size := file.size) (n := 2916)
    (by decide +kernel) FileSha.chunks_hash]
  decide +kernel

/-- **The file is a 64-bit ELF executable for x86-64**: its first instruction is at `0x401000`, and its
5 program headers of 56 bytes are at the offset 64. -/
theorem file_elf :
    file.isElf64 = true ∧ file.etype = 2 ∧ file.machine = 62 ∧ file.entry = 0x401000 ∧
      file.phoff = 64 ∧ file.phentsize = 56 ∧ file.phnum = 5 := by
  decide +kernel

/-- **A process of the file starts at the first byte of the section `.text`**: the address of the file's
first instruction (`e_entry`) is the address of `startText`, `0x401000`. -/
theorem file_entry :
    file.entry = startText.addr := by
  decide +kernel

/-- **The program headers of the file**: type, flags, offset in the file, address, physical address,
bytes in the file, bytes in memory, alignment. -/
theorem file_segments :
    file.segments = [
      ⟨0x1, 5, 0x1000, 0x401000, 0x401000, 0x3f8, 0x3f8, 0x1000⟩,
      ⟨0x1, 4, 0x2000, 0x402000, 0x402000, 0x1cc, 0x1cc, 0x1000⟩,
      ⟨0x1, 5, 0x3000, 0x20000000, 0x20000000, 0x1f49c, 0x1f49c, 0x1000⟩,
      ⟨0x1, 4, 0x23000, 0x30000000, 0x30000000, 0x290720, 0x290720, 0x1000⟩,
      ⟨0x6474e551, 6, 0x0, 0x0, 0x0, 0x0, 0x0, 0x8⟩] := by
  decide +kernel

/-- **The section `.text` is the loaded segment 0 of the file**: 1016 bytes at the offset `0x1000`,
loaded at `0x401000` to read and execute. The section's data file holds exactly those bytes. -/
theorem startText_is_segment :
    startText.IsSegment file (file.segment 0) ∧ (file.segment 0).flags = 5 := by
  decide +kernel

/-- **The section `.rodata` is the loaded segment 1 of the file**: 460 bytes at the offset `0x2000`,
loaded at `0x402000` to read. The section's data file holds exactly those bytes. -/
theorem startRodata_is_segment :
    startRodata.IsSegment file (file.segment 1) ∧ (file.segment 1).flags = 4 := by
  decide +kernel

/-- **The section `.hand.text` is the loaded segment 2 of the file**: 128156 bytes at the offset `0x3000`,
loaded at `0x20000000` to read and execute. The section's data file holds exactly those bytes. -/
theorem text_is_segment :
    text.IsSegment file (file.segment 2) ∧ (file.segment 2).flags = 5 := by
  decide +kernel

/-- **The section `.hand.rodata` is the loaded segment 3 of the file**: 2688800 bytes at the offset `0x23000`,
loaded at `0x30000000` to read. The section's data file holds exactly those bytes. -/
theorem rodata_is_segment :
    rodata.IsSegment file (file.segment 3) ∧ (file.segment 3).flags = 4 := by
  decide +kernel

end Leap.Bytes.LeapAsm
