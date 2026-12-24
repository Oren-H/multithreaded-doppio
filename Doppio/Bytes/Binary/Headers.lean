module

public import Doppio.Bytes.Binary.Data

/-!
# What the file says of itself

The header of `checker/bin/doppio` and its program headers, read from the bytes of `Doppio.binary`.

Written by `checker/maker/bytes_layer.py`; not to be edited.
-/

@[expose] public section

namespace Doppio

/-- **The headers of the binary.** It is a 64-bit little-endian ELF file (the first four bytes, the class 2, the data
encoding 1); an executable with fixed addresses (`e_type` 2) for x86-64 (`e_machine` 62); its first instruction is at
`0x401000`; and it has these segments: type, flags (1 execute, 2 write, 4 read), offset in the file, address, bytes in the file,
bytes in memory. No segment has the type 3 (an interpreter), and no loaded segment may be written to. -/
theorem binary_headers :
    binary.num 0 4 = 0x464c457f ∧ binary.num 4 1 = 2 ∧ binary.num 5 1 = 1 ∧ binary.num 16 2 = 2 ∧
      binary.num 18 2 = 62 ∧ binary.entry = 0x401000 ∧ binary.segments = [
        ⟨0x1, 5, 0x1000, 0x401000, 890, 890⟩,
        ⟨0x1, 4, 0x2000, 0x402000, 493, 493⟩,
        ⟨0x1, 5, 0x3000, 0x20000000, 223812, 223812⟩,
        ⟨0x1, 4, 0x3a000, 0x30000000, 4442672, 4442672⟩,
        ⟨0x6474e551, 6, 0x0, 0x0, 0, 0⟩] := by
  decide +kernel

end Doppio
