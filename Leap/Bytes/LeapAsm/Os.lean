module

public import Leap.Bytes.Walk
public import Leap.Bytes.LeapAsm.Labels
public import Leap.Bytes.LeapAsm.StartText

/-!
# The six system-call routines of `leap-asm`, read from its bytes

`checker/start/os.s` is not read by Lean: its six routines execute `syscall`, which is not in Kraken's syntax. Its
bytes are read here. The section `.text` of `checker/bin/leap-asm` holds the start code (`_start.s`) from its first
byte to the offset `oOs`, and from there to its last byte the six routines, one after the other. This file states,
for each routine, the offset of its symbol and what the decoder reads there, one equation for each instruction:

    movl $N, %eax        N the number of the system call: 257, 5, 9, 28, 1, 231
    syscall              `Decoded.syscall`
    retq                 for `os_exit`: a jump back to `os_exit`

and `os_routines`: read one after the other from `oOs`, the eighteen instructions end at the last byte of `.text`.
With `start_is_code` (`Leap/Bytes/LeapAsm/Theorems.lean`) every byte of `.text` is a byte of an instruction that
is stated in Lean: 216 instructions of the start code and these 18, 1,016 bytes.

Every theorem is checked by Lean's kernel by evaluation of `decode` on the bytes of
`Leap/Bytes/LeapAsm/StartText.lean`.
-/

@[expose] public section

namespace Leap.Bytes.LeapAsm

/-- **The offset in `.text` at which the routines of `os.s` begin**, and the start code ends. -/
def oOs : Nat := 967

/-- `movl $n, %eax` as the decoder gives it. -/
abbrev movEax (n : Int64) : Decoded :=
  .instr (.regular .W64 .W32 (.mov (.reg (.low .rax .W32)) (.imm (.int64 n))))

/-- `retq` as the decoder gives it. -/
abbrev retq : Decoded := .instr (.regular .W64 .W64 .ret)

/-- A jump over `rel` bytes, counted from the end of the instruction, as the decoder gives it. -/
abbrev jmpRel (rel : Int64) : Decoded := .instr (.regular .W64 .W64 (.jmp (.rel (.int64 rel))))

/-- **The instructions the decoder reads from the offset `o` on, `k` of them one after the other, and the offset
after the last**; `none` when one of them is no instruction of the table. -/
def decodeRun (s : Section) : Nat → Nat → Option (List Decoded × Nat)
  | 0, o => some ([], o)
  | k + 1, o => (decode (s.bytes o 15)).bind fun (d, n) => (decodeRun s k (o + n)).map fun (ds, e) => (d :: ds, e)

/-! ## `os_openat`: the system call 257, at the offset 967 -/

/-- The symbol `os_openat` is at the offset 967 of `.text`. -/
theorem os_openat_at : labels.label? "os_openat" = some (startText.at 967) := by
  decide +kernel

theorem os_openat_mov : decode (startText.bytes 967 15) = some (movEax 257, 5) := by
  decide +kernel

theorem os_openat_syscall : decode (startText.bytes 972 15) = some (.syscall, 2) := by
  decide +kernel

theorem os_openat_ret : decode (startText.bytes 974 15) = some (retq, 1) := by
  decide +kernel

/-! ## `os_fstat`: the system call 5, at the offset 975 -/

/-- The symbol `os_fstat` is at the offset 975 of `.text`. -/
theorem os_fstat_at : labels.label? "os_fstat" = some (startText.at 975) := by
  decide +kernel

theorem os_fstat_mov : decode (startText.bytes 975 15) = some (movEax 5, 5) := by
  decide +kernel

theorem os_fstat_syscall : decode (startText.bytes 980 15) = some (.syscall, 2) := by
  decide +kernel

theorem os_fstat_ret : decode (startText.bytes 982 15) = some (retq, 1) := by
  decide +kernel

/-! ## `os_mmap`: the system call 9, at the offset 983 -/

/-- The symbol `os_mmap` is at the offset 983 of `.text`. -/
theorem os_mmap_at : labels.label? "os_mmap" = some (startText.at 983) := by
  decide +kernel

theorem os_mmap_mov : decode (startText.bytes 983 15) = some (movEax 9, 5) := by
  decide +kernel

theorem os_mmap_syscall : decode (startText.bytes 988 15) = some (.syscall, 2) := by
  decide +kernel

theorem os_mmap_ret : decode (startText.bytes 990 15) = some (retq, 1) := by
  decide +kernel

/-! ## `os_madvise`: the system call 28, at the offset 991 -/

/-- The symbol `os_madvise` is at the offset 991 of `.text`. -/
theorem os_madvise_at : labels.label? "os_madvise" = some (startText.at 991) := by
  decide +kernel

theorem os_madvise_mov : decode (startText.bytes 991 15) = some (movEax 28, 5) := by
  decide +kernel

theorem os_madvise_syscall : decode (startText.bytes 996 15) = some (.syscall, 2) := by
  decide +kernel

theorem os_madvise_ret : decode (startText.bytes 998 15) = some (retq, 1) := by
  decide +kernel

/-! ## `os_write`: the system call 1, at the offset 999 -/

/-- The symbol `os_write` is at the offset 999 of `.text`. -/
theorem os_write_at : labels.label? "os_write" = some (startText.at 999) := by
  decide +kernel

theorem os_write_mov : decode (startText.bytes 999 15) = some (movEax 1, 5) := by
  decide +kernel

theorem os_write_syscall : decode (startText.bytes 1004 15) = some (.syscall, 2) := by
  decide +kernel

theorem os_write_ret : decode (startText.bytes 1006 15) = some (retq, 1) := by
  decide +kernel

/-! ## `os_exit`: the system call 231, at the offset 1007 -/

/-- The symbol `os_exit` is at the offset 1007 of `.text`. -/
theorem os_exit_at : labels.label? "os_exit" = some (startText.at 1007) := by
  decide +kernel

theorem os_exit_mov : decode (startText.bytes 1007 15) = some (movEax 231, 5) := by
  decide +kernel

theorem os_exit_syscall : decode (startText.bytes 1012 15) = some (.syscall, 2) := by
  decide +kernel

/-- The jump goes 9 bytes back from the end of the instruction, the offset 1016: to `os_exit`. -/
theorem os_exit_jmp : decode (startText.bytes 1014 15) = some (jmpRel (-9), 2) := by
  decide +kernel

/-! ## The six routines together -/

/-- **From the end of the start code to the last byte of `.text`, the decoder reads the six routines**: eighteen
instructions, one after the other, and the last ends at the last byte of the section. -/
theorem os_routines :
    decodeRun startText 18 oOs =
      some ([movEax 257, .syscall, retq, movEax 5, .syscall, retq, movEax 9, .syscall, retq,
             movEax 28, .syscall, retq, movEax 1, .syscall, retq, movEax 231, .syscall, jmpRel (-9)],
            startText.size) := by
  decide +kernel

/-- The jump that ends `os_exit` (2 bytes at the offset 1014) ends at the last byte of `.text`. -/
theorem os_exit_end : 1014 + 2 = startText.size := by
  decide

end Leap.Bytes.LeapAsm
