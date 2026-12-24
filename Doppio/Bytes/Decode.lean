module

public import Kraken.X64.Syntax

open Kraken.X64

/-!
# The decoder: what an x86-64 processor reads from the bytes of an instruction

`decode bs` reads ONE instruction from the front of the bytes `bs` and gives it in Kraken's syntax
(`Kraken/X64/Syntax.lean`), with its length in bytes. The theorems about the bytes say that a code
section of the binary, decoded by this function instruction after instruction, is the program that the statement
about the checker's text (`Doppio/Statement/TwoCalls.lean`) is about.

**This file is trusted, and nothing proves it.** It is the claim that a processor in 64-bit mode reads these bytes
as these instructions: which operation, which operands, how many bytes. It is written from the instruction format
and the opcode map of the Intel 64 manual (volume 2, chapter 2 and appendix A) and of the AMD64 manual (volume 3),
and is meant to be read against them. It does not know the assembly text, the assembler or Kraken's parser: what it
says of some bytes depends on these bytes alone. An instruction can have a second encoding that the table does not
have (`push` of a 4-byte number, `xchg` with `rax`): those bytes are `none`. The program has none of them.

What it covers: the opcode rows that occur in the program, and with them these families, also where a row of them does
not occur:
* the eight binary operations of `00..3F` and of `80`, `81`, `83`;
* the sixteen conditions of `70+cc`, `0F 40+cc`, `0F 80+cc` and `0F 90+cc`;
* the eight registers of `50+r`, `58+r`, `B8+r` and `0F C8+r`;
* the shifts `shl`, `shr` and `sar` in the rows `C1`, `D1`, `D3` (the rotates of this group are not in the table).
Everything else is `none`: no other prefix than the operand-size prefix `66` and REX, no segment, lock or repeat prefix,
no address-size prefix, no VEX or EVEX, no opcode outside the table below.

What an answer of `decode` means is `Decoded.interp` (`Doppio/Bytes/Meaning.lean`): Kraken's semantics of the
instruction. Two rows are of a kind of their own:
* `0F 18 /1` with a memory operand, `prefetcht0`: a hint that the memory at this address will be read soon. By it a
  processor changes no register, no flag and no byte of memory, and it raises no fault for the address; Kraken's
  semantics goes on to the next instruction and counts no access to memory.
* `0F 05`, the system call, which the six routines of `checker/start/os.s` execute. It is outside Kraken's syntax: it
  is read as `Decoded.syscall`, and no meaning is given to it.

The format, in the order of the bytes:

    [66]  [REX = 0100WRXB]  opcode (one byte, or 0F and one byte)  [ModRM = mod reg rm]  [SIB = scale index base]
    [displacement: 1 or 4 bytes]  [immediate: 1, 2, 4 or 8 bytes]

A displacement, a relative target and an immediate are little-endian and signed. Kraken's syntax holds a constant as
a 64-bit number (`ConstExpr.int64`); the decoder gives a displacement and a relative target sign-extended to 64 bits,
and an immediate sign-extended to the width of the operation and taken as a number below `2 ^ width` (Kraken's
semantics reads only the low `width` bits of an immediate: `Operand.interp`).
-/

@[expose] public section

namespace Doppio.Bytes

/-- **What the bytes of one instruction say.** -/
inductive Decoded where
  /-- An instruction of Kraken's syntax in which every constant is a number. A relative jump or call holds its
  distance from the end of the instruction (`RelRegOrMem.rel`), an operand at `disp(%rip)` its distance from the end
  of the instruction (`RegOrRip.rip`): Kraken's semantics adds the address after the instruction to both. -/
  | instr (i : Instr)
  /-- A conditional jump over `rel` bytes, counted from the end of the instruction. Kraken's syntax names the target
  of a conditional jump by a label and has no form with a number, so the decoder has this one. -/
  | jcc (cc : CondCode) (rel : Int64)
  /-- The system call `syscall` (`0F 05`): the processor enters the operating system. Kraken's syntax has no such
  instruction and its semantics no meaning for it; no instruction of a text resolves to it (`resolve`), and
  `Decoded.interp` gives it no meaning. The decoder reads it so that the bytes of a routine that makes a system call
  can be stated. -/
  | syscall
  deriving DecidableEq, Repr

/-- **The prefixes of an instruction.** -/
structure Prefixes where
  /-- The operand-size prefix `66` is there. -/
  opsize : Bool
  /-- A REX prefix `40..4F` is there. -/
  rex : Bool
  /-- REX.W: the operation is 64 bits wide. -/
  w : Bool
  /-- REX.R, as 8 or 0: the high bit of the register field of ModRM. -/
  r : Nat
  /-- REX.X, as 8 or 0: the high bit of the index field of SIB. -/
  x : Nat
  /-- REX.B, as 8 or 0: the high bit of the r/m field of ModRM, of the base field of SIB, of a register in the
  opcode. -/
  b : Nat

/-- The general registers by their number in an encoding. -/
def reg64 : Nat → Reg64
  | 0 => .rax | 1 => .rcx | 2 => .rdx | 3 => .rbx | 4 => .rsp | 5 => .rbp | 6 => .rsi | 7 => .rdi
  | 8 => .r8 | 9 => .r9 | 10 => .r10 | 11 => .r11 | 12 => .r12 | 13 => .r13 | 14 => .r14 | _ => .r15

/-- The register number `n` at the width `w`. A byte register 4..7 without a REX prefix is `ah, ch, dh, bh`; with
one it is the low byte of `rsp, rbp, rsi, rdi`. -/
def reg (p : Prefixes) : (w : Width) → Nat → Reg w
  | .W8, n =>
    if p.rex then .low (reg64 n) .W8
    else match n with
      | 4 => .ah | 5 => .ch | 6 => .dh | 7 => .bh
      | n => .low (reg64 n) .W8
  | .W16, n => .low (reg64 n) .W16
  | .W32, n => .low (reg64 n) .W32
  | .W64, n => .low (reg64 n) .W64

/-- The conditions by their number (the low four bits of the opcodes `70+cc`, `0F 40+cc`, `0F 80+cc`, `0F 90+cc`). -/
def cond : Nat → CondCode
  | 0 => .o | 1 => .no | 2 => .c | 3 => .nc | 4 => .z | 5 => .nz | 6 => .be | 7 => .a
  | 8 => .s | 9 => .ns | 10 => .p | 11 => .np | 12 => .l | 13 => .ge | 14 => .le | _ => .g

/-- The scale field of SIB: the index register counts 1, 2, 4 or 8 times (Kraken writes the factor as a width). -/
def scale : Nat → Width
  | 0 => .W8 | 1 => .W16 | 2 => .W32 | _ => .W64

/-- The width of an operation that is not a byte operation: 64 bits with REX.W, 16 with the prefix `66`, else 32. -/
def Prefixes.width (p : Prefixes) : Width :=
  if p.w then .W64 else if p.opsize then .W16 else .W32

/-- The bytes of the immediate of such an operation: 2 at 16 bits, else 4 (a 64-bit operation takes 4 bytes and
sign-extends them). -/
def Prefixes.immBytes (p : Prefixes) : Nat :=
  if p.w then 4 else if p.opsize then 2 else 4

/-- The number in the first `n` bytes of `bs`, little-endian, and the bytes after them. -/
def num : Nat → List Nat → Option (Nat × List Nat)
  | 0, bs => some (0, bs)
  | _ + 1, [] => none
  | n + 1, b :: bs => (num n bs).map fun (v, rest) => (b + 256 * v, rest)

/-- The number `v` of `n` bytes read as signed, modulo `2 ^ bits` (sign-extended to `bits` bits). -/
def signed (n bits v : Nat) : Nat :=
  if v < 2 ^ (8 * n - 1) then v else v + 2 ^ bits - 2 ^ (8 * n)

/-- A signed number of `n` bytes as a 64-bit number: a displacement or a relative target. -/
def rel (n : Nat) (bs : List Nat) : Option (Int64 × List Nat) :=
  (num n bs).map fun (v, rest) => (Int64.ofNat (signed n 64 v), rest)

/-- An immediate of `n` bytes of an operation of the width `w`. -/
def imm (n : Nat) (w : Width) (bs : List Nat) : Option (ConstExpr × List Nat) :=
  (num n bs).map fun (v, rest) => (.int64 (Int64.ofNat (signed n w.bits v)), rest)

/-- The r/m operand of ModRM: a register number or a memory operand. -/
inductive RM where
  | reg (n : Nat)
  | mem (a : AddrExpr)

/-- The r/m operand at the width `w`. -/
def rmAt (p : Prefixes) (w : Width) : RM → RegOrMem w
  | .reg n => .reg (reg p w n)
  | .mem a => .mem a

/-- **ModRM, with its SIB byte and its displacement**: the register field (with REX.R) and the r/m operand.

`mod = 3`: the r/m operand is the register `rm` (with REX.B). Otherwise it is a memory operand:
* `rm = 4`: a SIB byte follows. Its index (with REX.X) is no index when it is 4; its base (with REX.B) is the base
  register, except that base 5 with `mod = 0` is no base and a 4-byte displacement;
* `rm = 5` with `mod = 0`: a 4-byte displacement from the address after the instruction (`disp(%rip)`);
* else the base register `rm` (with REX.B);
and after a base register `mod` gives the displacement: 0 none, 1 one byte, 2 four bytes. -/
def modrm (p : Prefixes) : List Nat → Option (Nat × RM × List Nat)
  | [] => none
  | m :: bs =>
    let mod := m / 64
    let r := m / 8 % 8 + p.r
    let rm := m % 8
    let mem (base : Option RegOrRip) (idx : Option AddrIndex) (n : Nat) (bs : List Nat) :=
      (rel n bs).map fun (d, rest) => (r, RM.mem ⟨base, idx, .int64 d⟩, rest)
    let dispBytes := if mod = 0 then 0 else if mod = 1 then 1 else 4
    if mod = 3 then some (r, .reg (rm + p.b), bs)
    else if rm = 4 then
      match bs with
      | [] => none
      | s :: bs =>
        let index := s / 8 % 8 + p.x
        let idx := if index = 4 then none else some ⟨reg64 index, scale (s / 64)⟩
        if s % 8 = 5 ∧ mod = 0 then mem none idx 4 bs
        else mem (some (.reg (reg64 (s % 8 + p.b)))) idx dispBytes bs
    else if rm = 5 ∧ mod = 0 then mem (some .rip) none 4 bs
    else mem (some (.reg (reg64 (rm + p.b)))) none dispBytes bs

/-- A decoded instruction and the bytes after it. -/
abbrev Out := Option (Decoded × List Nat)

/-- The instruction `op` of the width `w`, in 64-bit mode (64-bit addresses). -/
def ok {w : Width} (op : Operation w) (rest : List Nat) : Out :=
  some (.instr (.regular .W64 w op), rest)

/-- The eight binary operations by their number: bits 3..5 of the opcodes `00..3F`, the register field of
`80`, `81`, `83`. -/
def binop {w : Width} : Nat → RegOrMem w → Operand w → Operation w
  | 0 => .add | 1 => .or | 2 => .adc | 3 => .sbb | 4 => .and | 5 => .sub | 6 => .xor | _ => .cmp

/-- The shifts by the register field of `C1`, `D1`, `D3`. -/
def shift {w : Width} : Nat → Option (RegOrMem w → ShiftCountExpr → Operation w)
  | 4 => some .shl | 5 => some .shr | 7 => some .sar | _ => none

/-- **The opcode map, one-byte opcodes.** `E` is the r/m operand, `G` the register of the register field, `I` an
immediate, `v` the width `Prefixes.width`, `b` a byte, `/n` the register field as part of the opcode. -/
def row (p : Prefixes) (op : Nat) (bs : List Nat) : Out :=
  let v := p.width
  if op < 0x40 then
    let k := op / 8
    match op % 8 with
    -- 00+8k  op Eb, Gb
    | 0 => (modrm p bs).bind fun (r, m, rest) => ok (binop k (rmAt p .W8 m) (.regOrMem (.reg (reg p .W8 r)))) rest
    -- 01+8k  op Ev, Gv
    | 1 => (modrm p bs).bind fun (r, m, rest) => ok (binop k (rmAt p v m) (.regOrMem (.reg (reg p v r)))) rest
    -- 02+8k  op Gb, Eb
    | 2 => (modrm p bs).bind fun (r, m, rest) => ok (binop k (.reg (reg p .W8 r)) (.regOrMem (rmAt p .W8 m))) rest
    -- 03+8k  op Gv, Ev
    | 3 => (modrm p bs).bind fun (r, m, rest) => ok (binop k (.reg (reg p v r)) (.regOrMem (rmAt p v m))) rest
    -- 04+8k  op al, Ib
    | 4 => (imm 1 .W8 bs).bind fun (i, rest) => ok (binop k (.reg (reg p .W8 0)) (.imm i)) rest
    -- 05+8k  op ax/eax/rax, Iz
    | 5 => (imm p.immBytes v bs).bind fun (i, rest) => ok (binop k (.reg (reg p v 0)) (.imm i)) rest
    | _ => none
  -- 50+r  push r64        58+r  pop r64
  else if 0x50 ≤ op ∧ op < 0x58 then ok (.push (.regOrMem (.reg (reg p .W64 (op - 0x50 + p.b))))) bs
  else if 0x58 ≤ op ∧ op < 0x60 then ok (.pop (.reg (reg p .W64 (op - 0x58 + p.b)))) bs
  -- 70+cc  jcc rel8
  else if 0x70 ≤ op ∧ op < 0x80 then (rel 1 bs).map fun (d, rest) => (.jcc (cond (op - 0x70)) d, rest)
  -- B8+r  mov r, Iv (an immediate of the full width: 8 bytes at 64 bits)
  else if 0xB8 ≤ op ∧ op < 0xC0 then
    (imm v.bytes v bs).bind fun (i, rest) => ok (.mov (.reg (reg p v (op - 0xB8 + p.b))) (.imm i)) rest
  else match op with
  -- 63  movsxd Gq, Ed (with REX.W: the 32 bits of Ed, sign-extended to 64; without REX.W not in the table)
  | 0x63 => if p.w then (modrm p bs).bind fun (r, m, rest) =>
      ok (w := .W64) (.movsx (.reg (reg p .W64 r)) (rmAt p .W32 m)) rest else none
  -- 69  imul Gv, Ev, Iz        6B  imul Gv, Ev, Ib
  | 0x69 => (modrm p bs).bind fun (r, m, rest) => (imm p.immBytes v rest).bind fun (i, rest) =>
      ok (.imul (some (.reg (reg p v r))) (rmAt p v m) (.imm i)) rest
  | 0x6B => (modrm p bs).bind fun (r, m, rest) => (imm 1 v rest).bind fun (i, rest) =>
      ok (.imul (some (.reg (reg p v r))) (rmAt p v m) (.imm i)) rest
  -- 6A  push Ib
  | 0x6A => (imm 1 .W64 bs).bind fun (i, rest) => ok (w := .W64) (.push (.imm i)) rest
  -- 80 /k  op Eb, Ib        81 /k  op Ev, Iz        83 /k  op Ev, Ib
  | 0x80 => (modrm p bs).bind fun (k, m, rest) => (imm 1 .W8 rest).bind fun (i, rest) =>
      ok (binop (k % 8) (rmAt p .W8 m) (.imm i)) rest
  | 0x81 => (modrm p bs).bind fun (k, m, rest) => (imm p.immBytes v rest).bind fun (i, rest) =>
      ok (binop (k % 8) (rmAt p v m) (.imm i)) rest
  | 0x83 => (modrm p bs).bind fun (k, m, rest) => (imm 1 v rest).bind fun (i, rest) =>
      ok (binop (k % 8) (rmAt p v m) (.imm i)) rest
  -- 84  test Eb, Gb        85  test Ev, Gv
  | 0x84 => (modrm p bs).bind fun (r, m, rest) => ok (.test (rmAt p .W8 m) (.regOrMem (.reg (reg p .W8 r)))) rest
  | 0x85 => (modrm p bs).bind fun (r, m, rest) => ok (.test (rmAt p v m) (.regOrMem (.reg (reg p v r)))) rest
  -- 87  xchg Ev, Gv
  | 0x87 => (modrm p bs).bind fun (r, m, rest) => ok (.xchg (rmAt p v m) (reg p v r)) rest
  -- 88  mov Eb, Gb        89  mov Ev, Gv        8A  mov Gb, Eb        8B  mov Gv, Ev
  | 0x88 => (modrm p bs).bind fun (r, m, rest) => ok (.mov (rmAt p .W8 m) (.regOrMem (.reg (reg p .W8 r)))) rest
  | 0x89 => (modrm p bs).bind fun (r, m, rest) => ok (.mov (rmAt p v m) (.regOrMem (.reg (reg p v r)))) rest
  | 0x8A => (modrm p bs).bind fun (r, m, rest) => ok (.mov (.reg (reg p .W8 r)) (.regOrMem (rmAt p .W8 m))) rest
  | 0x8B => (modrm p bs).bind fun (r, m, rest) => ok (.mov (.reg (reg p v r)) (.regOrMem (rmAt p v m))) rest
  -- 8D  lea Gv, M
  | 0x8D => (modrm p bs).bind fun (r, m, rest) =>
      match m with
      | .mem a => ok (.lea (reg p v r) a) rest
      | .reg _ => none
  -- A8  test al, Ib        A9  test ax/eax/rax, Iz
  | 0xA8 => (imm 1 .W8 bs).bind fun (i, rest) => ok (.test (.reg (reg p .W8 0)) (.imm i)) rest
  | 0xA9 => (imm p.immBytes v bs).bind fun (i, rest) => ok (.test (.reg (reg p v 0)) (.imm i)) rest
  -- C1 /k  shift Ev, Ib        D1 /k  shift Ev, 1        D3 /k  shift Ev, cl
  | 0xC1 => (modrm p bs).bind fun (k, m, rest) => (imm 1 .W8 rest).bind fun (i, rest) =>
      (shift (k % 8)).bind fun f => ok (f (rmAt p v m) (.imm8 i)) rest
  | 0xD1 => (modrm p bs).bind fun (k, m, rest) =>
      (shift (k % 8)).bind fun f => ok (f (rmAt p v m) (.imm8 (.int64 1))) rest
  | 0xD3 => (modrm p bs).bind fun (k, m, rest) =>
      (shift (k % 8)).bind fun f => ok (f (rmAt p v m) .cl) rest
  -- C3  ret
  | 0xC3 => ok (w := .W64) .ret bs
  -- C6 /0  mov Eb, Ib        C7 /0  mov Ev, Iz
  | 0xC6 => (modrm p bs).bind fun (k, m, rest) => (imm 1 .W8 rest).bind fun (i, rest) =>
      if k % 8 = 0 then ok (.mov (rmAt p .W8 m) (.imm i)) rest else none
  | 0xC7 => (modrm p bs).bind fun (k, m, rest) => (imm p.immBytes v rest).bind fun (i, rest) =>
      if k % 8 = 0 then ok (.mov (rmAt p v m) (.imm i)) rest else none
  -- E8  call rel32        E9  jmp rel32        EB  jmp rel8
  | 0xE8 => (rel 4 bs).bind fun (d, rest) => ok (w := .W64) (.call (.rel (.int64 d))) rest
  | 0xE9 => (rel 4 bs).bind fun (d, rest) => ok (w := .W64) (.jmp (.rel (.int64 d))) rest
  | 0xEB => (rel 1 bs).bind fun (d, rest) => ok (w := .W64) (.jmp (.rel (.int64 d))) rest
  -- F6 /0  test Eb, Ib
  | 0xF6 => (modrm p bs).bind fun (k, m, rest) =>
      if k % 8 = 0 then (imm 1 .W8 rest).bind fun (i, rest) => ok (.test (rmAt p .W8 m) (.imm i)) rest else none
  -- F7 /0  test Ev, Iz        /2  not Ev        /3  neg Ev        /4  mul Ev        /6  div Ev
  | 0xF7 => (modrm p bs).bind fun (k, m, rest) =>
      match k % 8 with
      | 0 => (imm p.immBytes v rest).bind fun (i, rest) => ok (.test (rmAt p v m) (.imm i)) rest
      | 2 => ok (.not (rmAt p v m)) rest
      | 3 => ok (.neg (rmAt p v m)) rest
      | 4 => ok (.mul (rmAt p v m)) rest
      | 6 => ok (.div (rmAt p v m)) rest
      | _ => none
  -- FF /0  inc Ev        /1  dec Ev        /6  push Ev (64 bits wide without REX.W)
  | 0xFF => (modrm p bs).bind fun (k, m, rest) =>
      match k % 8 with
      | 0 => ok (.inc (rmAt p v m)) rest
      | 1 => ok (.dec (rmAt p v m)) rest
      | 6 => ok (.push (.regOrMem (rmAt p .W64 m))) rest
      | _ => none
  | _ => none

/-- **The opcode map, two-byte opcodes `0F op`.** -/
def row0F (p : Prefixes) (op : Nat) (bs : List Nat) : Out :=
  let v := p.width
  -- 0F 40+cc  cmovcc Gv, Ev
  if 0x40 ≤ op ∧ op < 0x50 then
    (modrm p bs).bind fun (r, m, rest) => ok (.cmovcc (cond (op - 0x40)) (reg p v r) (rmAt p v m)) rest
  -- 0F 80+cc  jcc rel32
  else if 0x80 ≤ op ∧ op < 0x90 then (rel 4 bs).map fun (d, rest) => (.jcc (cond (op - 0x80)) d, rest)
  -- 0F 90+cc  setcc Eb
  else if 0x90 ≤ op ∧ op < 0xA0 then
    (modrm p bs).bind fun (_, m, rest) => ok (.setcc (cond (op - 0x90)) (rmAt p .W8 m)) rest
  -- 0F C8+r  bswap r
  else if 0xC8 ≤ op ∧ op < 0xD0 then ok (.bswap (reg p v (op - 0xC8 + p.b))) bs
  else match op with
  -- 0F 05  syscall
  | 0x05 => some (.syscall, bs)
  -- 0F 18 /1  prefetcht0 M (a memory operand, of no width; Kraken writes the instruction with the width 64)
  | 0x18 => (modrm p bs).bind fun (k, m, rest) =>
      match m with
      | .mem a => if k % 8 = 1 then ok (w := .W64) (.prefetch .t0 a) rest else none
      | .reg _ => none
  -- 0F AF  imul Gv, Ev
  | 0xAF => (modrm p bs).bind fun (r, m, rest) => ok (.imul none (.reg (reg p v r)) (.regOrMem (rmAt p v m))) rest
  -- 0F B6  movzx Gv, Eb        0F B7  movzx Gv, Ew
  | 0xB6 => (modrm p bs).bind fun (r, m, rest) => ok (.movzx (.reg (reg p v r)) (rmAt p .W8 m)) rest
  | 0xB7 => (modrm p bs).bind fun (r, m, rest) => ok (.movzx (.reg (reg p v r)) (rmAt p .W16 m)) rest
  -- 0F BD  bsr Gv, Ev
  | 0xBD => (modrm p bs).bind fun (r, m, rest) => ok (.bsr (reg p v r) (rmAt p v m)) rest
  | _ => none

/-- The operation is 16 bits wide. -/
def Decoded.wide16 : Decoded → Bool
  | .instr (.regular _ .W16 _) => true
  | _ => false

/-- The prefixes at the front of `bs`, in the order `66`, REX, and the bytes after them. -/
def prefixes (bs : List Nat) : Prefixes × List Nat :=
  let (opsize, bs) := match bs with
    | 0x66 :: rest => (true, rest)
    | bs => (false, bs)
  match bs with
  | b :: rest =>
    if 0x40 ≤ b ∧ b < 0x50 then (⟨opsize, true, b / 8 % 2 = 1, b / 4 % 2 * 8, b / 2 % 2 * 8, b % 2 * 8⟩, rest)
    else (⟨opsize, false, false, 0, 0, 0⟩, bs)
  | [] => (⟨opsize, false, false, 0, 0, 0⟩, bs)

/-- **The instruction at the front of the bytes `bs` and its length in bytes**, or `none` when the bytes do not
start with an instruction of the table. The prefix `66` is read only before an operation that it makes 16 bits wide
(before any other it is refused: no row of the table gives it a meaning there). The length is the number of bytes
the rows have taken; the last test says that it is at least one. No row fails it (each takes its opcode byte); it is
written out so that the length is positive by the definition alone (`decode_pos`). -/
def decode (bs : List Nat) : Option (Decoded × Nat) :=
  let (p, body) := prefixes bs
  let out := match body with
    | [] => none
    | op :: rest =>
      if op = 0x0F then
        match rest with
        | [] => none
        | op :: rest => row0F p op rest
      else row p op rest
  out.bind fun (d, rest) =>
    if p.opsize ∧ ¬ d.wide16 then none
    else if rest.length < bs.length then some (d, bs.length - rest.length) else none

/-- An instruction that `decode` reads takes at least one byte and no more than the bytes given. -/
theorem decode_pos {bs : List Nat} {d : Decoded} {n : Nat} (h : decode bs = some (d, n)) : 0 < n ∧ n ≤ bs.length := by
  unfold decode at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨⟨d', rest⟩, -, h⟩ := h
  dsimp only at h
  split at h
  · exact nomatch h
  · split at h
    · rename_i hlt
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      omega
    · exact nomatch h

end Doppio.Bytes
