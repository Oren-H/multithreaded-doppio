import X86Arm.Micro

/-!
# The decoder: what an AArch64 processor reads from the four bytes of an instruction

`decode w` reads the instruction word `w` (the four bytes as a number, the first byte the lowest) and gives it in
Kraken's syntax (`Kraken/AArch64/Syntax.lean`).

**This file is trusted, and nothing proves it.** It is the claim that a processor in the AArch64 state reads these words
as these instructions. It is written from the encoding tables of the Arm Architecture Reference Manual for A-profile
(chapter C4, "A64 Instruction Set Encoding", and the pages of the instructions in C6), and is meant to be read against
them. It does not know the assembly text, the assembler or Kraken's printer. `arm/decode_test.py` compares it with the
GNU assembler and disassembler; that is a test and not a proof.

A word that is not in the table is `none`: every instruction that the program does not need, every reserved encoding,
and every encoding whose effect the manual leaves open (a load or store that changes its base register, when that
register is also the one that is loaded or stored). A processor may well run such a word; no theorem says anything about it.

What an answer means is Kraken's semantics of the instruction. The one exception is `svc #0`, which is outside Kraken's
syntax: it is read as `Decoded.syscall`.

Numbers. Kraken's syntax holds a constant as a 64-bit number (`ConstExpr.int64`). The target of a branch, of `adr` and of
`adrp` is a distance from the instruction's own address, which is what Kraken's semantics makes of a number there. The
offset of a load or store is given in bytes.
-/

namespace X86Arm.Bytes

open Kraken.AArch64 (XReg XRegOrXzr XRegOrSp RegWidth RegOrZr RegOrSp CondCode Operation MovShift ShiftType)

/-- What the decoder can read. -/
inductive Decoded
  /-- `svc #0` -/
  | syscall
  | instr (i : AInstr)
  deriving DecidableEq

/-- The `n` bits of `w` from the bit `lo` on. -/
def bits (w lo n : Nat) : Nat := w >>> lo % 2 ^ n

/-- The number that `n` bits hold in two's complement. -/
def signed (n v : Nat) : Int := if v < 2 ^ (n - 1) then v else (v : Int) - 2 ^ n

/-- The general registers 0 to 30. -/
def reg : Nat → Option XReg
  | 0 => some .X0 | 1 => some .X1 | 2 => some .X2 | 3 => some .X3 | 4 => some .X4 | 5 => some .X5 | 6 => some .X6
  | 7 => some .X7 | 8 => some .X8 | 9 => some .X9 | 10 => some .X10 | 11 => some .X11 | 12 => some .X12
  | 13 => some .X13 | 14 => some .X14 | 15 => some .X15 | 16 => some .X16 | 17 => some .X17 | 18 => some .X18
  | 19 => some .X19 | 20 => some .X20 | 21 => some .X21 | 22 => some .X22 | 23 => some .X23 | 24 => some .X24
  | 25 => some .X25 | 26 => some .X26 | 27 => some .X27 | 28 => some .X28 | 29 => some .X29 | 30 => some .X30
  | _ => none

/-- A register operand where 31 is the zero register. -/
def z (s : RegWidth) (n : Nat) : RegOrZr s := .low (match reg n with | some r => .reg r | none => .XZR) s

/-- A register operand where 31 is the stack pointer. -/
def sp (s : RegWidth) (n : Nat) : RegOrSp s := .low (match reg n with | some r => .reg r | none => .SP) s

/-- The bit `sf`: 64 or 32 bits. -/
def width (w : Nat) : RegWidth := if bits w 31 1 = 1 then .W64 else .W32

/-- The conditions; `al` and `nv` are not in the table. -/
def cc : Nat → Option CondCode
  | 0 => some .EQ | 1 => some .NE | 2 => some .CS | 3 => some .CC | 4 => some .MI | 5 => some .PL | 6 => some .VS
  | 7 => some .VC | 8 => some .HI | 9 => some .LS | 10 => some .GE | 11 => some .LT | 12 => some .GT | 13 => some .LE
  | _ => none

/-- A distance or an offset. -/
def num (i : Int) : Kraken.AArch64.ConstExpr := .int64 (.ofInt i)

/-- An instruction of the width `s`. -/
def ok {s : RegWidth} (o : Operation s) : Option Decoded := some (.instr ⟨s, o⟩)

/-! ## Data processing with an immediate -/

/-- `adr`, `adrp`: `op immlo(2) 10000 immhi(19) Rd` -/
def pcRel (w : Nat) : Option Decoded :=
  let imm := signed 21 (4 * bits w 5 19 + bits w 29 2)
  if bits w 31 1 = 0 then ok (.ADR (z _ (bits w 0 5)) (num imm))
  else ok (.ADRP (z _ (bits w 0 5)) (num (imm * 4096)))

/-- `add`, `adds`, `sub`, `subs`: `sf op S 100010 sh imm12 Rn Rd` -/
def addSubImm (w : Nat) : Option Decoded :=
  let s := width w
  let d := bits w 0 5
  let n := sp s (bits w 5 5)
  let i : Kraken.AArch64.ExtOrImmReg := .imm ⟨num (bits w 10 12), if bits w 22 1 = 1 then .S12 else .S0⟩
  match bits w 29 2 with
  | 0 => ok (.ADD_e (sp s d) n i)
  | 1 => ok (.ADDS_e (z s d) n i)
  | 2 => ok (.SUB_e (sp s d) n i)
  | _ => ok (.SUBS_e (z s d) n i)

/-- The shift of a move of 16 bits. -/
def hw : (s : RegWidth) → Nat → Option (MovShift s)
  | _, 0 => some .LSL0
  | _, 1 => some .LSL16
  | .W64, 2 => some .LSL32
  | .W64, 3 => some .LSL48
  | _, _ => none

/-- `movn`, `movz`, `movk`: `sf opc(2) 100101 hw(2) imm16 Rd` -/
def moveWide (w : Nat) : Option Decoded :=
  let s := width w
  let d := z s (bits w 0 5)
  let i := num (bits w 5 16)
  match hw s (bits w 21 2), bits w 29 2 with
  | some k, 0 => ok (.MOVN d i k)
  | some k, 2 => ok (.MOVZ d i k)
  | some k, 3 => ok (.MOVK d i k)
  | _, _ => none

/-- `sbfm`, `bfm`, `ubfm`: `sf opc(2) 100110 N immr(6) imms(6) Rn Rd`, `N` equal to `sf` -/
def bitfield (w : Nat) : Option Decoded :=
  let s := width w
  let d := z s (bits w 0 5)
  let n := z s (bits w 5 5)
  let r := bits w 16 6
  let i := bits w 10 6
  if bits w 22 1 = bits w 31 1 ∧ r < s.bits ∧ i < s.bits then
    match bits w 29 2 with
    | 0 => ok (.SBFM d n r i)
    | 1 => ok (.BFM d n r i)
    | 2 => ok (.UBFM d n r i)
    | _ => none
  else none

/-! ## Data processing with registers -/

/-- The third operand: `Rm` shifted by `imm6`, which is below the width. -/
def shifted (s : RegWidth) (w : Nat) : Option (Kraken.AArch64.ShiftRegExpr s) :=
  let k := bits w 10 6
  if k < s.bits then
    some ⟨z s (bits w 16 5), .ofNat k,
      match bits w 22 2 with | 0 => .LSL | 1 => .LSR | 2 => .ASR | _ => .ROR⟩
  else none

/-- `and`, `bic`, `orr`, `orn`, `eor`, `eon`, `ands`, `bics`: `sf opc(2) 01010 shift(2) N Rm imm6 Rn Rd` -/
def logical (w : Nat) : Option Decoded :=
  let s := width w
  let d := z s (bits w 0 5)
  let n := z s (bits w 5 5)
  match shifted s w with
  | none => none
  | some m =>
    match bits w 29 2, bits w 21 1 with
    | 0, 0 => ok (.AND_s d n m)
    | 0, _ => ok (.BIC_s d n m)
    | 1, 0 => ok (.ORR_s d n m)
    | 1, _ => ok (.ORN_s d n m)
    | 2, 0 => ok (.EOR_s d n m)
    | 2, _ => ok (.EON_s d n m)
    | _, 0 => ok (.ANDS_s d n m)
    | _, _ => ok (.BICS_s d n m)

/-- `add`, `adds`, `sub`, `subs`: `sf op S 01011 shift(2) 0 Rm imm6 Rn Rd`, no rotation -/
def addSubReg (w : Nat) : Option Decoded :=
  let s := width w
  let d := z s (bits w 0 5)
  let n := z s (bits w 5 5)
  if bits w 22 2 = 3 then none else
  match shifted s w with
  | none => none
  | some m =>
    match bits w 29 2 with
    | 0 => ok (.ADD_s d n m)
    | 1 => ok (.ADDS_s d n m)
    | 2 => ok (.SUB_s d n m)
    | _ => ok (.SUBS_s d n m)

/-- `adc`, `adcs`, `sbc`, `sbcs`: `sf op S 11010000 Rm 000000 Rn Rd` -/
def addSubCarry (w : Nat) : Option Decoded :=
  let s := width w
  let d := z s (bits w 0 5)
  let n := z s (bits w 5 5)
  let m := z s (bits w 16 5)
  if bits w 10 6 = 0 then
    match bits w 29 2 with
    | 0 => ok (.ADC d n m)
    | 1 => ok (.ADCS d n m)
    | 2 => ok (.SBC d n m)
    | _ => ok (.SBCS d n m)
  else none

/-- `csel`, `csinc`, `csinv`, `csneg`: `sf op 0 11010100 Rm cond(4) op2(2) Rn Rd` -/
def condSelect (w : Nat) : Option Decoded :=
  let s := width w
  let d := z s (bits w 0 5)
  let n := z s (bits w 5 5)
  let m := z s (bits w 16 5)
  match cc (bits w 12 4), bits w 29 2, bits w 10 2 with
  | some c, 0, 0 => ok (.CSEL d n m c)
  | some c, 0, 1 => ok (.CSINC d n m c)
  | some c, 2, 0 => ok (.CSINV d n m c)
  | some c, 2, 1 => ok (.CSNEG d n m c)
  | _, _, _ => none

/-- `madd`, `msub`: `sf 00 11011 000 Rm o0 Ra Rn Rd`; `umulh`: `1 00 11011 110 Rm 0 11111 Rn Rd` -/
def threeSource (w : Nat) : Option Decoded :=
  let s := width w
  let d := bits w 0 5
  let n := bits w 5 5
  let m := bits w 16 5
  let a := bits w 10 5
  match bits w 29 2, bits w 21 3, bits w 15 1 with
  | 0, 0, 0 => ok (.MADD (z s d) (z s n) (z s m) (z s a))
  | 0, 0, 1 => ok (.MSUB (z s d) (z s n) (z s m) (z s a))
  | 0, 6, 0 => if bits w 31 1 = 1 ∧ a = 31 then ok (.UMULH (z _ d) (z _ n) (z _ m)) else none
  | _, _, _ => none

/-- `udiv`, `sdiv`, `lsl`, `lsr`, `asr`, `ror` by a register: `sf 0 0 11010110 Rm opcode(6) Rn Rd`; and with
`sf 1 0 11010110 00000 opcode(6) Rn Rd`: `rev` and `clz` -/
def twoOneSource (w : Nat) : Option Decoded :=
  let s := width w
  let d := z s (bits w 0 5)
  let n := z s (bits w 5 5)
  let m := z s (bits w 16 5)
  match bits w 29 2, bits w 10 6 with
  | 0, 2 => ok (.UDIV d n m)
  | 0, 3 => ok (.SDIV d n m)
  | 0, 8 => ok (.LSLV d n m)
  | 0, 9 => ok (.LSRV d n m)
  | 0, 10 => ok (.ASRV d n m)
  | 0, 11 => ok (.RORV d n m)
  | 2, 2 => if bits w 16 5 = 0 ∧ bits w 31 1 = 0 then ok (.REV d n) else none
  | 2, 3 => if bits w 16 5 = 0 ∧ bits w 31 1 = 1 then ok (.REV d n) else none
  | 2, 4 => if bits w 16 5 = 0 then ok (.CLZ d n) else none
  | _, _ => none

/-! ## Loads and stores of one general register -/

/-- With an address that Kraken calls `AddrExpr`: `size(2)` is the access size, `load` the direction. -/
def access (size : Nat) (load : Bool) (t : Nat) (a : Kraken.AArch64.AddrExpr) : Option Decoded :=
  match size, load with
  | 0, true => ok (.LDRB (z _ t) a)
  | 0, false => ok (.STRB (z _ t) a)
  | 1, true => ok (.LDRH (z _ t) a)
  | 1, false => ok (.STRH (z _ t) a)
  | 2, true => ok (.LDR (z .W32 t) (.addr a))
  | 2, false => ok (.STR (z .W32 t) a)
  | 3, true => ok (.LDR (z .W64 t) (.addr a))
  | 3, false => ok (.STR (z .W64 t) a)
  | _, _ => none

/-- With an offset that is not in units of the size: `ldur` and its like. -/
def accessU (size : Nat) (load : Bool) (t : Nat) (a : Kraken.AArch64.UnscaledAddrExpr) : Option Decoded :=
  match size, load with
  | 0, true => ok (.LDURB (z _ t) a)
  | 0, false => ok (.STURB (z _ t) a)
  | 1, true => ok (.LDURH (z _ t) a)
  | 1, false => ok (.STURH (z _ t) a)
  | 2, true => ok (.LDUR (z .W32 t) a)
  | 2, false => ok (.STUR (z .W32 t) a)
  | 3, true => ok (.LDUR (z .W64 t) a)
  | 3, false => ok (.STUR (z .W64 t) a)
  | _, _ => none

/-- `size(2) 111001 opc(2) imm12 Rn Rt`, `opc` 0 (store) or 1 (load); the offset is `imm12` times the size -/
def loadStoreScaled (w : Nat) : Option Decoded :=
  let size := bits w 30 2
  if bits w 22 2 < 2 then
    access size (bits w 22 2 = 1) (bits w 0 5)
      ⟨sp _ (bits w 5 5), .imm ⟨num (bits w 10 12 * 2 ^ size : Nat), none⟩⟩
  else none

/-- `size(2) 111000 opc(2) 0 imm9 mode(2) Rn Rt`, `opc` 0 or 1; the mode: 0 `ldur`, `stur`; 1 the base changes after the
access; 3 before it. The changes of the base are in the table only when `Rn` is not `Rt`. -/
def loadStoreSmall (w : Nat) : Option Decoded :=
  let size := bits w 30 2
  let load : Bool := bits w 22 2 = 1
  let n := bits w 5 5
  let t := bits w 0 5
  let i := num (signed 9 (bits w 12 9))
  if bits w 22 2 < 2 ∧ bits w 21 1 = 0 then
    match bits w 10 2 with
    | 0 => accessU size load t ⟨sp _ n, i⟩
    | 1 => if n = t then none else access size load t ⟨sp _ n, .imm ⟨i, some .Post⟩⟩
    | 3 => if n = t then none else access size load t ⟨sp _ n, .imm ⟨i, some .Pre⟩⟩
    | _ => none
  else none

/-! ## The table -/

/-- **The decoder.** `w` is below `2 ^ 32`. -/
def decode (w : Nat) : Option Decoded :=
  -- `svc #0`: `11010100 000 imm16 000 01`; `nop`
  if w = 0xd4000001 then some .syscall
  else if w = 0xd503201f then ok (s := .W64) .NOP
  -- `b`, `bl`: `op 00101 imm26`
  else if bits w 26 6 = 0b000101 then ok (.B (num (signed 26 (bits w 0 26) * 4)))
  else if bits w 26 6 = 0b100101 then ok (.BL (num (signed 26 (bits w 0 26) * 4)))
  -- `b.cond`: `01010100 imm19 0 cond(4)`
  else if bits w 24 8 = 0b01010100 ∧ bits w 4 1 = 0 then
    match cc (bits w 0 4) with
    | some c => ok (.B_cond c (num (signed 19 (bits w 5 19) * 4)))
    | none => none
  -- `ret`: `1101011 0010 11111 000000 Rn 00000`
  else if bits w 10 22 = 0b1101011001011111000000 ∧ bits w 0 5 = 0 then ok (.RET (z _ (bits w 5 5)))
  else if bits w 24 5 = 0b10000 then pcRel w
  else if bits w 23 6 = 0b100010 then addSubImm w
  else if bits w 23 6 = 0b100101 then moveWide w
  else if bits w 23 6 = 0b100110 then bitfield w
  else if bits w 24 5 = 0b01010 then logical w
  else if bits w 24 5 = 0b01011 ∧ bits w 21 1 = 0 then addSubReg w
  else if bits w 21 8 = 0b11010000 then addSubCarry w
  else if bits w 21 8 = 0b11010100 then condSelect w
  else if bits w 24 5 = 0b11011 then threeSource w
  else if bits w 21 8 = 0b11010110 then twoOneSource w
  else if bits w 24 6 = 0b111001 then loadStoreScaled w
  else if bits w 24 6 = 0b111000 then loadStoreSmall w
  else none

end X86Arm.Bytes
