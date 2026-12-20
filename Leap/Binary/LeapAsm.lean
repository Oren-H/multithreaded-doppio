module

public import Leap.Binary.Process
public import Leap.Bytes.LeapAsm.Theorems
public import Leap.Start.CommandLine

/-!
# The process of `leap-asm`

DEFINITIONS ONLY. `checker/bin/leap-asm` is the checker linked with the start code in assembly. This file says,
for that binary, what the process of `Leap/Binary/Process.lean` runs and where it starts.

* `asmCode`: the two sections the processor executes, `.text` (the start code and the six routines of the system
  calls) and `.hand.text` (the checker).
* `asmImage`: the addresses of the bytes of the four loaded sections.
* `AsmEntry args p`: the state in which the kernel enters the process with the command line `args`: `pc` at the
  first byte of `.text` (the entry address of the file's ELF header); the direction flag clear; `rsp` 16-byte
  aligned; 152 bytes of mapped stack below `rsp` that are no bytes of the image; the bytes of `.hand.rodata` in
  memory at the section's address (the loader maps the segment); the command line at `rsp`, as the kernel leaves
  it (`ArgsAt`, `Leap/Start/CommandLine.lean`); no file open.
* `AsmRuns Good`: what the theorems of `Leap/Binary/LeapAsmProof.lean` say of every run of a process, for a
  meaning `Good` of the status 0.
-/

@[expose] public section

namespace Leap.Machine

open Leap.Bytes
open ConLecheX86.Start (Proc ArgsAt fileArg)

/-- **The sections of `leap-asm` that the processor executes**: `.text` and `.hand.text`. -/
def asmCode : List Section := [LeapAsm.startText, LeapAsm.text]

/-- **An address of the image of `leap-asm`**: the address of a byte of one of its four loaded sections. -/
def asmImage (x : Nat) : Prop :=
  ∃ s ∈ [LeapAsm.startText, LeapAsm.startRodata, LeapAsm.text, LeapAsm.rodata], s.addr ≤ x ∧ x < s.addr + s.size

/-- **The state in which the kernel enters a process of `leap-asm`** with the command line `args`. -/
structure AsmEntry (args : List (List UInt8)) (p : Proc) : Prop where
  /-- The first instruction is the first byte of `.text`. -/
  pc : p.m.pc = LeapAsm.startText.at 0
  /-- The direction flag is clear. -/
  df : p.m.data.df = false
  /-- The stack pointer is 16-byte aligned. -/
  aligned : p.m.data.regs.rsp.toBitVec.toNat % 16 = 0
  /-- The 152 bytes below the stack pointer are mapped. -/
  stack : ∀ x : BitVec 64, (x - (p.m.data.regs.rsp.toBitVec - 152#64)).toNat < 152 → x ∈ p.m.data.dmem
  /-- None of them is a byte of the image. -/
  stackApart : ∀ x : BitVec 64, (x - (p.m.data.regs.rsp.toBitVec - 152#64)).toNat < 152 → ¬ asmImage x.toNat
  /-- The bytes of `.hand.rodata` are in memory at the section's address. -/
  tables : ∀ i, i < LeapAsm.rodata.size →
    p.m.data.dmem[BitVec.ofNat 64 (LeapAsm.rodata.addr + i)]? = some (UInt8.ofBitVec (byteAt LeapAsm.rodata i))
  /-- The command line is at the stack pointer. -/
  args : ArgsAt p.m.data.dmem p.m.data.regs.rsp.toBitVec args
  /-- The process has no file open. -/
  file : p.file = none

/-- **What every run of a process of `leap-asm` comes to**, for a meaning `Good` of the status 0. For every file
system `fs` and every command line `args`: from the kernel's entry state, every run of the bytes reaches the
`syscall` of `exit_group`; the status in `rdi` is 0, 1, 2, 3 or 125; and it is 0 only if the command line has a
FILE (`fileArg`) and the file system gives that name bytes `b` with `Good b`. -/
def AsmRuns (Good : ByteArray → Prop) : Prop :=
  ∀ (fs : List UInt8 → ByteArray → Prop) (args : List (List UInt8)) (p : Proc), AsmEntry args p →
    Eventually (procStep asmCode asmImage fs)
      (fun q => ∃ status, Exits asmCode q status ∧ (status < 4 ∨ status = 125) ∧
        (status = 0 → ∃ name b, fileArg (args.drop 1) = some name ∧ fs name b ∧ Good b)) p

end Leap.Machine
