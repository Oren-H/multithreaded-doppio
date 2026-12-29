import X86Arm.Bytes.Decode
import X86Arm.System
import Doppio.Headline.File

/-!
# The process of a program file on AArch64 Linux: how its bytes run, and where a run begins and ends

DEFINITIONS ONLY, for any program file `f`. They say for AArch64 what `Doppio/Headline/Process.lean` says for x86-64, and
are meant to be read next to it. What a file is and what its ELF headers say (`Doppio/Headline/File.lean`) is the release's
own text, and so is the contract of the operating system (`Doppio/Start/Os.lean`).

* `fetch`: the instruction that the processor reads at an address. The segment of the file that holds the address and
  may be executed gives the four bytes, and the decoder (`X86Arm/Bytes/Decode.lean`) reads them.
* `step`: one step of the process. An instruction does what Kraken's semantics says of it. `svc #0` enters the operating
  system, which does what its contract says.
* `Exits`: the process is about to end, with an exit status.
* `Started`: the state in which the operating system starts the process with a command line.

`step f p post` says that the process can take a step from `p` and that `post` holds of every state in which that step may
end. A state in which nothing is defined has no step. `Eventually (step f) P p`, from Kraken, says that every run from `p`
comes to a state with `P`, after finitely many steps.

As in the release, the processor reads its instructions from the file's bytes and not from the memory of the state: the
loader maps these segments so that the process cannot write to them. `ELF` fields that this file does not look at (the
machine that the file is for, the class) say nothing here; the theorem is about running it on AArch64.
-/

namespace X86Arm.Bytes

open Doppio (File Segment)
open ConLecheX86.Start (OsCall kernel ArgsAt)

/-- **The instruction at the address `pc`**: `pc` is a multiple of 4, and the executable segment that holds it has the
four bytes. -/
def fetch (f : File) (pc : Int64) : Option Decoded :=
  let a := pc.toBitVec.toNat
  match f.code.find? fun g => g.addr ≤ a && a < g.addr + g.filesz with
  | none => none
  | some g => if a % 4 = 0 ∧ a + 4 ≤ g.addr + g.filesz then decode (f.num (g.offset + (a - g.addr)) 4) else none

/-- No label: in a decoded instruction every address is a number. -/
@[reducible] def noLabels : Kraken.Labels := ⟨fun _ => none⟩

/-- **`svc #0`**: `x8` holds the number of the call; the operating system does its part (`kernel`); the process goes on
after the instruction with the answer in `x0`. The flags may be anything afterwards, every other register is as it was
(`answered`). -/
def syscall (f : File) (p : Proc) (post : Proc → Prop) : Prop :=
  ∃ c : OsCall, p.m.data.regs.X8.toBitVec = number c ∧
    kernel f.image c (arguments p.m.data) p.input fun answer memory input =>
      ∀ flags, post ⟨⟨answered p.m.data answer memory flags, p.m.pc + 4⟩, input⟩

/-- **One step of the process that runs the file `f`.** -/
def step (f : File) (p : Proc) (post : Proc → Prop) : Prop :=
  letI := noLabels
  match fetch f p.m.pc with
  | none => False
  | some .syscall => syscall f p post
  | some (.instr i) =>
    (i.interp p.m.data ⟨p.m.pc, p.m.pc + 4⟩ (fun data => .done ⟨data, p.m.pc + 4⟩)
      (fun target data => .done ⟨data, target⟩)).All fun m => post ⟨m, p.input⟩

/-- **The process is about to end with the exit status `status`**: it is at an `svc #0` with the number of `exit_group`
in `x8`. The status is the lowest byte of `x0`: this is all that Linux hands to whoever waits for the process. -/
def Exits (f : File) (p : Proc) (status : Nat) : Prop :=
  fetch f p.m.pc = some .syscall ∧ p.m.data.regs.X8.toBitVec = number .exit ∧
    status = p.m.data.regs.X0.toNat % 256

/-- **The operating system starts a process of the file `f` with the command line `args`** (the program's name first).
What is not named here may be anything: the other registers, the rest of the memory. -/
structure Started (f : File) (args : List (List UInt8)) (p : Proc) : Prop where
  /-- The next instruction is the one at the entry address of the file. -/
  pc : p.m.pc = Int64.ofNat f.entry
  /-- The loaded segments of the file are in memory at their addresses, filled up with zeros. -/
  loaded : ∀ g ∈ f.loaded, ∀ i < g.memsz, p.m.data.dmem[BitVec.ofNat 64 (g.addr + i)]? =
    some (if i < g.filesz then UInt8.ofNat (f.byte (g.offset + i)) else 0)
  /-- The stack pointer is a multiple of 16. -/
  aligned : p.m.data.regs.SP.toNat % 16 = 0
  /-- The 8 bytes below the stack pointer are mapped, or Linux maps them at the first access (the stack grows); and they
  are no bytes of the program. -/
  stack : ∀ x : BitVec 64, (x - (p.m.data.regs.SP.toBitVec - 8#64)).toNat < 8 →
    x ∈ p.m.data.dmem ∧ ¬ f.image x.toNat
  /-- The command line is at the stack pointer. -/
  args : ArgsAt p.m.data.dmem p.m.data.regs.SP.toBitVec args
  /-- No file has been opened. -/
  input : p.input = none

end X86Arm.Bytes
