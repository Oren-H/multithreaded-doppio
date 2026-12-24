module

public import Doppio.Headline.File
public import Doppio.Bytes.Decode
public import Doppio.Start.CommandLine
public import Kraken.X64.OmniSemantics

open Kraken.X64

/-!
# The process: how the bytes of a program run, and where a run begins and ends

DEFINITIONS ONLY, for any program file `f` (`Doppio/Headline/File.lean`).

* `File.fetch`: the instruction that the processor reads at an address: the segment of the file that holds the
  address and may be executed gives the bytes, and the decoder (`Doppio/Bytes/Decode.lean`) reads them.
* `step`: one step of the process. An instruction does what Kraken's semantics says of it. The instruction `syscall`
  enters the operating system, which does what its contract says (`kernel`, `Doppio/Start/Os.lean`).
* `Exits`: the process is about to end, with an exit status.
* `Entry`: the state in which the operating system starts the process with a command line.

`step f p post` says that the process can take a step from the state `p` and that `post` holds of EVERY state in which
that step may end: every value that the instruction semantics leaves open and every answer that the contract admits. A
state in which nothing is defined (bytes that are no instruction, a load from an address where nothing is mapped, a
system call that the contract does not list) has no step at all. `Eventually (step f) P p`, from Kraken, says that every
run from `p` comes to a state with `P`, after finitely many steps.

The processor is taken to read its instructions from the file's bytes and not from the memory of the state: the loader
maps these segments so that the process cannot write to them.
-/

@[expose] public section

namespace Doppio

open Doppio.Bytes (Decoded decode)
open ConLecheX86.Start (OsCall Proc kernel ArgsAt)

/-! ## The instruction at an address -/

/-- **The instruction at the address `pc`**, and the address after it: the executable segment that holds `pc` gives the
bytes; the whole instruction must lie in the segment. (An instruction has at most 15 bytes.) -/
def File.fetch (f : File) (pc : Int64) : Option (Decoded × Int64) :=
  let a := pc.toBitVec.toNat
  match f.code.find? fun g => g.addr ≤ a && a < g.addr + g.filesz with
  | none => none
  | some g =>
    match decode (f.bytes (g.offset + (a - g.addr)) 15) with
    | none => none
    | some (d, n) => if a + n ≤ g.addr + g.filesz then some (d, pc + Int64.ofNat n) else none

/-! ## One step -/

/-- The number of a system call in Linux on x86-64. -/
def sysNumber : OsCall → Nat
  | .openat => 257
  | .read => 0
  | .mmap => 9
  | .madvise => 28
  | .write => 1
  | .exit => 231

/-- **The instruction `syscall`**: `rax` holds the number of the call; the operating system does its part (`kernel`);
the process goes on after the instruction with the answer in `rax`. `rcx`, `r11`, the status flags and the vector
registers may hold anything afterwards; every other register is as it was. -/
def syscall (f : File) (p : Proc) (next : Int64) (post : Proc → Prop) : Prop :=
  ∃ c : OsCall, p.m.data.regs.rax.toNat = sysNumber c ∧
    kernel f.image c p.m.data p.input fun answer memory input =>
      ∀ (rcx r11 : UInt64) (flags : StatusFlags) (vectors : RegZmms),
        post ⟨⟨{ regs := { p.m.data.regs with rax := UInt64.ofBitVec answer, rcx := rcx, r11 := r11 },
                 zmms := vectors, status := flags, df := p.m.data.df, dmem := memory }, next⟩, input⟩

/-- No label: in a decoded instruction every address is a number. -/
@[reducible] def noLabels : Kraken.Labels := ⟨fun _ => none⟩

/-- **One step of the process that runs the file `f`.** -/
def step (f : File) (p : Proc) (post : Proc → Prop) : Prop :=
  letI := noLabels
  match f.fetch p.m.pc with
  | none => False
  | some (.syscall, next) => syscall f p next post
  | some (.jcc cc distance, next) =>
    post ⟨⟨p.m.data, if cc.interp p.m.data.status then next + distance else next⟩, p.input⟩
  | some (.instr i, next) =>
    (i.interp p.m.data ⟨p.m.pc, next⟩ (fun data => .done ⟨data, next⟩) (fun target data => .done ⟨data, target⟩)).All
      fun m => post ⟨m, p.input⟩

/-! ## The end and the beginning of a run -/

/-- **The process is about to end with the exit status `status`**: it is at a `syscall` with the number of `exit_group`
in `rax`. The status is the lowest byte of `rdi`: this is all that Linux hands to whoever waits for the process. -/
def Exits (f : File) (p : Proc) (status : Nat) : Prop :=
  (∃ next, f.fetch p.m.pc = some (.syscall, next)) ∧ p.m.data.regs.rax.toNat = sysNumber .exit ∧
    status = p.m.data.regs.rdi.toNat % 256

/-- **The operating system starts a process of the file `f` with the command line `args`** (the program's name first):
what holds of the state `p` in which it hands over the processor. What is not named here may be anything: the other
registers, the rest of the memory (the environment, for one). -/
structure Entry (f : File) (args : List (List UInt8)) (p : Proc) : Prop where
  /-- The next instruction is the one at the entry address of the file. -/
  pc : p.m.pc = Int64.ofNat f.entry
  /-- The direction flag is clear. -/
  df : p.m.data.df = false
  /-- The loaded segments of the file are in memory at their addresses, filled up with zeros. -/
  loaded : ∀ g ∈ f.loaded, ∀ i < g.memsz, p.m.data.dmem[BitVec.ofNat 64 (g.addr + i)]? =
    some (if i < g.filesz then UInt8.ofNat (f.byte (g.offset + i)) else 0)
  /-- The stack pointer is a multiple of 16. -/
  aligned : p.m.data.regs.rsp.toNat % 16 = 0
  /-- The 8 bytes below the stack pointer are mapped, or Linux maps them at the first access (the stack grows); and they
  are no bytes of the program. -/
  stack : ∀ x : BitVec 64, (x - (p.m.data.regs.rsp.toBitVec - 8#64)).toNat < 8 →
    x ∈ p.m.data.dmem ∧ ¬ f.image x.toNat
  /-- The command line is at the stack pointer. -/
  args : ArgsAt p.m.data.dmem p.m.data.regs.rsp.toBitVec args
  /-- No file has been opened. -/
  input : p.input = none

end Doppio
