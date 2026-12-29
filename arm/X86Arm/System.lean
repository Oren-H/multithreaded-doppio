import X86Arm.Statement
import Doppio.Start.Step
import Doppio.Start.CommandLine

/-!
# The AArch64 process: system calls, entry and exit

DEFINITIONS ONLY. Kraken's AArch64 has no `svc`, so a program of Kraken holds the instruction as the data word that it
is (`svc`), where Kraken's own step does not run. `procStep` gives it a meaning.

**What a system call may do** is the contract that the release has for x86-64 (`ConLecheX86.Start.kernel`,
`Doppio/Start/Os.lean`), word for word. Only what depends on the instruction set is said here: AArch64 Linux takes the
number of the call in `x8` (`number`) and the arguments in `x0` to `x5` (`arguments`), answers in `x0`, and keeps every
other register; the flags may be anything afterwards (`answered`). The rest is trusted as it is there, and so are two
things that Linux has alike on both: the values of the constants (`AT_FDCWD`, the flags of `mmap`, the advices of
`madvise`), and pages of 4096 bytes. AArch64 kernels with larger pages exist. This contract is not about them.
-/

namespace X86Arm

open Kraken (Directive Program Layout WellFormedLayout Label Labels label!)
open ConLecheX86.Start (OsCall Input kernel ArgsAt)

/-- **The state of the process**: the machine, and the record of its input (`none`: no file was opened). -/
structure Proc where
  m : Kraken.AArch64.MachineState
  input : Option Input

/-- The instruction `svc #0`. -/
def svc : ADir := .word 4 (.int64 0xd4000001)

/-- The number of a system call on AArch64 Linux. -/
def number : OsCall → BitVec 64
  | .openat => 56
  | .read => 63
  | .mmap => 222
  | .madvise => 233
  | .write => 64
  | .exit => 94

/-- **The arguments of a system call**, in the registers in which the contract has them. -/
def arguments (t : AData) : XData where
  regs :=
    { rdi := t.regs.X0, rsi := t.regs.X1, rdx := t.regs.X2, r10 := t.regs.X3, r8 := t.regs.X4, r9 := t.regs.X5 }
  dmem := t.dmem

/-- The state after a system call: the answer in `x0`, the memory `mem`, the flags `fl`; the rest is kept. -/
def answered (t : AData) (res : BitVec 64) (mem : DataMem) (fl : Kraken.AArch64.StatusFlags) : AData :=
  { regs := { t.regs with X0 := .ofBitVec res }, status := fl, dmem := mem }

section
variable (q : AProg)

/-- The process is at an `svc` with the number of `c`; `next` is the address after it. -/
def AtSvc [Layout q] (c : OsCall) (p : Proc) (next : Int64) : Prop :=
  ∃ i, q[i]? = some svc ∧ p.m.pc = q.toExecutable.addrOf i ∧ next = q.toExecutable.addrOf (i + 1) ∧
    p.m.data.regs.X8.toBitVec = number c

/-- **One step of the process**: the system call at an `svc`; anywhere else Kraken's step of the program, which runs
nothing but the program's instructions. (At an `svc` Kraken's step does not run: it meets a data word.) `image`: the
addresses of the program's own bytes. -/
def procStep [Layout q] (image : Nat → Prop) (p : Proc) (post : Proc → Prop) : Prop :=
  (∃ c next, AtSvc q c p next ∧ kernel image c (arguments p.m.data) p.input fun res mem input =>
    ∀ fl, post ⟨⟨answered p.m.data res mem fl, next⟩, input⟩) ∨
  stepA (fun _ => True) (fun _ => True) (ExecIn q) q.toExecutable p.m fun m => post ⟨m, p.input⟩

/-- **The run has ended**: the process is at an `svc` with the number of `exit_group`. Its exit status is `x0`. -/
def AtExit [Layout q] (p : Proc) : Prop := ∃ next, AtSvc q .exit p next

/-- **The program's data is in memory.** -/
def DataIn [Layout q] (m : DataMem) : Prop :=
  letI := q.toExecutable.labels
  ∀ i d, q[i]? = some d → ∀ j b, (dirImage d (q.toExecutable.addrOf i))[j]? = some b →
    m[(q.toExecutable.addrOf i).toBitVec + .ofNat 64 j]? = some (.ofBitVec b)

/-- **The state in which the kernel starts the process**, with the command line `args` (the program's name first): at
the label `_arm_start`; the stack pointer 16-byte aligned, and at it the command line; eight bytes of mapped stack below
it that are no bytes of the program; the program's data in memory; no file opened. Every other register holds
anything. -/
structure Entry [Layout q] (args : List (List UInt8)) (p : Proc) : Prop where
  pc : p.m.pc = @Labels.label! q.toExecutable.labels "_arm_start"
  aligned : p.m.data.regs.SP.toNat % 16 = 0
  argv : ArgsAt p.m.data.dmem p.m.data.regs.SP.toBitVec args
  stack : ∀ x : BitVec 64, (x - (p.m.data.regs.SP.toBitVec - 8#64)).toNat < 8 →
    x ∈ p.m.data.dmem ∧ ¬ OwnSet q x.toNat
  data : DataIn q p.m.data.dmem
  input : p.input = none

end

end X86Arm
