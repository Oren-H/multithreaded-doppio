module

public import Leap.Binary.Machine
public import Leap.Start.Os

/-!
# The process that runs the bytes of a binary

DEFINITIONS ONLY. `Leap/Binary/Machine.lean` says how the bytes of a code section run, one instruction after the
other. A whole process also enters the operating system. This file adds that step:

* `sysNumber`: the number of each of the six system calls the binary makes, as Linux on x86-64 numbers them.
* `sysCall`: the instruction `syscall`. `rax` holds the number of one of the six calls; the kernel does what the
  contract `ConLecheX86.Start.kernel` (`Leap/Start/Os.lean`) says of that call, from the registers and the memory;
  then the process goes on at the next instruction with the answer in `rax`. `rcx`, `r11`, the status flags and
  the vector registers hold anything afterwards; every other register and the direction flag are kept. A
  `syscall` with another number in `rax`, or with arguments the contract does not name, has no next state here,
  and neither has `exit_group`.
* `procStep secs image fs`: one step of the process. The machine fetches the instruction at `pc` from the code
  sections `secs` (`Fetch`); a `syscall` is `sysCall`; any other instruction runs as Kraken's semantics runs what
  the decoder gave (`run`) and leaves the open file alone. No access is checked against a page's permissions.
* `Exits secs p status`: the process is at a `syscall` with the number of `exit_group` in `rax` and `status` in
  `rdi`: it is about to end with that exit status.

`image` is the set of the addresses of the binary's own loaded sections; the contract of `mmap` says that no
fresh page holds one of them. `fs` is the file system: `fs path b` says that the file named `path` holds the bytes
`b`; the contract of `openat` says that the bytes of the open file are bytes the file system gives the name the
call was handed.
-/

@[expose] public section

namespace Leap.Machine

open Leap.Bytes
open ConLecheX86.Start (Proc OsCall kernel)

/-- **The number of a system call** in Linux on x86-64. -/
def sysNumber : OsCall → Nat
  | .openat => 257
  | .fstat => 5
  | .mmap => 9
  | .madvise => 28
  | .write => 1
  | .exit => 231

/-- **The registers and the memory after the kernel's part of a system call** with the answer `res` and the memory
`mem`: `rax` holds the answer; `rcx`, `r11`, the status flags and the vector registers are the given values (any);
the rest is kept. -/
def afterCall (t : MachineData) (res : BitVec 64) (mem : DataMem) (rcx r11 : UInt64) (fl : StatusFlags)
    (z : RegZmms) : MachineData :=
  { regs := { t.regs with rax := UInt64.ofBitVec res, rcx := rcx, r11 := r11 },
    zmms := z, status := fl, df := t.df, dmem := mem }

/-- **The instruction `syscall`**: `rax` holds the number of one of the six calls, and for every outcome of the
kernel's part the process goes on at the next instruction. -/
def sysCall (image : Nat → Prop) (fs : List UInt8 → ByteArray → Prop) (p : Proc) (next : Int64)
    (post : Proc → Prop) : Prop :=
  ∃ c : OsCall, p.m.data.regs.rax.toNat = sysNumber c ∧
    kernel image fs c p.m.data p.file fun res mem file =>
      ∀ (rcx r11 : UInt64) (fl : StatusFlags) (z : RegZmms),
        post ⟨⟨afterCall p.m.data res mem rcx r11 fl z, next⟩, file⟩

/-- **One step of the process that runs the bytes of `secs`.** -/
def procStep (secs : List Section) (image : Nat → Prop) (fs : List UInt8 → ByteArray → Prop) (p : Proc)
    (post : Proc → Prop) : Prop :=
  ∃ d next, Fetch secs p.m.pc d next ∧
    match d with
    | .syscall => sysCall image fs p next post
    | d => Kraken.Effects.All (fun m => post ⟨m, p.file⟩) (run d p.m next)

/-- **The process is about to exit with the status `status`**: it is at a `syscall`, `rax` holds the number of
`exit_group` and `rdi` holds `status`. -/
def Exits (secs : List Section) (p : Proc) (status : Nat) : Prop :=
  (∃ next, Fetch secs p.m.pc .syscall next) ∧ p.m.data.regs.rax.toNat = 231 ∧ p.m.data.regs.rdi.toNat = status

end Leap.Machine
