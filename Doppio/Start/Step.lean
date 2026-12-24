module

public import Doppio.Start.Os
public import ConLecheStatement.KrakenWP.Host

open Kraken.X64

/-!
# A call of a routine of `os.s`, as one step of the process

DEFINITIONS ONLY, and none of them is in the headline theorem: they are the form in which the start code is proved.
The start code (`checker/start/_start.s`, read in `Doppio/Start/Text.lean`) reaches the operating system through the
six routines of `checker/start/os.s`: each sets the number of its system call, executes `syscall` and returns.
`syscall` is not in Kraken's syntax, so no Lean file reads those routines as a program of Kraken. Here a call of a
routine is one step: the contract's part (`kernel`, `Doppio/Start/Os.lean`), then the routine's `retq`. That the bytes
of the routines do this is proved at the bytes of the binary (`Doppio/Binary/`).

* `osCall`: the contract's part, then the routine's `retq`, which reads the return address in the memory the kernel
  left. `rax` holds the answer, `rsp` is 8 higher, `rcx`, `r11`, the status flags and the vector registers hold
  anything, every other register and the direction flag are kept.
* `sysStep`: the step of the process. At the address of one of the six routines it is `osCall`; anywhere else it is
  Kraken's step (`step1`) of the program. `step1` does not check an access against a page's permissions.
* `Exited`: the process is at `os_exit`.
-/

@[expose] public section

namespace ConLecheX86.Start

open Kraken (Labels WellFormedLayout)

/-- The label of a routine. -/
def OsCall.name : OsCall → Kraken.Label
  | .openat => "os_openat"
  | .read => "os_read"
  | .mmap => "os_mmap"
  | .madvise => "os_madvise"
  | .write => "os_write"
  | .exit => "os_exit"

/-- The address of a routine in the program. -/
def entry [Host] (c : OsCall) : Int64 := Kraken.Labels.label! c.name

/-- **The return address of a routine**: the eight bytes at `rsp`, as Kraken's `ret` reads them. -/
def RetAddr (t : MachineData) (ra : Int64) : Prop :=
  ∃ v : Int, Mem.loadInt t.dmem t.regs.rsp.toBitVec 8 = some v ∧ ra = Int64.ofBitVec (BitVec.ofInt 64 v)

/-- **The registers and the memory after a routine has returned** with the answer `res` and the memory `mem`: `rax`
the answer, `rsp` 8 higher; `rcx`, `r11`, the status flags and the vector registers are the given values (any); the
rest is kept. -/
def back (t : MachineData) (res : BitVec 64) (mem : DataMem) (rcx r11 : UInt64) (fl : StatusFlags)
    (z : RegZmms) : MachineData :=
  { regs := { t.regs with
      rax := UInt64.ofBitVec res, rcx := rcx, r11 := r11,
      rsp := UInt64.ofBitVec (t.regs.rsp.toBitVec + 8#64) },
    zmms := z, status := fl, df := t.df, dmem := mem }

/-- **A call of a routine, as one step**: the kernel's part, then the routine's `retq`. For every outcome of the
kernel's part the return address is readable in the memory the kernel left, and the state returned to the caller
meets `post`. -/
def osCall (image : Nat → Prop) (c : OsCall) (p : Proc) (post : Proc → Prop) : Prop :=
  kernel image c p.m.data p.input fun res mem input =>
    ∃ ra : Int64, RetAddr { p.m.data with dmem := mem } ra ∧
      ∀ (rcx r11 : UInt64) (fl : StatusFlags) (z : RegZmms),
        post ⟨⟨back p.m.data res mem rcx r11 fl z, ra⟩, input⟩

/-- **The step of the process**: at the address of exactly one routine, that routine's call; at no routine's
address, Kraken's step of the program. -/
def sysStep [Host] (image : Nat → Prop) (p : Proc) (post : Proc → Prop) : Prop :=
  (∃ c : OsCall, p.m.pc = entry c ∧ (∀ c' : OsCall, p.m.pc = entry c' → c' = c) ∧ osCall image c p post) ∨
  ((∀ c : OsCall, p.m.pc ≠ entry c) ∧ step1 Host.exe p.m fun m' => post ⟨m', p.input⟩)

/-- **The run has ended**: the process is at the entry of `os_exit`. Its exit status is `rdi`. -/
def Exited [Host] (p : Proc) : Prop := p.m.pc = entry .exit

/-- **The routines' addresses**: the six are distinct, and Kraken's step does not run at any of them (what sits
there is not in Kraken's syntax: in a program that Kraken can lay out, a label and then the routine's bytes as
data). -/
structure OsEntries [Host] : Prop where
  distinct : ∀ c c' : OsCall, entry c = entry c' → c = c'
  noStep : ∀ (c : OsCall) (d : MachineData) (post : MachineState → Prop), ¬ step1 Host.exe ⟨d, entry c⟩ post

end ConLecheX86.Start
