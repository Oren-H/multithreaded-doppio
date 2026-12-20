module

public import Leap.Statement.Strong
public import Leap.Start.Text
public import Kraken.X64.OmniSemantics

/-!
# The operating system, as the theorem of the start code takes it

DEFINITIONS ONLY. The start code (`checker/start/_start.s`, read in `Leap/Start/Text.lean`) reaches the kernel
through six routines of `checker/start/os.s`: each sets the number of its system call, executes `syscall` and
returns. `syscall` is not in Kraken's syntax, so no Lean file reads those routines. This module says what a call of
each is taken to do: the contract of the operating system that the theorem of `Leap/Start/Run.lean` assumes.

* `Proc`: the state of the process: Kraken's machine state, and the file the process has open (its descriptor and
  its bytes), if any.
* `HasAt`, `CStr`: bytes at an address of the memory; a name in memory: its bytes, none of them zero, and then a
  zero byte.
* `kernel c t file k`: what the call `c` may do from the registers and the memory `t`: `k res mem file'` holds for
  every answer `res`, memory `mem` and open file `file'` that the kernel may leave. A call whose arguments are not
  the ones written below has no meaning here (`False`), so nothing can be proved of a program that makes it.
  * `os_openat`: read-only, of the name `path` that is at `rsi` (`CStr`), taken from the current directory (`rdi`
    is -100, `AT_FDCWD`). It fails (a negative answer) or it answers a descriptor (not negative) of a file whose
    bytes `b` are bytes that the file system gives that name (`fs path b`); the state keeps them from then on.
  * `os_fstat`, of the open descriptor: it fails, or it answers 0 and has written 144 bytes at the buffer, of
    which the eight at offset 48 are the file's length.
  * `os_mmap`, without a wanted address, at offset 0: it fails (an answer above `-4096`, unsigned), or it answers
    the address `p` of whole fresh pages: none of their bytes was mapped, none is a byte of the binary's own
    image. The pages are added to the memory. Anonymous pages hold zero bytes; the pages of the open file, mapped
    at its whole length, hold the file's bytes and then any bytes up to the end of the last page.
  * `os_madvise`: with the advice 14 (huge pages) nothing changes; with the advice 4 (the pages may be given
    back) the bytes of the range may change, no other byte does, and no byte becomes mapped or unmapped.
  * `os_write`: any answer, no change. The theorem says nothing of what is written.
  * `os_exit`: the run ends; it has no next state.
* `osCall`: a call of a routine as one step: the kernel's part, then the routine's `retq`, which reads the
  return address in the memory the kernel left (`os_fstat` has written its buffer, `os_mmap` has added pages,
  `os_madvise` may have changed a range). `rax` holds the answer, `rsp` is 8 higher, `rcx`, `r11`, the status
  flags and the vector registers hold anything, every other register and the direction flag are kept. A call of
  `os_openat` is a step only if `may` holds of the name at `rsi`.
* `sysStep`: the step of the process. At the address of one of the six routines it is `osCall`; anywhere else it is
  Kraken's step (`step1`) of the program. `step1` does not check an access against a page's permissions.

The model has four parameters: the program (the class `Host`); `image`, the addresses of the binary's own image
(what the loader mapped from the file), which no new mapping overlaps; `fs`, the file system: `fs path b` says that
the file named `path` holds the bytes `b`; and `may`, the names the process may open. `may` is no part of the
kernel's contract. It is a monitor: a state at `os_openat` whose name at `rsi` is not one that `may` allows has no
step, so a theorem that every run of `sysStep image fs may` ends says besides that the process hands `os_openat`
no name but one that `may` allows.
-/

@[expose] public section

namespace ConLecheX86.Start

open Kraken (Labels WellFormedLayout)
open ConLecheX86.Check

/-- The six routines of `checker/start/os.s`. -/
inductive OsCall where
  | openat | fstat | mmap | madvise | write | exit
  deriving DecidableEq, Repr

/-- The label of a routine. -/
def OsCall.name : OsCall → Kraken.Label
  | .openat => "os_openat"
  | .fstat => "os_fstat"
  | .mmap => "os_mmap"
  | .madvise => "os_madvise"
  | .write => "os_write"
  | .exit => "os_exit"

/-- The address of a routine in the program. -/
def entry [Host] (c : OsCall) : Int64 := Kraken.Labels.label! c.name

/-- The file a process has open: its descriptor and its bytes. -/
abbrev OpenFile := Option (BitVec 64 × ByteArray)

/-- **The state of the process**: the machine, and the open file. -/
structure Proc where
  m : MachineState
  file : OpenFile

/-- The bytes `bs` are at `a` in `m`. -/
def HasAt (m : DataMem) (a : BitVec 64) (bs : List UInt8) : Prop :=
  ∀ i (h : i < bs.length), m[a + BitVec.ofNat 64 i]? = some bs[i]

/-- **A name in memory**: the bytes `s` and then a zero byte are at `p`; `s` holds no zero byte. -/
def CStr (m : DataMem) (p : BitVec 64) (s : List UInt8) : Prop :=
  HasAt m p (s ++ [0]) ∧ (0 : UInt8) ∉ s ∧ p.toNat + s.length < 2 ^ 64

/-- The bytes of `n` bytes' pages (4096 bytes each). -/
def pageUp (n : Nat) : Nat := (n + 4095) / 4096 * 4096

/-- **Fresh pages at `p`**, `n` bytes: page-aligned, in the lower half of the address space, none of the bytes
mapped, none a byte of the binary's image. -/
def Fresh (image : Nat → Prop) (mem : DataMem) (p : BitVec 64) (n : Nat) : Prop :=
  p.toNat % 4096 = 0 ∧ p.toNat + n ≤ 2 ^ 63 ∧
  (∀ i, i < n → (p + BitVec.ofNat 64 i) ∉ mem) ∧
  (∀ i, i < n → ¬ image (p.toNat + i))

/-- **The memory after the pages of a range were given back** (`madvise` with the advice 4): the same bytes are
mapped, and every byte outside `[a, a + n)` is unchanged. -/
def GivenBack (mem : DataMem) (a : BitVec 64) (n : Nat) (mem' : DataMem) : Prop :=
  (∀ x : BitVec 64, x ∈ mem' ↔ x ∈ mem) ∧
  (∀ x : BitVec 64, ¬ (x - a).toNat < n → mem'[x]? = mem[x]?)

/-- **What a system call may do**: `k res mem file'` for every answer, memory and open file the kernel may leave
(see the head of this file). `fs` is the file system: `fs path b` says that the file named `path` holds the bytes
`b`. -/
def kernel (image : Nat → Prop) (fs : List UInt8 → ByteArray → Prop) (c : OsCall) (t : MachineData)
    (file : OpenFile) (k : BitVec 64 → DataMem → OpenFile → Prop) : Prop :=
  match c with
  | .openat =>
    t.regs.rdi.toBitVec.toInt = -100 ∧ t.regs.rdx.toBitVec = 0#64 ∧
    ∃ path : List UInt8, CStr t.dmem t.regs.rsi.toBitVec path ∧
      (∀ res : BitVec 64, res.msb = true → k res t.dmem file) ∧
      (∀ (res : BitVec 64) (b : ByteArray), res.msb = false → b.size < 2 ^ 63 → fs path b →
        k res t.dmem (some (res, b)))
  | .fstat =>
    ∃ b : ByteArray, file = some (t.regs.rdi.toBitVec, b) ∧
      (∀ res : BitVec 64, res.msb = true → k res t.dmem file) ∧
      (∀ before after : List UInt8, before.length = 48 → after.length = 88 →
        k 0#64 (Mem.storeBytes t.dmem t.regs.rsi.toBitVec (before ++ (Int.toBytes 8 b.size ++ after))) file)
  | .mmap =>
    t.regs.rdi.toBitVec = 0#64 ∧ t.regs.r9.toBitVec = 0#64 ∧
    (∀ res : BitVec 64, 2 ^ 64 - 4096 < res.toNat → k res t.dmem file) ∧
    (((t.regs.r10.toBitVec = 34#64 ∨ t.regs.r10.toBitVec = 16418#64) ∧
        (t.regs.rdx.toBitVec = 1#64 ∨ t.regs.rdx.toBitVec = 3#64) ∧
        ∀ p : BitVec 64, Fresh image t.dmem p (pageUp t.regs.rsi.toNat) →
          k p (Mem.storeBytes t.dmem p (List.replicate (pageUp t.regs.rsi.toNat) 0)) file) ∨
     (∃ b : ByteArray, file = some (t.regs.r8.toBitVec, b) ∧
        t.regs.r10.toBitVec = 2#64 ∧ t.regs.rdx.toBitVec = 1#64 ∧ t.regs.rsi.toNat = b.size ∧
        ∀ (p : BitVec 64) (tail : List UInt8), Fresh image t.dmem p (pageUp b.size) →
          b.size + tail.length = pageUp b.size →
          k p (Mem.storeBytes t.dmem p (b.data.toList ++ tail)) file))
  | .madvise =>
    (t.regs.rdx.toBitVec = 14#64 ∧ ∀ res : BitVec 64, k res t.dmem file) ∨
    (t.regs.rdx.toBitVec = 4#64 ∧
      ∀ (res : BitVec 64) (mem : DataMem), GivenBack t.dmem t.regs.rdi.toBitVec t.regs.rsi.toNat mem →
        k res mem file)
  | .write => ∀ res : BitVec 64, k res t.dmem file
  | .exit => False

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
meets `post`. `may`: the names this step lets the process open (a monitor of the proof, no part of the kernel's
contract): a call of `os_openat` is a step only if `may` holds of the name at `rsi`. -/
def osCall (image : Nat → Prop) (fs : List UInt8 → ByteArray → Prop) (may : List UInt8 → Prop) (c : OsCall)
    (p : Proc) (post : Proc → Prop) : Prop :=
  (c = .openat → ∃ path : List UInt8, CStr p.m.data.dmem p.m.data.regs.rsi.toBitVec path ∧ may path) ∧
  kernel image fs c p.m.data p.file fun res mem file =>
    ∃ ra : Int64, RetAddr { p.m.data with dmem := mem } ra ∧
      ∀ (rcx r11 : UInt64) (fl : StatusFlags) (z : RegZmms),
        post ⟨⟨back p.m.data res mem rcx r11 fl z, ra⟩, file⟩

/-- **The step of the process**: at the address of exactly one routine, that routine's call; at no routine's
address, Kraken's step of the program. -/
def sysStep [Host] (image : Nat → Prop) (fs : List UInt8 → ByteArray → Prop) (may : List UInt8 → Prop) (p : Proc)
    (post : Proc → Prop) : Prop :=
  (∃ c : OsCall, p.m.pc = entry c ∧ (∀ c' : OsCall, p.m.pc = entry c' → c' = c) ∧ osCall image fs may c p post) ∨
  ((∀ c : OsCall, p.m.pc ≠ entry c) ∧ step1 Host.exe p.m fun m' => post ⟨m', p.file⟩)

/-- **The run has ended**: the process is at the entry of `os_exit`. Its exit status is `rdi`. -/
def Exited [Host] (p : Proc) : Prop := p.m.pc = entry .exit

/-- **The routines' addresses**: the six are distinct, and Kraken's step does not run at any of them (what sits
there is not in Kraken's syntax: in a program that Kraken can lay out, a label and then the routine's bytes as
data). -/
structure OsEntries [Host] : Prop where
  distinct : ∀ c c' : OsCall, entry c = entry c' → c = c'
  noStep : ∀ (c : OsCall) (d : MachineData) (post : MachineState → Prop), ¬ step1 Host.exe ⟨d, entry c⟩ post

end ConLecheX86.Start
