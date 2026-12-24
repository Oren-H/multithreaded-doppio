module

public import Kraken.X64.OmniSemantics

open Kraken.X64

/-!
# The operating system: what each system call of the process may do

DEFINITIONS ONLY. The process makes six system calls, each from one routine of `checker/start/os.s`. The instruction
`syscall` has no meaning in Kraken's instruction semantics; this module gives it one: the CONTRACT of the operating
system (`kernel`), which the theorems about the process take as what Linux does. It is trusted, not proved.

**How to read it.** `kernel image c t input k` says: when the call `c` is made with the registers and the memory `t`
and the input record `input`, then `k answer memory record` holds for EVERY answer, memory and record that the
operating system may leave. The more outcomes a clause admits, the more a theorem about the process has to cover, and
the less is trusted. A call with other arguments than the clause names has no meaning here (`False`), so nothing can
be proved of a program that makes it.

**What "the bytes of FILE" are.** No file system is modelled, and no size that the system reports is used. The state
of the process carries a record of its input (`Input`): the name it handed to `openat`, the descriptor it got, the
bytes that `read` has handed over so far, in their order, and whether the last `read` answered 0. The input of the
process IS the bytes that `read` handed over until it answered 0.

**Premise about the world (it cannot be said in Lean): the kernel itself answers.** The contract describes a process
whose system calls are carried out by the Linux kernel, and whose memory nobody else writes. It says nothing of a
process that runs under a system-call filter (seccomp) or a tracer (ptrace) that answers a call without carrying it
out, or under a debugger or another process that changes its memory: there a call may answer what no clause admits.
A filter that only refuses calls, with an error answer or by ending the process, is within the contract.

The calls:

* `openat`: opens for reading the file whose name is at `rsi`, taken from the current directory (`rdi` = -100,
  `AT_FDCWD`; `rdx` = 0, `O_RDONLY`), while the process has no input yet. It fails (a negative answer), or it answers
  a descriptor and the record begins: that name, that descriptor, no byte read.
* `read`: asks for at most `rdx` bytes (at least one) of the input's descriptor, into the `rdx` mapped bytes at `rsi`.
  It fails (a negative answer), or it hands over some bytes `bs`, at most `rdx` of them: they are at `rsi`, they are
  added to the record, and the answer is their number. The answer 0 marks the record as ended: this is what `read`
  answers at the end of a file. In every case the rest of the buffer may hold anything afterwards, and no byte outside
  the buffer has changed.
* `mmap`: asks for `rsi` bytes of new memory (`rdx` = 3, readable and writable; `r10` = 0x4022, private, anonymous, not
  reserved; no wanted address). It fails (an answer above `-4096`, unsigned), or it answers the address of whole fresh
  pages that hold zero bytes: none of their bytes was mapped before, and none is a byte of the program's own image.
* `madvise`, of the `rsi` bytes at `rdi`: with the advice 14 (use huge pages) nothing changes. With the advice 4 (the
  pages may be given back) the bytes of the range may hold anything afterwards; the range is `rsi` rounded up to whole
  pages (`pageUp`), because that is what Linux gives back for a length that ends inside a page. No other byte changes,
  and no byte becomes mapped or unmapped.
* `write`: any answer, and nothing changes. So no theorem says what the process prints.
* `exit` (`exit_group`): the run ends. It has no next state; the exit status is `rdi`.

**What is outside the contract:** a call that never answers (`openat` or `read` of a pipe that nobody writes to), and a
process that a signal ends (from outside; when no memory is left; or by a call of its own, a `write` to a pipe that
nobody reads any more). So "every run ends at the exit" is said of a process whose calls all answer and that no signal
ends. A process of the other kind has no exit status 0.
-/

@[expose] public section

namespace ConLecheX86.Start

/-- The six system calls of the process. -/
inductive OsCall where
  | openat | read | mmap | madvise | write | exit
  deriving DecidableEq, Repr

/-- **The record of the process's input**: the name it was opened by, its descriptor, the bytes that `read` has handed
over so far, and whether the last `read` answered 0. -/
structure Input where
  name : List UInt8
  fd : BitVec 64
  bytes : ByteArray
  ended : Bool

/-- **The state of the process**: the machine, and the record of its input (`none`: no file was opened). -/
structure Proc where
  m : MachineState
  input : Option Input

/-- The bytes `bs` are at the address `a` of the memory `m`. -/
def HasAt (m : DataMem) (a : BitVec 64) (bs : List UInt8) : Prop :=
  ∀ i (h : i < bs.length), m[a + BitVec.ofNat 64 i]? = some bs[i]

/-- **A name in memory**: the bytes `s` and then a zero byte are at `p`; `s` holds no zero byte. -/
def CStr (m : DataMem) (p : BitVec 64) (s : List UInt8) : Prop :=
  HasAt m p (s ++ [0]) ∧ (0 : UInt8) ∉ s ∧ p.toNat + s.length < 2 ^ 64

/-- **The `n` bytes at `a` are mapped** in the memory `m`. -/
def Mapped (m : DataMem) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ x : BitVec 64, (x - a).toNat < n → x ∈ m

/-- **Only the `n` bytes at `a` may have changed** from the memory `m` to the memory `m'`: every byte outside them is
as it was, and the same bytes are mapped. -/
def ChangedIn (m : DataMem) (a : BitVec 64) (n : Nat) (m' : DataMem) : Prop :=
  (∀ x : BitVec 64, x ∈ m' ↔ x ∈ m) ∧
  (∀ x : BitVec 64, ¬ (x - a).toNat < n → m'[x]? = m[x]?)

/-- `n` rounded up to whole pages of 4096 bytes. -/
def pageUp (n : Nat) : Nat := (n + 4095) / 4096 * 4096

/-- **Fresh pages**: the `n` bytes at `p` begin at a page, lie in the lower half of the address space, none of them is
mapped in `m`, and none is a byte of the program's own image. -/
def Fresh (image : Nat → Prop) (m : DataMem) (p : BitVec 64) (n : Nat) : Prop :=
  p.toNat % 4096 = 0 ∧ p.toNat + n ≤ 2 ^ 63 ∧
  (∀ i, i < n → (p + BitVec.ofNat 64 i) ∉ m) ∧
  (∀ i, i < n → ¬ image (p.toNat + i))

/-- **THE CONTRACT**: what a system call may do (the head of this file says it in words). `image`: the addresses of
the bytes of the program itself, as the loader placed them. `k answer memory record` must hold for every answer,
memory and input record that the operating system may leave. -/
def kernel (image : Nat → Prop) (c : OsCall) (t : MachineData) (input : Option Input)
    (k : BitVec 64 → DataMem → Option Input → Prop) : Prop :=
  match c with
  | .openat =>
    input = none ∧ t.regs.rdi.toBitVec.toInt = -100 ∧ t.regs.rdx.toBitVec = 0#64 ∧
    ∃ name : List UInt8, CStr t.dmem t.regs.rsi.toBitVec name ∧
      (∀ res : BitVec 64, res.msb = true → k res t.dmem none) ∧
      (∀ fd : BitVec 64, fd.msb = false → k fd t.dmem (some ⟨name, fd, .empty, false⟩))
  | .read =>
    ∃ f : Input, input = some f ∧ t.regs.rdi.toBitVec = f.fd ∧
      0 < t.regs.rdx.toNat ∧ Mapped t.dmem t.regs.rsi.toBitVec t.regs.rdx.toNat ∧
      ∀ mem : DataMem, ChangedIn t.dmem t.regs.rsi.toBitVec t.regs.rdx.toNat mem →
        (∀ res : BitVec 64, res.msb = true → k res mem input) ∧
        (∀ bs : ByteArray, bs.size ≤ t.regs.rdx.toNat → HasAt mem t.regs.rsi.toBitVec bs.data.toList →
          k (BitVec.ofNat 64 bs.size) mem (some ⟨f.name, f.fd, f.bytes ++ bs, bs.isEmpty⟩))
  | .mmap =>
    t.regs.rdi.toBitVec = 0#64 ∧ t.regs.rdx.toBitVec = 3#64 ∧ t.regs.r10.toBitVec = 16418#64 ∧
    t.regs.r9.toBitVec = 0#64 ∧
      (∀ res : BitVec 64, 2 ^ 64 - 4096 < res.toNat → k res t.dmem input) ∧
      (∀ p : BitVec 64, Fresh image t.dmem p (pageUp t.regs.rsi.toNat) →
        k p (Mem.storeBytes t.dmem p (List.replicate (pageUp t.regs.rsi.toNat) 0)) input)
  | .madvise =>
    (t.regs.rdx.toBitVec = 14#64 ∧ ∀ res : BitVec 64, k res t.dmem input) ∨
    (t.regs.rdx.toBitVec = 4#64 ∧
      ∀ (res : BitVec 64) (mem : DataMem), ChangedIn t.dmem t.regs.rdi.toBitVec (pageUp t.regs.rsi.toNat) mem →
        k res mem input)
  | .write => ∀ res : BitVec 64, k res t.dmem input
  | .exit => False

end ConLecheX86.Start
