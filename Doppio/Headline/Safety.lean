module

public import Doppio.Headline.Process
public import ConLecheStatement.TwoCalls

open Kraken.X64

/-!
# What the process touches on its way to the exit: the statement of the additional theorem

DEFINITIONS ONLY, for any program file `f` (`Doppio/Headline/File.lean`). The theorem about the binary is `Doppio.safe`
(`Doppio/Headline/Safe.lean`). It stands beside the main theorem, `Doppio.sound` (`Doppio/Headline.lean`), which says what the
exit status 0 means.

`Safety f` says of a program file `f`: from every state in which the operating system starts a process of `f`, every run
comes to its exit, and ON THE WAY

* every instruction that runs is fetched from an executable, non-writable segment of the file (`File.fetch`, as in
  `Doppio/Headline/Process.lean`);
* every byte that an instruction WRITES is a byte that the process mapped itself (`Own`) or one of the 8 bytes below
  the stack pointer of the entry (`Slot`);
* every byte that an instruction READS is one of those, a byte of the file's own image, or a byte of the command line;
* the six system calls are made as the contract says (`kernel`, `Doppio/Start/Os.lean`), and besides: `read` fills only
  memory the process mapped itself, `write` hands over only bytes of the file's own image, to the descriptor 1 or 2,
  the name given to `openat` is a byte string of the command line, and `madvise` names only memory the process mapped
  itself.

It differs from `step` of `Doppio/Headline/Process.lean` in one thing: Kraken's access requests are checked
(`V2.AllP`, the definition that the statement about the checker's two calls uses) instead of dropped
(`Kraken.Effects.All`), and the kernel's own accesses are named. A run of `stepSafe` is a run of `step`
(`Doppio/Headline/SafetyCheck.lean`).

It does not say with which exit status a run ends, and it gives no number of steps and no bound on memory. Inside the
memory that the process mapped itself it does not tell one part from another.
-/

@[expose] public section

namespace Doppio

open ConLecheX86.Start (OsCall Proc kernel HasAt CStr pageUp)
open ConLecheX86.Check (V2.AllP)

/-- **A byte that was not mapped when the process started.** The process's only call that maps memory is `mmap`, and
an access to a byte that is not mapped has no step: a byte of `Own` that a run touches is one that the run mapped. -/
def Own (p0 : Proc) (x : Nat) : Prop := BitVec.ofNat 64 x ∉ p0.m.data.dmem

/-- **One of the 8 bytes below the stack pointer of the entry**: where a `call` of the start code keeps its return
address. -/
def Slot (p0 : Proc) (x : Nat) : Prop :=
  (BitVec.ofNat 64 x - (p0.m.data.regs.rsp.toBitVec - 8#64)).toNat < 8

/-- **A byte of the command line** as the kernel left it at the entry: the number of arguments and the addresses of
the arguments (at the stack pointer), or a byte of an argument, its zero byte counted. -/
def ArgByte (args : List (List UInt8)) (p0 : Proc) (x : Nat) : Prop :=
  (BitVec.ofNat 64 x - p0.m.data.regs.rsp.toBitVec).toNat < 8 * (args.length + 1) ∨
  ∃ (i : Nat) (h : i < args.length) (a : BitVec 64),
    HasAt p0.m.data.dmem (p0.m.data.regs.rsp.toBitVec + BitVec.ofNat 64 (8 + 8 * i)) (Int.toBytes 8 a.toInt) ∧
    (BitVec.ofNat 64 x - a).toNat ≤ args[i].length

/-- **What an instruction may write.** -/
def Writable (p0 : Proc) (x : Nat) : Prop := Own p0 x ∨ Slot p0 x

/-- **What an instruction may read.** -/
def Readable (f : File) (args : List (List UInt8)) (p0 : Proc) (x : Nat) : Prop :=
  Writable p0 x ∨ f.image x ∨ ArgByte args p0 x

/-- The `n` bytes at the address `a` all lie in `S`. -/
def BlockIn (S : Nat → Prop) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, S ((a + BitVec.ofNat 64 i).toNat)

/-- **What the kernel touches for the process at a system call.** `read` writes only into memory the process mapped
itself; `write` takes only bytes of the file's own image, for the descriptor 1 or 2; the name for `openat` is a byte
string of the command line; `madvise` names only memory the process mapped itself. -/
def kernelTouch (f : File) (args : List (List UInt8)) (p0 : Proc) (c : OsCall) (t : MachineData) : Prop :=
  match c with
  | .read => BlockIn (Own p0) t.regs.rsi.toBitVec t.regs.rdx.toNat
  | .write => (t.regs.rdi.toNat = 1 ∨ t.regs.rdi.toNat = 2) ∧ BlockIn f.image t.regs.rsi.toBitVec t.regs.rdx.toNat
  | .openat => ∀ name, CStr t.dmem t.regs.rsi.toBitVec name →
      BlockIn (ArgByte args p0) t.regs.rsi.toBitVec (name.length + 1)
  | .madvise => BlockIn (Own p0) t.regs.rdi.toBitVec (pageUp t.regs.rsi.toNat)
  | .mmap => True
  | .exit => True

/-- **One step of the process, every access checked** against what the process may touch, seen from its entry state
`p0` with the command line `args`. -/
def stepSafe (f : File) (args : List (List UInt8)) (p0 p : Proc) (post : Proc → Prop) : Prop :=
  letI := noLabels
  match f.fetch p.m.pc with
  | none => False
  | some (.syscall, next) =>
    (∀ c : OsCall, p.m.data.regs.rax.toNat = sysNumber c → kernelTouch f args p0 c p.m.data) ∧ syscall f p next post
  | some (.jcc cc distance, next) =>
    post ⟨⟨p.m.data, if cc.interp p.m.data.status then next + distance else next⟩, p.input⟩
  | some (.instr i, next) =>
    V2.AllP (Readable f args p0) (Writable p0) (fun _ => True) (fun m => post ⟨m, p.input⟩)
      (i.interp p.m.data ⟨p.m.pc, next⟩ (fun data => .done ⟨data, next⟩) (fun target data => .done ⟨data, target⟩))

/-- **Every run of the program file `f` comes to its exit and touches, on the way, only what it may.** -/
def Safety (f : File) : Prop :=
  ∀ (args : List (List UInt8)) (p0 : Proc), Entry f args p0 →
    Eventually (stepSafe f args p0) (fun q => ∃ status, Exits f q status) p0

end Doppio
