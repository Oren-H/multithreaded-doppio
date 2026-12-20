module

public import Leap.Binary.Process
public import Leap.Bytes.PlaceRun
public import Leap.Bytes.PlaceImage
public import Leap.Start.Whole
import all Leap.Start.Run

/-!
# A run of the process of Kraken's program is a run of the process of the bytes

`Leap/Start/Os.lean` states the process of a Kraken program (`sysStep`): Kraken's step of the program, and at the
address of a routine of `os.s` the whole routine as one step (`osCall`). `Leap/Binary/Process.lean` states the
process of the bytes (`procStep`): the instruction the machine fetches, and at a `syscall` the kernel's part
alone. This file proves that a run of the first is a run of the second, when the program is placed over the code
sections (`Placed`) and each routine is, at the bytes, the three instructions

    movl $N, %eax        N the number of the system call
    syscall
    retq

(`Routines`). The routine's first instruction leaves the registers the kernel reads as they were; the kernel's
part is the same contract; the `retq` reads the return address in the memory the kernel left and gives the state
that `osCall` gives.

The step of the start-code theorem has a monitor (`may`: the names the process may hand to `openat`). The run of
the bytes has none; instead `Placed.process` keeps a fact about the open file (`FileInv`): its bytes are bytes the
file system gives a name that `may` allows. The monitor gives the name at each `openat` (`kernel_inv`, with
`CStr.unique`), and the kernel's contract gives the bytes.

`process_run` puts the parts together for a program that begins with the start code: the theorem of the start
code (`start_ends`, `Leap/Start/Whole.lean`) gives the run of Kraken's process, and that run is a run of the bytes
that ends at the `syscall` of `exit_group`.

Nothing here is trusted.
-/

public section

namespace Leap.Machine

open Kraken (Labels WellFormedLayout)
open Leap.Bytes
open ConLecheX86.Check
open ConLecheX86.Start

/-- `movl $n, %eax` as the decoder gives it. -/
abbrev movEax (n : Int64) : Decoded :=
  .instr (.regular .W64 .W32 (.mov (.reg (.low .rax .W32)) (.imm (.int64 n))))

/-- `retq` as the decoder gives it. -/
abbrev retq : Decoded := .instr (.regular .W64 .W64 .ret)

/-- `movl $n, %eax` puts `n` in `rax` and goes on. -/
theorem run_movEax (n : Int64) (s : MachineState) (next : Int64) (post : MachineState → Prop) :
    Kraken.Effects.All post (run (movEax n) s next) ↔
      post ⟨{ s.data with regs := { s.data.regs with
        rax := UInt64.ofBitVec ((n.toBitVec.truncate 32).zeroExtend 64) } }, next⟩ :=
  Iff.rfl

/-- `retq` takes the return address from the stack and goes on there. -/
theorem run_retq (s : MachineState) (next : Int64) (post : MachineState → Prop) (ra : Int64)
    (h : RetAddr s.data ra) :
    Kraken.Effects.All post (run retq s next) ↔
      post ⟨{ s.data with regs := { s.data.regs with
        rsp := UInt64.ofBitVec (s.data.regs.rsp.toBitVec + 8#64) } }, ra⟩ := by
  obtain ⟨v, hv, rfl⟩ := h
  have hv' : Mem.loadInt s.data.dmem (s.data.regs.get64 Reg64.rsp) Width.W64.bytes = some v := hv
  unfold run
  simp only [Decoded.interp, Instr.interp, Operation.interp, MachineData.load]
  show Kraken.Effects.All post (Kraken.require_access require_read_access _ _ _) ↔ _
  rw [Kraken.Effects.All_require_read_access]
  simp only [hv']
  exact Iff.rfl

/-- An outcome that meets one condition meets a weaker one. -/
theorem all_mono {post post' : MachineState → Prop} (h : ∀ s, post s → post' s) (eff : Effects) :
    Kraken.Effects.All post eff → Kraken.Effects.All post' eff := by
  induction eff with
  | done a => exact h a
  | unimplemented _ => exact id
  | gp_unaligned _ _ => exact id
  | divide_error => exact id
  | unaligned_sp _ => exact id
  | nonmem_load _ _ _ _ _ => exact id
  | nonmem_store _ _ _ _ _ => exact id
  | undefined cont ih => exact fun hh v => ih v (hh v)
  | require_read_access r cont ih => exact ih ()
  | require_write_access r cont ih => exact ih ()
  | require_exec_access p cont ih => exact ih ()

/-- **The open file is a file the process may open**: its bytes are bytes the file system gives a name that
`may` allows. -/
@[expose] def FileInv (fs : List UInt8 → ByteArray → Prop) (may : List UInt8 → Prop) (file : OpenFile) : Prop :=
  ∀ fd b, file = some (fd, b) → ∃ path, may path ∧ fs path b

/-- The kernel's part with a weaker conclusion. -/
theorem kernel_mono {image : Nat → Prop} {fs : List UInt8 → ByteArray → Prop} {c : OsCall} {t : MachineData}
    {file : OpenFile} {k k' : BitVec 64 → DataMem → OpenFile → Prop} (hk : ∀ res mem f, k res mem f → k' res mem f)
    (h : kernel image fs c t file k) : kernel image fs c t file k' := by
  cases c with
  | openat =>
    obtain ⟨h0, h1, path, hp, h2, h3⟩ := h
    exact ⟨h0, h1, path, hp, fun res hr => hk _ _ _ (h2 res hr),
      fun res b hr hb hf => hk _ _ _ (h3 res b hr hb hf)⟩
  | fstat =>
    obtain ⟨b, h1, h2, h3⟩ := h
    exact ⟨b, h1, fun res hr => hk _ _ _ (h2 res hr), fun bf af hb ha => hk _ _ _ (h3 bf af hb ha)⟩
  | mmap =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨h1, h2, fun res hr => hk _ _ _ (h3 res hr), ?_⟩
    rcases h4 with ⟨h5, h6, h7⟩ | ⟨b, h5, h6, h7, h8, h9⟩
    · exact .inl ⟨h5, h6, fun p hp => hk _ _ _ (h7 p hp)⟩
    · exact .inr ⟨b, h5, h6, h7, h8, fun p tail hp ht => hk _ _ _ (h9 p tail hp ht)⟩
  | madvise =>
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨h1, fun res => hk _ _ _ (h2 res)⟩
    · exact .inr ⟨h1, fun res mem hm => hk _ _ _ (h2 res mem hm)⟩
  | write => exact fun res => hk _ _ _ (h res)
  | exit => exact h.elim

/-- The kernel's part does not read `rax`. -/
theorem kernel_rax {image : Nat → Prop} {fs : List UInt8 → ByteArray → Prop} {c : OsCall} {t : MachineData}
    {file : OpenFile} {k : BitVec 64 → DataMem → OpenFile → Prop} (v : UInt64) (h : kernel image fs c t file k) :
    kernel image fs c { t with regs := { t.regs with rax := v } } file k := by
  cases c <;> exact h

/-- **The kernel's part keeps the open file a file the process may open**, when the name handed to `openat` is a
name that `may` allows: the bytes of a newly open file are bytes the file system gives that name. -/
theorem kernel_inv {image : Nat → Prop} {fs : List UInt8 → ByteArray → Prop} {may : List UInt8 → Prop}
    {c : OsCall} {t : MachineData} {file : OpenFile} {k : BitVec 64 → DataMem → OpenFile → Prop}
    (hm : c = .openat → ∃ path : List UInt8, CStr t.dmem t.regs.rsi.toBitVec path ∧ may path)
    (hinv : FileInv fs may file) (h : kernel image fs c t file k) :
    kernel image fs c t file fun res mem f => k res mem f ∧ FileInv fs may f := by
  cases c with
  | openat =>
    obtain ⟨h0, h1, path, hp, h2, h3⟩ := h
    obtain ⟨path', hp', hmay⟩ := hm rfl
    obtain rfl := CStr.unique hp hp'
    refine ⟨h0, h1, path, hp, fun res hr => ⟨h2 res hr, hinv⟩, fun res b hr hb hf => ⟨h3 res b hr hb hf, ?_⟩⟩
    intro fd b' e
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    exact ⟨path, hmay, hf⟩
  | fstat =>
    obtain ⟨b, h1, h2, h3⟩ := h
    exact ⟨b, h1, fun res hr => ⟨h2 res hr, hinv⟩, fun bf af hb ha => ⟨h3 bf af hb ha, hinv⟩⟩
  | mmap =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨h1, h2, fun res hr => ⟨h3 res hr, hinv⟩, ?_⟩
    rcases h4 with ⟨h5, h6, h7⟩ | ⟨b, h5, h6, h7, h8, h9⟩
    · exact .inl ⟨h5, h6, fun p hp => ⟨h7 p hp, hinv⟩⟩
    · exact .inr ⟨b, h5, h6, h7, h8, fun p tail hp ht => ⟨h9 p tail hp ht, hinv⟩⟩
  | madvise =>
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨h1, fun res => ⟨h2 res, hinv⟩⟩
    · exact .inr ⟨h1, fun res mem hm => ⟨h2 res mem hm, hinv⟩⟩
  | write => exact fun res => ⟨h res, hinv⟩
  | exit => exact h.elim

/-- **The routines of the system calls at the bytes**: at the address of each routine the code sections hold
`movl $N, %eax` with the number of its call, then `syscall`, and then, but for `os_exit`, `retq`. -/
structure Routines [Host] (secs : List Section) : Prop where
  at_ : ∀ c : OsCall, ∃ a1 a2, Fetch secs (entry c) (movEax (Int64.ofNat (sysNumber c))) a1 ∧
    Fetch secs a1 .syscall a2 ∧ (c ≠ .exit → ∃ a3, Fetch secs a2 retq a3)

/-- The number `movl $N, %eax` leaves in `rax` is the number of the call. -/
theorem rax_number (c : OsCall) :
    (UInt64.ofBitVec (((Int64.ofNat (sysNumber c)).toBitVec.truncate 32).zeroExtend 64)).toNat = sysNumber c := by
  cases c <;> decide

variable {L : Labels} {secs : List Section} {image : Nat → Prop} {fs : List UInt8 → ByteArray → Prop}
  {may : List UInt8 → Prop}

section
variable [H : Host]

/-- **A call of a routine is three steps of the bytes**, and it keeps the open file a file the process may
open. -/
theorem routine_run (R : Routines secs) {c : OsCall} {d : MachineData} {file : OpenFile} {post : Proc → Prop}
    (h : osCall image fs may c ⟨⟨d, entry c⟩, file⟩ post) (hinv : FileInv fs may file) :
    Eventually (procStep secs image fs) (fun q => post q ∧ FileInv fs may q.file) ⟨⟨d, entry c⟩, file⟩ := by
  obtain ⟨a1, a2, hf1, hf2, hf3⟩ := R.at_ c
  obtain ⟨hmon, hker⟩ := h
  have hne : c ≠ .exit := fun e => by subst e; exact hker
  obtain ⟨a3, hf3⟩ := hf3 hne
  -- `movl $N, %eax`
  refine .step _ (fun q => q = ⟨⟨{ d with regs := { d.regs with
      rax := UInt64.ofBitVec (((Int64.ofNat (sysNumber c)).toBitVec.truncate 32).zeroExtend 64) } }, a1⟩, file⟩)
    ⟨_, a1, hf1, (run_movEax _ _ _ _).mpr rfl⟩ ?_
  rintro _ rfl
  -- `syscall`
  refine .step _ (Eventually (procStep secs image fs) fun q => post q ∧ FileInv fs may q.file)
    ⟨.syscall, a2, hf2, c, rax_number c, ?_⟩ fun _ hq => hq
  have h' : kernel image fs c d file fun res mem f => ∃ ra : Int64, RetAddr { d with dmem := mem } ra ∧
      ∀ (rcx r11 : UInt64) (fl : StatusFlags) (z : RegZmms), post ⟨⟨back d res mem rcx r11 fl z, ra⟩, f⟩ := hker
  refine kernel_mono (fun res mem f hk rcx r11 fl z => ?_) (kernel_rax _ (kernel_inv hmon hinv h'))
  obtain ⟨⟨ra, hra, hpost⟩, hinv'⟩ := hk
  -- `retq`
  refine .step _ (fun q => q = ⟨⟨back d res mem rcx r11 fl z, ra⟩, f⟩) ⟨retq, a3, hf3, ?_⟩ ?_
  · show Kraken.Effects.All _ (run retq _ a3)
    exact (run_retq ⟨afterCall _ res mem rcx r11 fl z, a2⟩ a3 _ ra hra).mpr rfl
  · rintro _ rfl
    exact .done _ ⟨hpost rcx r11 fl z, hinv'⟩

end

/-- **A run of the process of Kraken's program is a run of the process of the bytes**, and the open file stays a
file the process may open. -/
theorem Placed.process {prog : Program} [W : WellFormedLayout prog] (P : Placed L prog secs)
    (R : @Routines ⟨prog, W⟩ secs) {Q : Proc → Prop} {p : Proc}
    (h : Eventually (@sysStep ⟨prog, W⟩ image fs may) Q p) (hinv : FileInv fs may p.file) :
    Eventually (procStep secs image fs) (fun q => Q q ∧ FileInv fs may q.file) p := by
  induction h with
  | done p hq => exact .done p ⟨hq, hinv⟩
  | step p mid ht _ ih =>
    rcases ht with ⟨c, hpc, -, hos⟩ | ⟨-, hst⟩
    · obtain ⟨⟨d, pc⟩, file⟩ := p
      dsimp only at hpc
      subst hpc
      exact eventually_trans _ _ _ _ (routine_run (H := ⟨prog, W⟩) R hos hinv) fun q hq => ih q hq.1 hq.2
    · rcases P.step1 hst with hm | ⟨dd, next, hf, hall⟩
      · exact ih _ hm hinv
      · refine .step p (fun q => mid q ∧ FileInv fs may q.file) ⟨dd, next, hf, ?_⟩ fun q hq => ih q hq.1 hq.2
        cases dd with
        | syscall => exact hall.elim
        | instr i => exact all_mono (fun s hs => ⟨hs, hinv⟩) _ hall
        | jcc cc rel => exact all_mono (fun s hs => ⟨hs, hinv⟩) _ hall

/-- **At `os_exit` the process is one instruction from its exit**: `movl $231, %eax`, and then it is at the
`syscall` with the number of `exit_group` in `rax` and its status in `rdi`. -/
theorem exit_run [H : Host] (R : Routines secs) {p : Proc} (hp : Exited p) :
    Eventually (procStep secs image fs) (fun q => Exits secs q p.m.data.regs.rdi.toNat ∧ q.file = p.file) p := by
  obtain ⟨⟨d, pc⟩, file⟩ := p
  have hpc : pc = entry .exit := hp
  subst hpc
  obtain ⟨a1, a2, hf1, hf2, -⟩ := R.at_ .exit
  refine .step _ (fun q => q = ⟨⟨{ d with regs := { d.regs with
      rax := UInt64.ofBitVec (((Int64.ofNat (sysNumber .exit)).toBitVec.truncate 32).zeroExtend 64) } }, a1⟩,
      file⟩) ⟨_, a1, hf1, (run_movEax _ _ _ _).mpr rfl⟩ ?_
  rintro _ rfl
  exact .done _ ⟨⟨⟨a2, hf2⟩, rax_number .exit, rfl⟩, rfl⟩

/-- **The process of a binary that begins with the start code ends at the `syscall` of `exit_group`**, with one
of the four answers or 125 as its status, and with 0 only if the FILE of the command line names bytes that
con-leche's pure checker accepts: when the program is placed over the code sections `secs`, the six routines are
their three instructions at the bytes, the checker's text sits in the program and meets its two statements, the
image of the text is the section `rd` in memory, and the process starts in the kernel's entry state with no file
open. -/
theorem process_run (rest : Program) [W : WellFormedLayout (ConLecheX86.Text.Start.code ++ rest)]
    (image : Nat → Prop) (fs : List UInt8 → ByteArray → Prop) {secs : List Section}
    (P : Placed L (ConLecheX86.Text.Start.code ++ rest) secs) (R : @Routines (host rest) secs)
    (E : @OsEntries (host rest)) {code ro : Program} {k0 k1 : Nat}
    (hcode : @Code (host rest) code k0) (hro : @Code (host rest) ro k1)
    (himage : ∀ x : Nat, @V2.CodeSet (host rest) code k0 x → image x)
    (hacc : Strong.AcceptStatementOf code ro) (htwo : Strong.TwoStepStatementOf code ro)
    (h64 : System.Platform.numBits = 64) (rd : Section) (hfit : rd.addr + rd.size < 2 ^ 64)
    (himg : @textImage (host rest) code ro k0 k1 = Loaded rd)
    (p : Proc) (args : List (List UInt8)) (hs : StartState rest image (sectionHeap rd) args p)
    (hfile : p.file = none) :
    Eventually (procStep secs image fs)
      (fun q => ∃ status, Exits secs q status ∧ (status < 4 ∨ status = 125) ∧
        (status = 0 → ∃ name b, fileArg (args.drop 1) = some name ∧ fs name b ∧ PureAcceptsOwnAnd b)) p := by
  have hI : (@textImage (host rest) code ro k0 k1).holds (sectionHeap rd) := by
    rw [himg]
    exact sectionHeap_holds rd hfit
  have hrun := start_ends rest image fs E hcode hro himage hacc htwo h64 (sectionHeap rd) hI p args hs
  have hinv : FileInv fs (fun path => fileArg (args.drop 1) = some path) p.file := by
    intro fd b e
    rw [hfile] at e
    exact nomatch e
  have hbytes := Placed.process P R hrun hinv
  refine eventually_trans _ _ _ _ hbytes fun q hq => ?_
  obtain ⟨⟨hex, hst, hok⟩, hfi⟩ := hq
  refine eventually_trans _ _ _ _ (exit_run (H := host rest) R hex) fun q' hq' => .done _ ?_
  obtain ⟨he, hf⟩ := hq'
  refine ⟨_, he, hst, fun h0 => ?_⟩
  obtain ⟨fd, b, hfb, hb⟩ := hok h0
  obtain ⟨name, hname, hfs⟩ := hfi fd b hfb
  exact ⟨name, b, hname, hfs, hb⟩

end Leap.Machine
