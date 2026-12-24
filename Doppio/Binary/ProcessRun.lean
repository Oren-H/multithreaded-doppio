module

public import Doppio.Binary.Process
public import Doppio.Bytes.PlaceRun
public import Doppio.Bytes.PlaceImage
public import Doppio.Start.Step

open Kraken.X64

/-!
# A run of the process of Kraken's program is a run of the process of the bytes

`Doppio/Start/Os.lean` states the process of a Kraken program (`sysStep`): Kraken's step of the program, and at the
address of a routine of `os.s` the whole routine as one step (`osCall`). `Doppio/Binary/Process.lean` states the
process of the bytes (`procStep`): the instruction the machine fetches, and at a `syscall` the kernel's part
alone. This file proves that a run of the first is a run of the second, when the program is placed over the code
sections (`Placed`) and each routine is, at the bytes, the three instructions

    movl $N, %eax        N the number of the system call
    syscall
    retq

(`Routines`). The routine's first instruction leaves the registers the kernel reads as they were; the kernel's
part is the same contract; the `retq` reads the return address in the memory the kernel left and gives the state
that `osCall` gives.

`exit_run` is the end of the run: at `os_exit` the process is one instruction from the `syscall` of `exit_group`.

Nothing here is trusted.
-/

public section

namespace Doppio.Machine

open Kraken (Labels WellFormedLayout)
open Doppio.Bytes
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
  | nonmem_rmw _ _ _ _ _ _ => exact id
  | undefined cont ih => exact fun hh v => ih v (hh v)
  | require_read_access r cont ih => exact ih ()
  | require_write_access r cont ih => exact ih ()
  | require_exec_access p cont ih => exact ih ()

/-- The kernel's part with a weaker conclusion. -/
theorem kernel_mono {image : Nat → Prop} {c : OsCall} {t : MachineData} {input : Option Input}
    {k k' : BitVec 64 → DataMem → Option Input → Prop} (hk : ∀ res mem f, k res mem f → k' res mem f)
    (h : kernel image c t input k) : kernel image c t input k' := by
  cases c with
  | openat =>
    obtain ⟨h0, h1, h2, name, hp, h3, h4⟩ := h
    exact ⟨h0, h1, h2, name, hp, fun res hr => hk _ _ _ (h3 res hr), fun fd hr => hk _ _ _ (h4 fd hr)⟩
  | read =>
    obtain ⟨f, h1, h2, h3, h4, h5⟩ := h
    exact ⟨f, h1, h2, h3, h4, fun mem hm => ⟨fun res hr => hk _ _ _ ((h5 mem hm).1 res hr),
      fun bs hb hat => hk _ _ _ ((h5 mem hm).2 bs hb hat)⟩⟩
  | mmap =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨h1, h2, h3, h4, fun res hr => hk _ _ _ (h5 res hr), fun p hp => hk _ _ _ (h6 p hp)⟩
  | madvise =>
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨h1, fun res => hk _ _ _ (h2 res)⟩
    · exact .inr ⟨h1, fun res mem hm => hk _ _ _ (h2 res mem hm)⟩
  | write => exact fun res => hk _ _ _ (h res)
  | exit => exact h.elim

/-- The kernel's part does not read `rax`. -/
theorem kernel_rax {image : Nat → Prop} {c : OsCall} {t : MachineData} {input : Option Input}
    {k : BitVec 64 → DataMem → Option Input → Prop} (v : UInt64) (h : kernel image c t input k) :
    kernel image c { t with regs := { t.regs with rax := v } } input k := by
  cases c <;> exact h

/-- **The routines of the system calls at the bytes**: at the address of each routine the code sections hold
`movl $N, %eax` with the number of its call, then `syscall`, and then, but for `os_exit`, `retq`. -/
structure Routines [Host] (secs : List Section) : Prop where
  at_ : ∀ c : OsCall, ∃ a1 a2, Fetch secs (entry c) (movEax (Int64.ofNat (sysNumber c))) a1 ∧
    Fetch secs a1 .syscall a2 ∧ (c ≠ .exit → ∃ a3, Fetch secs a2 retq a3)

/-- The number `movl $N, %eax` leaves in `rax` is the number of the call. -/
theorem rax_number (c : OsCall) :
    (UInt64.ofBitVec (((Int64.ofNat (sysNumber c)).toBitVec.truncate 32).zeroExtend 64)).toNat = sysNumber c := by
  cases c <;> decide

variable {L : Labels} {secs : List Section} {image : Nat → Prop}

section
variable [H : Host]

/-- **A call of a routine is three steps of the bytes.** -/
theorem routine_run (R : Routines secs) {c : OsCall} {d : MachineData} {input : Option Input} {post : Proc → Prop}
    (h : osCall image c ⟨⟨d, entry c⟩, input⟩ post) :
    Eventually (procStep secs image) post ⟨⟨d, entry c⟩, input⟩ := by
  obtain ⟨a1, a2, hf1, hf2, hf3⟩ := R.at_ c
  have hne : c ≠ .exit := fun e => by subst e; exact h
  obtain ⟨a3, hf3⟩ := hf3 hne
  -- `movl $N, %eax`
  refine .step _ (fun q => q = ⟨⟨{ d with regs := { d.regs with
      rax := UInt64.ofBitVec (((Int64.ofNat (sysNumber c)).toBitVec.truncate 32).zeroExtend 64) } }, a1⟩, input⟩)
    ⟨_, a1, hf1, (run_movEax _ _ _ _).mpr rfl⟩ ?_
  rintro _ rfl
  -- `syscall`
  refine .step _ (Eventually (procStep secs image) post) ⟨.syscall, a2, hf2, c, rax_number c, ?_⟩ fun _ hq => hq
  have h' : kernel image c d input fun res mem f => ∃ ra : Int64, RetAddr { d with dmem := mem } ra ∧
      ∀ (rcx r11 : UInt64) (fl : StatusFlags) (z : RegZmms), post ⟨⟨back d res mem rcx r11 fl z, ra⟩, f⟩ := h
  refine kernel_mono (fun res mem f hk rcx r11 fl z => ?_) (kernel_rax _ h')
  obtain ⟨ra, hra, hpost⟩ := hk
  -- `retq`
  refine .step _ (fun q => q = ⟨⟨back d res mem rcx r11 fl z, ra⟩, f⟩) ⟨retq, a3, hf3, ?_⟩ ?_
  · show Kraken.Effects.All _ (run retq _ a3)
    exact (run_retq ⟨afterCall _ res mem rcx r11 fl z, a2⟩ a3 _ ra hra).mpr rfl
  · rintro _ rfl
    exact .done _ (hpost rcx r11 fl z)

end

/-- **A run of the process of Kraken's program is a run of the process of the bytes.** -/
theorem Placed.process {prog : Program} [W : WellFormedLayout prog] (P : Placed L prog secs)
    (R : @Routines ⟨prog, W⟩ secs) {Q : Proc → Prop} {p : Proc}
    (h : Eventually (@sysStep ⟨prog, W⟩ image) Q p) : Eventually (procStep secs image) Q p := by
  induction h with
  | done p hq => exact .done p hq
  | step p mid ht _ ih =>
    rcases ht with ⟨c, hpc, -, hos⟩ | ⟨-, hst⟩
    · obtain ⟨⟨d, pc⟩, input⟩ := p
      dsimp only at hpc
      subst hpc
      exact eventually_trans _ _ _ _ (routine_run (H := ⟨prog, W⟩) R hos) ih
    · rcases P.step1 hst with hm | ⟨dd, next, hf, hall⟩
      · exact ih _ hm
      · refine .step p mid ⟨dd, next, hf, ?_⟩ ih
        cases dd with
        | syscall => exact hall.elim
        | instr i => exact hall
        | jcc cc rel => exact hall

/-- **At `os_exit` the process is one instruction from its exit**: `movl $231, %eax`, and then it is at the
`syscall` with the number of `exit_group` in `rax` and its status in `rdi`. -/
theorem exit_run [H : Host] (R : Routines secs) {p : Proc} (hp : Exited p) :
    Eventually (procStep secs image) (fun q => Exits secs q p.m.data.regs.rdi.toNat ∧ q.input = p.input) p := by
  obtain ⟨⟨d, pc⟩, input⟩ := p
  have hpc : pc = entry .exit := hp
  subst hpc
  obtain ⟨a1, a2, hf1, hf2, -⟩ := R.at_ .exit
  refine .step _ (fun q => q = ⟨⟨{ d with regs := { d.regs with
      rax := UInt64.ofBitVec (((Int64.ofNat (sysNumber .exit)).toBitVec.truncate 32).zeroExtend 64) } }, a1⟩,
      input⟩) ⟨_, a1, hf1, (run_movEax _ _ _ _).mpr rfl⟩ ?_
  rintro _ rfl
  exact .done _ ⟨⟨⟨a2, hf2⟩, rax_number .exit, rfl⟩, rfl⟩

end Doppio.Machine
