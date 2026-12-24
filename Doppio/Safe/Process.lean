module

public import Doppio.Safe.Step
public import Doppio.Binary.ProcessRun
public import Doppio.Headline.Bridge
public import Doppio.Headline.Safety

open Kraken.X64

@[expose] public section

namespace Doppio.Machine

open Kraken (Labels WellFormedLayout)
open Doppio.Bytes
open ConLecheX86.Check
open ConLecheX86.Start
open ConLecheX86.Start.Safe (touch touch_rax osCallS sysStepS stepS AllS allS_iff allS_require_read)
open Doppio (BlockIn)

/-- **One checked step of the process that runs the bytes of `secs`.** -/
def procStepS (secs : List Section) (image Ow Ar Rd Wr : Nat → Prop) (p : Proc) (post : Proc → Prop) : Prop :=
  ∃ d next, Fetch secs p.m.pc d next ∧
    match d with
    | .syscall =>
      (∀ c : OsCall, p.m.data.regs.rax.toNat = sysNumber c → touch image Ow Ar c p.m.data) ∧
        sysCall image p next post
    | d => V2.AllP Rd Wr (fun _ => True) (fun m => post ⟨m, p.input⟩) (run d p.m next)

variable {secs : List Section} {image Ow Ar Rd Wr : Nat → Prop}

/-- `movl $n, %eax` makes no access. -/
theorem run_movEaxS (n : Int64) (s : MachineState) (next : Int64) (post : MachineState → Prop)
    (h : post ⟨{ s.data with regs := { s.data.regs with
        rax := UInt64.ofBitVec ((n.toBitVec.truncate 32).zeroExtend 64) } }, next⟩) :
    V2.AllP Rd Wr (fun _ => True) post (run (movEax n) s next) :=
  ⟨trivial, h⟩

/-- `retq` reads the return address in the 8 bytes at `rsp`. -/
theorem run_retqS (s : MachineState) (next : Int64) (post : MachineState → Prop) (ra : Int64)
    (h : RetAddr s.data ra) (hr : BlockIn Rd s.data.regs.rsp.toBitVec 8)
    (hp : post ⟨{ s.data with regs := { s.data.regs with
        rsp := UInt64.ofBitVec (s.data.regs.rsp.toBitVec + 8#64) } }, ra⟩) :
    V2.AllP Rd Wr (fun _ => True) post (run retq s next) := by
  obtain ⟨v, hv, rfl⟩ := h
  have hv' : Mem.loadInt s.data.dmem (s.data.regs.get64 Reg64.rsp) Width.W64.bytes = some v := hv
  rw [← allS_iff]
  unfold run
  simp only [Decoded.interp, Instr.interp, Operation.interp, MachineData.load]
  show AllS Rd Wr post (Kraken.require_access require_read_access _ (UInt64.ofNat 8) _)
  have hr' : BlockIn Rd (s.data.regs.get64 Reg64.rsp) 8 := hr
  rw [allS_require_read (by decide) hr']
  simp only [hv']
  exact hp

/-- The number of a call is the number of one call only. -/
theorem sysNumber_inj {c c' : OsCall} (h : sysNumber c = sysNumber c') : c = c' := by
  cases c <;> cases c' <;> first | rfl | exact absurd h (by decide)

section
variable [H : Host]

/-- **A checked call of a routine is three checked steps of the bytes.** -/
theorem routine_runS (R : Routines secs) {c : OsCall} {d : MachineData} {input : Option Input} {post : Proc → Prop}
    (h : osCallS image Ow Ar Rd c ⟨⟨d, entry c⟩, input⟩ post) :
    Eventually (procStepS secs image Ow Ar Rd Wr) post ⟨⟨d, entry c⟩, input⟩ := by
  obtain ⟨ht, hr, h⟩ := h
  obtain ⟨a1, a2, hf1, hf2, hf3⟩ := R.at_ c
  have hne : c ≠ .exit := fun e => by subst e; exact h
  obtain ⟨a3, hf3⟩ := hf3 hne
  refine .step _ (fun q => q = ⟨⟨{ d with regs := { d.regs with
      rax := UInt64.ofBitVec (((Int64.ofNat (sysNumber c)).toBitVec.truncate 32).zeroExtend 64) } }, a1⟩, input⟩)
    ⟨_, a1, hf1, run_movEaxS _ _ _ _ rfl⟩ ?_
  rintro _ rfl
  refine .step _ (Eventually (procStepS secs image Ow Ar Rd Wr) post)
    ⟨.syscall, a2, hf2, fun c' hc' => ?_, c, rax_number c, ?_⟩ fun _ hq => hq
  · obtain rfl : c = c' := sysNumber_inj ((rax_number c).symm.trans hc')
    exact touch_rax _ ht
  have h' : kernel image c d input fun res mem f => ∃ ra : Int64, RetAddr { d with dmem := mem } ra ∧
      ∀ (rcx r11 : UInt64) (fl : StatusFlags) (z : RegZmms), post ⟨⟨back d res mem rcx r11 fl z, ra⟩, f⟩ := h
  refine kernel_mono (fun res mem f hk rcx r11 fl z => ?_) (kernel_rax _ h')
  obtain ⟨ra, hra, hpost⟩ := hk
  refine .step _ (fun q => q = ⟨⟨back d res mem rcx r11 fl z, ra⟩, f⟩) ⟨retq, a3, hf3, ?_⟩ ?_
  · show V2.AllP Rd Wr (fun _ => True) _ (run retq _ a3)
    exact run_retqS ⟨afterCall _ res mem rcx r11 fl z, a2⟩ a3 _ ra hra hr rfl
  · rintro _ rfl
    exact .done _ (hpost rcx r11 fl z)

end

/-- **A run of the checked process of Kraken's program is a run of the checked process of the bytes.** -/
theorem Placed.processS {L : Labels} {prog : Program} [W : WellFormedLayout prog] (P : Placed L prog secs)
    (R : @Routines ⟨prog, W⟩ secs) {Q : Proc → Prop} {p : Proc}
    (h : Eventually (@sysStepS ⟨prog, W⟩ image Ow Ar Rd Wr) Q p) :
    Eventually (procStepS secs image Ow Ar Rd Wr) Q p := by
  induction h with
  | done p hq => exact .done p hq
  | step p mid ht _ ih =>
    rcases ht with ⟨c, hpc, -, hos⟩ | ⟨-, hst⟩
    · obtain ⟨⟨d, pc⟩, input⟩ := p
      dsimp only at hpc
      subst hpc
      exact eventually_trans _ _ _ _ (routine_runS (H := ⟨prog, W⟩) R hos) ih
    · have hst' : V2.AllP Rd Wr (fun _ => True) (fun m' => mid ⟨m', p.input⟩)
          (Executable.step prog.toExecutable p.m .done) := (allS_iff _).mp hst
      rcases P.step_cases p.m with ⟨dd, next, hf, e⟩ | e | ⟨msg, e⟩
      · rw [e] at hst'
        refine .step p mid ⟨dd, next, hf, ?_⟩ ih
        cases dd with
        | syscall => exact hst'.elim
        | instr i => exact hst'
        | jcc cc rel => exact hst'
      · rw [e] at hst'
        exact ih _ hst'
      · rw [e] at hst'
        exact hst'.elim

/-- **At `os_exit` the process is one checked step from its exit.** -/
theorem exit_runS [H : Host] (R : Routines secs) {p : Proc} (hp : Exited p) :
    Eventually (procStepS secs image Ow Ar Rd Wr)
      (fun q => Exits secs q p.m.data.regs.rdi.toNat ∧ q.input = p.input) p := by
  obtain ⟨⟨d, pc⟩, input⟩ := p
  have hpc : pc = entry .exit := hp
  subst hpc
  obtain ⟨a1, a2, hf1, hf2, -⟩ := R.at_ .exit
  refine .step _ (fun q => q = ⟨⟨{ d with regs := { d.regs with
      rax := UInt64.ofBitVec (((Int64.ofNat (sysNumber .exit)).toBitVec.truncate 32).zeroExtend 64) } }, a1⟩,
      input⟩) ⟨_, a1, hf1, run_movEaxS _ _ _ _ rfl⟩ ?_
  rintro _ rfl
  exact .done _ ⟨⟨⟨a2, hf2⟩, rax_number .exit, rfl⟩, rfl⟩

end Doppio.Machine

namespace Doppio

open Doppio.Bytes
open ConLecheX86.Start (OsCall Proc kernel)
open ConLecheX86.Start.Safe (touch)
open ConLecheX86.Check

/-- What the kernel touches in the statement is `touch` at the statement's sets. -/
theorem touch_eq (f : File) (args : List (List UInt8)) (p0 : Proc) (c : OsCall) (t : MachineData) :
    touch f.image (Own p0) (ArgByte args p0) c t = kernelTouch f args p0 c t := by
  cases c <;> rfl

section

variable {f : File} (hp : f.code.Pairwise fun g h => g.addr + g.filesz ≤ h.addr)
  (hfit : ∀ g ∈ f.code, g.addr + g.filesz < 2 ^ 64)
include hp hfit

/-- **A checked step of the process over the sections, at the sets of the statement, is a step of the
statement.** -/
theorem stepSafe_of_procStepS {args : List (List UInt8)} {p0 p : Proc} {post : Proc → Prop}
    (h : Machine.procStepS f.sections f.image (Own p0) (ArgByte args p0) (Readable f args p0) (Writable p0) p post) :
    stepSafe f args p0 p post := by
  obtain ⟨d, next, hf, h⟩ := h
  unfold stepSafe
  rw [fetch_of_machine hp hfit hf]
  cases d with
  | syscall =>
    obtain ⟨ht, c, hc, hk⟩ := h
    exact ⟨fun c' hc' => (touch_eq f args p0 c' p.m.data) ▸ ht c' (hc'.trans (sysNumber_eq c').symm),
      c, hc.trans (sysNumber_eq c), hk⟩
  | instr i => exact h
  | jcc cc rel =>
    show post ⟨⟨p.m.data, if cc.interp p.m.data.status = true then next + rel else next⟩, p.input⟩
    have h' : V2.AllP (Readable f args p0) (Writable p0) (fun _ => True) (fun m => post ⟨m, p.input⟩)
        (if cc.interp p.m.data.status = true then .done ⟨p.m.data, next + rel⟩ else .done ⟨p.m.data, next⟩) := h.2
    split at h' <;> rename_i hc
    · rw [ite_eq_left hc]; exact h'
    · rw [ite_eq_right hc]; exact h'

/-- **A run of the checked process over the sections is a run of the statement's step.** -/
theorem eventually_of_procStepS {args : List (List UInt8)} {p0 p : Proc} {Q : Proc → Prop}
    (h : Eventually
      (Machine.procStepS f.sections f.image (Own p0) (ArgByte args p0) (Readable f args p0) (Writable p0)) Q p) :
    Eventually (stepSafe f args p0) Q p := by
  induction h with
  | done p hq => exact .done p hq
  | step p mid hs _ ih => exact .step p mid (stepSafe_of_procStepS hp hfit hs) ih

end

end Doppio
