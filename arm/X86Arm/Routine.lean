import X86Arm.Fill

/-!
# The routines of the operating system and the first instructions

The program of the process calls the operating system through six routines, as the release's does (`checker/start/os.s`).
`routine c` is the one for `c`: it puts the arguments where AArch64 Linux wants them, executes `svc`, puts the registers
back and returns to the address at the stack pointer `x4`. `armStart` is what the kernel enters: it copies `sp` to `x4`
and jumps to the translated start code. `routine_run`, `exit_run` and `start_run` say what they do.
-/

namespace X86Arm

open Kraken (Directive Program Layout WellFormedLayout Sized Label Labels label! ZeroSizePrefix)
open ConLecheX86.Start (OsCall Input kernel kernel_mono RetAddr)

/-- `mov d, n` -/
def mov (d n : Kraken.AArch64.XReg) : M := .alu .orr .W64 d .XZR (.reg n)

/-- Before `svc`: the four registers that are needed again go to scratch registers, the arguments to their places. -/
def before (c : OsCall) : List M :=
  [mov .X22 .X4, mov .X23 .X3, mov .X24 .X5, mov .X25 .X8,
   mov .X0 .X7, mov .X1 .X6, mov .X3 .X10, mov .X4 .X8, mov .X5 .X9, .movz .X8 ((number c).setWidth 16) 0]

/-- After it: the four registers, and the return address from the stack. -/
def after : List M := [mov .X3 .X23, mov .X4 .X22, mov .X5 .X24, mov .X8 .X25, .pop .X30 .X4]

/-- **The routine for the call `c`.** -/
def routine (c : OsCall) : List ADir :=
  (before c).map (fun m => .instr m.arm) ++ svc :: (after.map (fun m => .instr m.arm) ++ [ins (.RET (xr _ .X30))])

/-- **What the kernel enters**: `add x4, sp, #0` and `b _start`. -/
def armStart : List ADir :=
  [ins (.ADD_e (spr _ .X4) (.low .SP _) (immOp 0 false)), ins (.B (.label "_start"))]

section
variable {q : AProg} [l : WellFormedLayout q] {image : Nat → Prop}

theorem run_proc {input : Option Input} {post : Proc → Prop} {m : Kraken.AArch64.MachineState}
    (h : Eventually (stepA (fun _ => True) (fun _ => True) (ExecIn q) q.toExecutable)
      (fun m => Eventually (procStep q image) post ⟨m, input⟩) m) :
    Eventually (procStep q image) post ⟨m, input⟩ := by
  induction h with
  | done _ h => exact h
  | step s mid h1 _ ih =>
    refine .step _ (fun p' => mid p'.m ∧ p'.input = input) (.inr ?_) fun p' hp' => ?_
    · exact allP_mono (fun _ h => h) (fun _ h => ⟨h, rfl⟩) h1
    · obtain ⟨m', i'⟩ := p'
      obtain ⟨h2, rfl⟩ := hp'
      exact ih _ h2

theorem mov_step (A : String → Int64) (Rd Wr : Nat → Prop) (d n : Kraken.AArch64.XReg) (a : AState) :
    (mov d n).Step A Rd Wr a (a.set d (a.reg n)) := by
  simp [mov, M.Step, M.exec, Alu.eval, AState.gw, AState.get]

theorem before_steps (A : String → Int64) (Rd Wr : Nat → Prop) (c : OsCall) (a : AState) :
    ∃ a', Steps A Rd Wr (before c) a a' ∧ a'.mem = a.mem ∧
      a'.reg .X0 = a.reg .X7 ∧ a'.reg .X1 = a.reg .X6 ∧ a'.reg .X2 = a.reg .X2 ∧ a'.reg .X3 = a.reg .X10 ∧
      a'.reg .X4 = a.reg .X8 ∧ a'.reg .X5 = a.reg .X9 ∧ a'.reg .X8 = number c ∧
      a'.reg .X22 = a.reg .X4 ∧ a'.reg .X23 = a.reg .X3 ∧ a'.reg .X24 = a.reg .X5 ∧ a'.reg .X25 = a.reg .X8 ∧
      ∀ r ∈ [Kraken.AArch64.XReg.X6, .X7, .X9, .X10, .X12, .X13, .X14, .X15], a'.reg r = a.reg r := by
  refine ⟨_, ⟨_, mov_step .., _, mov_step .., _, mov_step .., _, mov_step .., _, mov_step .., _, mov_step ..,
    _, mov_step .., _, mov_step .., _, mov_step .., _,
    (show M.Step A Rd Wr (.movz .X8 ((number c).setWidth 16) 0) _ _ from rfl), rfl⟩, ?_⟩
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, ?_⟩
  · cases c <;> rfl
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem after_steps (A : String → Int64) (a : AState) {v : Int} (hv : Mem.loadInt a.mem (a.reg .X22) 8 = some v) :
    ∃ a', Steps A (fun _ => True) (fun _ => True) after a a' ∧ a'.mem = a.mem ∧ a'.reg .X30 = .ofInt 64 v ∧
      a'.reg .X3 = a.reg .X23 ∧ a'.reg .X4 = a.reg .X22 + 8 ∧ a'.reg .X5 = a.reg .X24 ∧ a'.reg .X8 = a.reg .X25 ∧
      ∀ r ∈ [Kraken.AArch64.XReg.X0, .X2, .X6, .X7, .X9, .X10, .X12, .X13, .X14, .X15], a'.reg r = a.reg r := by
  refine ⟨_, ⟨_, mov_step .., _, mov_step .., _, mov_step .., _, mov_step .., _,
    (show M.Step A _ _ (.pop .X30 .X4) _ _ from ⟨by simp [BytesIn, SpanIn], v, hv, rfl⟩), rfl⟩, ?_⟩
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The routine up to its `svc`. -/
theorem before_run {c : OsCall} {i : Nat} (hq : ∀ j x, (routine c)[j]? = some x → q[i + j]? = some x) (t : AData)
    (input : Option Input) :
    ∃ t2 : AData, (abs t2).mem = t.dmem ∧ AtSvc q c ⟨⟨t2, q.toExecutable.addrOf (i + 10)⟩, input⟩
        (q.toExecutable.addrOf (i + 11)) ∧
      t2.regs.X0 = t.regs.X7 ∧ t2.regs.X1 = t.regs.X6 ∧ t2.regs.X2 = t.regs.X2 ∧ t2.regs.X3 = t.regs.X10 ∧
      t2.regs.X4 = t.regs.X8 ∧ t2.regs.X5 = t.regs.X9 ∧
      t2.regs.X22 = t.regs.X4 ∧ t2.regs.X23 = t.regs.X3 ∧ t2.regs.X24 = t.regs.X5 ∧ t2.regs.X25 = t.regs.X8 ∧
      (∀ r ∈ [Kraken.AArch64.XReg.X6, .X7, .X9, .X10, .X12, .X13, .X14, .X15], (abs t2).reg r = (abs t).reg r) ∧
      ∀ post, Eventually (procStep q image) post ⟨⟨t2, q.toExecutable.addrOf (i + 10)⟩, input⟩ →
        Eventually (procStep q image) post ⟨⟨t, q.toExecutable.addrOf i⟩, input⟩ := by
  obtain ⟨a, h1, h2, r0, r1, r2, r3, r4, r5, r8, s1, s2, s3, s4, h3⟩ :=
    before_steps (@Labels.label! q.toExecutable.labels) (fun _ => True) (fun _ => True) c (abs t)
  obtain ⟨t2, rfl, h4⟩ := run_steps (q := q) (i := i) (c := before c) (fun j m hj => hq j _ (by
    have hlt := (List.getElem?_eq_some_iff.mp hj).1
    rw [routine, List.getElem?_append_left (by simpa using hlt)]; simp [hj])) h1
  have f {x y : UInt64} (h : x.toBitVec = y.toBitVec) : x = y := UInt64.toBitVec_inj.mp h
  exact ⟨t2, h2, ⟨i + 10, hq 10 svc rfl, rfl, rfl, r8⟩, f r0, f r1, f r2, f r3, f r4, f r5, f s1, f s2, f s3, f s4, h3,
    fun post hp => run_proc (h4 _ (.done _ hp))⟩

/-- **A routine does what `blockCall` says in one step.** -/
theorem routine_run {c : OsCall} {i : Nat} (hq : ∀ j x, (routine c)[j]? = some x → q[i + j]? = some x) {t : AData}
    {input : Option Input} {post : Proc → Prop}
    (h : blockCall image c ⟨⟨t, q.toExecutable.addrOf i⟩, input⟩ post) :
    Eventually (procStep q image) post ⟨⟨t, q.toExecutable.addrOf i⟩, input⟩ := by
  obtain ⟨t2, h2, hs, r0, r1, r2, r3, r4, r5, s1, s2, s3, s4, h3, run⟩ := before_run (image := image) hq t input
  refine run _ (.step _ (Eventually (procStep q image) post) (.inl ⟨c, _, hs, ?_⟩) fun _ h => h)
  refine kernel_congr (t := view t) r0.symm r1.symm r2.symm r3.symm r5.symm h2.symm (kernel_mono ?_ h)
  rintro res mem input' ⟨ra, ⟨v, hv, rfl⟩, hp⟩ fl
  let t3 := answered t2 res mem fl
  have b4 : (abs t3).reg .X22 = (abs t).reg .X4 := congrArg UInt64.toBitVec s1
  obtain ⟨a, e1, m1, e, u1, u2, u3, u4, u5⟩ := after_steps (@Labels.label! q.toExecutable.labels) (abs t3) (v := v)
    (by rw [b4]; exact hv)
  obtain ⟨t4, rfl, r⟩ := run_steps (q := q) (i := i + 11) (c := after) (t := t3) (fun j m hj => by
      have hlt : j < 5 := (List.getElem?_eq_some_iff.mp hj).1
      rw [Nat.add_assoc]
      refine hq (11 + j) _ ?_
      match j, hlt, hj with
      | 0, _, hj | 1, _, hj | 2, _, hj | 3, _, hj | 4, _, hj => cases hj; rfl) e1
  refine run_proc (r _ (stepA_at (q := q) (hq 16 _ rfl) ⟨⟨_, _, hq 16 _ rfl, rfl⟩, .done _ (.done _ ?_)⟩))
  letI := q.toExecutable.labels
  have e2 : Int64.ofInt (t4.regs.getRegOrZr (xr .W64 .X30)).signed = .ofBitVec (.ofInt 64 v) := by
    rw [← e, BitVec.signed, show t4.regs.getRegOrZr (xr .W64 .X30) = (abs t4).reg .X30 from
      (getZr t4 .W64 (.reg .X30)).trans (gw64 ..)]
    exact ofInt_signed ((abs t4).reg .X30)
  show post ⟨⟨t4, Int64.ofInt (t4.regs.getRegOrZr (xr .W64 .X30)).signed⟩, input'⟩
  rw [e2]
  refine hp t4 m1 fun r h1 h2 => ?_
  have g {x : Kraken.AArch64.XReg} (hx) := h3 x hx
  cases r with
  | rax => exact u5 .X0 (by simp)
  | rcx => exact absurd rfl h1
  | r11 => exact absurd rfl h2
  | rdx => exact (u5 .X2 (by simp)).trans (congrArg UInt64.toBitVec r2)
  | rbx => exact u1.trans (congrArg UInt64.toBitVec s2)
  | rsp => exact u2.trans (by rw [b4]; rfl)
  | rbp => exact u3.trans (congrArg UInt64.toBitVec s3)
  | r8 => exact u4.trans (congrArg UInt64.toBitVec s4)
  | rsi => exact (u5 .X6 (by simp)).trans (g (x := .X6) (by simp))
  | rdi => exact (u5 .X7 (by simp)).trans (g (x := .X7) (by simp))
  | r9 => exact (u5 .X9 (by simp)).trans (g (x := .X9) (by simp))
  | r10 => exact (u5 .X10 (by simp)).trans (g (x := .X10) (by simp))
  | r12 => exact (u5 .X12 (by simp)).trans (g (x := .X12) (by simp))
  | r13 => exact (u5 .X13 (by simp)).trans (g (x := .X13) (by simp))
  | r14 => exact (u5 .X14 (by simp)).trans (g (x := .X14) (by simp))
  | r15 => exact (u5 .X15 (by simp)).trans (g (x := .X15) (by simp))

/-- **The routine of `exit`** comes to its `svc` with the status, which was in `x7`, in `x0`. -/
theorem exit_run {i : Nat} (hq : ∀ j x, (routine .exit)[j]? = some x → q[i + j]? = some x) (t : AData)
    (input : Option Input) :
    Eventually (procStep q image) (fun p => AtExit q p ∧ p.m.data.regs.X0 = t.regs.X7 ∧ p.input = input)
      ⟨⟨t, q.toExecutable.addrOf i⟩, input⟩ := by
  obtain ⟨t2, _, hs, r0, _, _, _, _, _, _, _, _, _, _, run⟩ := before_run (image := image) hq t input
  exact run _ (.done _ ⟨⟨_, hs⟩, r0, rfl⟩)

/-- **The first two instructions.** -/
theorem start_run {i : Nat} (hq : ∀ j x, armStart[j]? = some x → q[i + j]? = some x) (t : AData)
    (input : Option Input) {post : Proc → Prop}
    (h : Eventually (procStep q image) post
      ⟨⟨{ t with regs := { t.regs with X4 := t.regs.SP } }, @Labels.label! q.toExecutable.labels "_start"⟩, input⟩) :
    Eventually (procStep q image) post ⟨⟨t, q.toExecutable.addrOf i⟩, input⟩ := by
  refine run_proc (stepA_at (hq 0 _ rfl) ⟨⟨_, _, hq 0 _ rfl, rfl⟩, stepA_at (hq 1 _ rfl) ⟨⟨_, _, hq 1 _ rfl, rfl⟩, ?_⟩⟩)
  refine .done _ ?_
  have e : (⟨{ t with regs := t.regs.setRegOrSp (spr .W64 .X4) (t.regs.getRegOrSp (.low .SP .W64) + 0#64) },
      @Labels.label! q.toExecutable.labels "_start"⟩ : Kraken.AArch64.MachineState) =
      ⟨{ t with regs := { t.regs with X4 := t.regs.SP } }, @Labels.label! q.toExecutable.labels "_start"⟩ := by
    simp [Kraken.AArch64.Reg64s.setRegOrSp, Kraken.AArch64.Reg64s.getRegOrSp, Kraken.AArch64.RegOrSp.base,
      Kraken.AArch64.Reg64s.setRegOrSp64, Kraken.AArch64.Reg64s.getRegOrSp64, Kraken.AArch64.Reg64s.setXReg]
  exact e ▸ h

end

end X86Arm
