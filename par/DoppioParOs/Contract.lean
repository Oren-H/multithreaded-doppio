import Doppio.Headline.Statement
import Doppio.Headline.Progress

open Kraken.X64

/-!
# A process that forks: the contract of `clone`, `wait4` and `prctl` (DRAFT)

**Status: a draft whose review is still open. The contract is taken for granted, not proved.** No theorem
here is about the program `checker/par/bin/doppio-par`. Lean has checked the definitions and the small theorems about the
contract itself. `SoundnessPar` is the statement about the bytes of the program; it is a definition here, and
`Doppio.Par.doppio_par_sound` (`par/DoppioParTheorem/Headline.lean`) proves it of `doppio-par`.

The model has two levels.

* **A child** is a single process, as in `Doppio/Headline/Process.lean`: `childStep` is the `step` of that file and the
  one call that only children make, `prctl`. It never forks and never waits.
* **The parent** has, besides its own state, the list of the children that it has not waited for (`Kid`): the pid that
  `clone` answered, and the state in which the child started. `parStep` is `step` and the two calls `clone` and `wait4`.
  The parent's steps say nothing about how far a child is: a child shares no memory with the parent and gets nothing
  from it, so the only thing that matters is how it ends, and only `wait4` tells that.

**How `wait4` speaks of a child's run.** The status that it reports of a child that ended by itself is an `s` such that
`Q s` holds for every property `Q` of numbers for which every run of the child comes to an exit with a status that has
`Q` (`ReportedStatus`). In other words: what is proved of all runs of the child is true of the status. `Q` speaks of
the NUMBER only. With a `Q` of whole states the clause would say that there is a state that every such `Q` holds of,
also one like "`rcx` is 5 after this call" when no run can be excluded: Linux keeps no such promise, and a contract
that promises too much proves anything. `reportedStatus_exists` shows that this one leaves at least one status.

**What the contract admits**, so that the program has to deal with it: `clone` fails; `wait4` fails or answers
anything else than the pid, with any status word written; the child is ended by a signal at any time; `prctl` answers
anything.

**What is taken as true of Linux here, besides `Doppio/Start/Os.lean`**, and cannot be proved:

* `clone` with the flags 0 and the stack 0 makes a process whose registers, memory and open files are a copy of the
  parent's; nobody else writes to the memory of either afterwards. Its answer is the pid in the parent and 0 in the
  child. The pid is a positive number below 2^31 that no child still to be waited for has.
* `wait4` with that pid, the option `__WALL` and no `rusage` answers that pid only after this child has ended, and then
  the status word is `256 * s` when the child ended by `exit_group(s)`, and has a low byte that is not 0 when a signal
  ended it.
-/

namespace Doppio.Par

open ConLecheX86.Start (OsCall Proc Mapped ChangedIn HasAt workGib)

/-! ## The three calls -/

/-- The numbers of the three calls in Linux on x86-64. -/
def cloneNumber : Nat := 56
def wait4Number : Nat := 61
def prctlNumber : Nat := 157

/-- **The process after a `syscall`**: the answer in `rax`; `rcx`, `r11`, the status flags and the vector registers
hold what is given here; every other register is as it was. The same as in `Doppio.syscall`. -/
def after (p : Proc) (next : Int64) (answer : BitVec 64) (memory : DataMem)
    (rcx r11 : UInt64) (flags : StatusFlags) (vectors : RegZmms) : Proc :=
  ⟨⟨{ regs := { p.m.data.regs with rax := UInt64.ofBitVec answer, rcx := rcx, r11 := r11 },
      zmms := vectors, status := flags, df := p.m.data.df, dmem := memory }, next⟩, p.input⟩

/-- The process is at a `syscall` with this number in `rax`, and `next` is the address after it. -/
def At (f : File) (p : Proc) (number : Nat) (next : Int64) : Prop :=
  f.fetch p.m.pc = some (.syscall, next) ∧ p.m.data.regs.rax.toNat = number

/-! ## A child -/

/-- **`prctl(1, 9)`**: Linux is to kill the process when its parent ends. Any answer, and nothing changes. -/
def prctl (f : File) (p : Proc) (post : Proc → Prop) : Prop :=
  ∃ next, At f p prctlNumber next ∧
    p.m.data.regs.rdi.toBitVec = 1#64 ∧ p.m.data.regs.rsi.toBitVec = 9#64 ∧
    ∀ (answer : BitVec 64) (rcx r11 : UInt64) (flags : StatusFlags) (vectors : RegZmms),
      post (after p next answer p.m.data.dmem rcx r11 flags vectors)

/-- **One step of a child**: a step of a single process, or `prctl`. -/
def childStep (f : File) (p : Proc) (post : Proc → Prop) : Prop :=
  step f p post ∨ prctl f p post

/-- **Every run of the process `p` comes to an exit, with a status that has the property `Q`.** -/
def EndsWith (f : File) (p : Proc) (Q : Nat → Prop) : Prop :=
  Eventually (childStep f) (fun q => ∃ s, Exits f q s ∧ Q s) p

/-- **What `wait4` may report of a child that started in the state `p` and ended by itself**: a status with every
property that is proved of all its runs. -/
def ReportedStatus (f : File) (p : Proc) (s : Nat) : Prop :=
  s < 256 ∧ ∀ Q : Nat → Prop, EndsWith f p Q → Q s

/-! ## The parent -/

/-- **A child that the parent has not waited for**: its pid, and the state in which it started. -/
structure Kid where
  pid : BitVec 64
  start : Proc

/-- **The state of the parent**: its own process, and its children. -/
structure Par where
  p : Proc
  kids : List Kid

/-- **`clone(0, 0)`**: it fails, and nothing changes; or it answers a new pid, and there is one more child, which goes
on from the same place with the answer 0. The registers that a system call may change are changed in each of the two on
its own. -/
def clone (f : File) (s : Par) (post : Par → Prop) : Prop :=
  ∃ next, At f s.p cloneNumber next ∧
    s.p.m.data.regs.rdi.toBitVec = 0#64 ∧ s.p.m.data.regs.rsi.toBitVec = 0#64 ∧
    ∀ (rcx r11 : UInt64) (flags : StatusFlags) (vectors : RegZmms),
      (∀ res : BitVec 64, res.msb = true →
        post ⟨after s.p next res s.p.m.data.dmem rcx r11 flags vectors, s.kids⟩) ∧
      (∀ pid : BitVec 64, 0 < pid.toNat → pid.toNat < 2 ^ 31 → (∀ k ∈ s.kids, k.pid ≠ pid) →
        ∀ (rcx' r11' : UInt64) (flags' : StatusFlags) (vectors' : RegZmms),
          post ⟨after s.p next pid s.p.m.data.dmem rcx r11 flags vectors,
            ⟨pid, after s.p next 0#64 s.p.m.data.dmem rcx' r11' flags' vectors'⟩ :: s.kids⟩)

/-- **`wait4(pid, status, __WALL, 0)`** for a child of the list; the four bytes at `status` are mapped.

* Any other answer than the pid: the four bytes may hold anything afterwards.
* The pid: the child is gone from the list, and the four bytes hold the status word, which is `256 * s` for a
  `ReportedStatus` `s`, or, after a signal, a number whose low byte is not 0. -/
def wait4 (f : File) (s : Par) (post : Par → Prop) : Prop :=
  ∃ next, At f s.p wait4Number next ∧
    s.p.m.data.regs.rdx.toBitVec = 0x40000000#64 ∧ s.p.m.data.regs.r10.toBitVec = 0#64 ∧
    Mapped s.p.m.data.dmem s.p.m.data.regs.rsi.toBitVec 4 ∧
    ∃ (before : List Kid) (k : Kid) (rest : List Kid), s.kids = before ++ k :: rest ∧
      k.pid = s.p.m.data.regs.rdi.toBitVec ∧
      ∀ (memory : DataMem) (rcx r11 : UInt64) (flags : StatusFlags) (vectors : RegZmms),
        ChangedIn s.p.m.data.dmem s.p.m.data.regs.rsi.toBitVec 4 memory →
          (∀ res : BitVec 64, res ≠ k.pid → post ⟨after s.p next res memory rcx r11 flags vectors, s.kids⟩) ∧
          (∀ word : Nat, word < 2 ^ 32 →
            HasAt memory s.p.m.data.regs.rsi.toBitVec
              ((List.range 4).map fun i => UInt8.ofNat (word / 256 ^ i % 256)) →
            (∃ st, ReportedStatus f k.start st ∧ word = 256 * st) ∨ word % 256 ≠ 0 →
            post ⟨after s.p next k.pid memory rcx r11 flags vectors, before ++ rest⟩)

/-- **One step of the parent**: a step of a single process, `clone` or `wait4`. -/
def parStep (f : File) (s : Par) (post : Par → Prop) : Prop :=
  step f s.p (fun q => post ⟨q, s.kids⟩) ∨ clone f s post ∨ wait4 f s post

/-! ## The contract does not promise too much

Each clause leaves an outcome, and `wait4` has a status to report. -/

/-- One and the same state is an outcome of an instruction, whatever is asked of its outcomes. -/
theorem all_outcome (m₀ : MachineState) : ∀ e : Effects, ∃ m, ∀ post : MachineState → Prop, e.All post → post m
  | .done a => ⟨a, fun _ h => h⟩
  | .unimplemented _ => ⟨m₀, fun _ h => h.elim⟩
  | .gp_unaligned .. => ⟨m₀, fun _ h => h.elim⟩
  | .divide_error => ⟨m₀, fun _ h => h.elim⟩
  | .unaligned_sp .. => ⟨m₀, fun _ h => h.elim⟩
  | .nonmem_load .. => ⟨m₀, fun _ h => h.elim⟩
  | .nonmem_store .. => ⟨m₀, fun _ h => h.elim⟩
  | .nonmem_rmw .. => ⟨m₀, fun _ h => h.elim⟩
  | @Kraken.Effects.undefined _ _ i cont =>
    let ⟨m, hm⟩ := all_outcome m₀ (cont (i.from_hash 0))
    ⟨m, fun post h => hm post (h _)⟩
  | .require_read_access _ cont =>
    let ⟨m, hm⟩ := all_outcome m₀ (cont ())
    ⟨m, fun post h => hm post h⟩
  | .require_write_access _ cont =>
    let ⟨m, hm⟩ := all_outcome m₀ (cont ())
    ⟨m, fun post h => hm post h⟩
  | .require_exec_access _ cont =>
    let ⟨m, hm⟩ := all_outcome m₀ (cont ())
    ⟨m, fun post h => hm post h⟩

/-- The same for a call of the first six. -/
theorem kernel_outcome (image : Nat → Prop) (c : OsCall) (t : MachineData) (input : Option ConLecheX86.Start.Input) :
    ∃ res mem i, ∀ k, ConLecheX86.Start.kernel image c t input k → k res mem i := by
  have hneg : (BitVec.ofInt 64 (-1)).msb = true := by decide
  cases c with
  | openat => exact ⟨_, _, _, fun k ⟨_, _, _, _, _, h, _⟩ => h _ hneg⟩
  | read => exact ⟨_, _, _, fun k ⟨_, _, _, _, _, h⟩ => (h _ (ConLecheX86.Start.ChangedIn.refl _ _ _)).1 _ hneg⟩
  | mmap => exact ⟨_, _, _, fun k ⟨_, _, _, _, h, _⟩ => h (BitVec.ofInt 64 (-1)) (by decide)⟩
  | madvise =>
    refine ⟨0, t.dmem, input, fun k h => ?_⟩
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · exact h _
    · exact h _ _ (ConLecheX86.Start.ChangedIn.refl _ _ _)
  | write => exact ⟨0, _, _, fun k h => h _⟩
  | exit => exact ⟨0, t.dmem, input, fun k h => h.elim⟩

/-- A number in `rax` is the number of at most one of the first six calls. -/
theorem sysNumber_inj {a b : OsCall} (h : sysNumber a = sysNumber b) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [sysNumber] at h)

/-- **One and the same state is an outcome of a child's step**, whatever is asked of its outcomes. -/
theorem childStep_outcome (f : File) (p : Proc) :
    ∃ q, ∀ post : Proc → Prop, childStep f p post → post q := by
  cases hf : f.fetch p.m.pc with
  | none =>
    refine ⟨p, fun post h => ?_⟩
    rcases h with h | ⟨next, ⟨h, -⟩, -⟩
    · simp [step, hf] at h
    · rw [hf] at h; exact nomatch h
  | some dn =>
    obtain ⟨d, next⟩ := dn
    cases d with
    | syscall =>
      by_cases hs : ∃ c, p.m.data.regs.rax.toNat = sysNumber c
      · obtain ⟨c, hc⟩ := hs
        obtain ⟨res, mem, i, hk⟩ := kernel_outcome f.image c p.m.data p.input
        refine ⟨{ after p next res mem 0 0 p.m.data.status p.m.data.zmms with input := i }, fun post h => ?_⟩
        rcases h with h | ⟨next', ⟨-, h⟩, -⟩
        · simp only [step, hf, syscall] at h
          obtain ⟨c', hc', h⟩ := h
          obtain rfl := sysNumber_inj (hc.symm.trans hc')
          exact hk _ h 0 0 p.m.data.status p.m.data.zmms
        · rw [hc] at h; cases c <;> simp [sysNumber, prctlNumber] at h
      · refine ⟨after p next 0 p.m.data.dmem 0 0 p.m.data.status p.m.data.zmms, fun post h => ?_⟩
        rcases h with h | ⟨next', ⟨h, -⟩, -, -, hp⟩
        · simp only [step, hf, syscall] at h
          obtain ⟨c, hc, -⟩ := h
          exact absurd ⟨c, hc⟩ hs
        · rw [hf] at h
          cases h
          exact hp _ _ _ _ _
    | jcc cc distance =>
      refine ⟨⟨⟨p.m.data, if cc.interp p.m.data.status then next + distance else next⟩, p.input⟩, fun post h => ?_⟩
      rcases h with h | ⟨next', ⟨h, -⟩, -⟩
      · simpa [step, hf] using h
      · rw [hf] at h; exact nomatch h
    | instr i =>
      letI := noLabels
      obtain ⟨m, hm⟩ := all_outcome p.m (i.interp p.m.data ⟨p.m.pc, next⟩ (fun data => .done ⟨data, next⟩)
        (fun target data => .done ⟨data, target⟩))
      refine ⟨⟨m, p.input⟩, fun post h => ?_⟩
      rcases h with h | ⟨next', ⟨h, -⟩, -⟩
      · simp only [step, hf] at h
        exact hm (fun m => post ⟨m, p.input⟩) h
      · rw [hf] at h; exact nomatch h

/-- A process that is about to end has no next step. -/
theorem not_childStep_of_exits {f : File} {p : Proc} {s : Nat} {post : Proc → Prop} (h : Exits f p s) :
    ¬ childStep f p post := by
  obtain ⟨⟨next, hf⟩, hn, -⟩ := h
  rintro (hs | ⟨next', ⟨-, hr⟩, -⟩)
  · simp only [step, hf, syscall] at hs
    obtain ⟨c, hc, hk⟩ := hs
    obtain rfl := sysNumber_inj (hn.symm.trans hc)
    exact hk
  · rw [hn] at hr; simp [sysNumber, prctlNumber] at hr

/-- **When every run of a child comes to an exit, `wait4` has a status to report**: the clause of a child that ended by
itself is not empty, and it leaves a status that a run of the child can end with. -/
theorem reportedStatus_exists {f : File} {p : Proc} (h : EndsWith f p fun _ => True) : ∃ s, ReportedStatus f p s := by
  unfold EndsWith at h
  induction h with
  | done q hq =>
    obtain ⟨s, he, -⟩ := hq
    refine ⟨s, ?_, fun Q hQ => ?_⟩
    · rw [he.2.2]; exact Nat.mod_lt _ (by decide)
    · cases hQ with
      | done _ h =>
        obtain ⟨s', he', hs'⟩ := h
        rw [he.2.2, ← he'.2.2]; exact hs'
      | step _ mid hs _ => exact absurd hs (not_childStep_of_exits he)
  | step q mid hs _ ih =>
    obtain ⟨m, hm⟩ := childStep_outcome f q
    obtain ⟨s, hlt, h⟩ := ih m (hm mid hs)
    refine ⟨s, hlt, fun Q hQ => h Q ?_⟩
    cases hQ with
    | done _ h =>
      obtain ⟨s', he', -⟩ := h
      exact absurd hs (not_childStep_of_exits he')
    | step _ mid' hs' h' => exact h' m (hm mid' hs')

/-- **What the parent learns from the status word 0**: the child ended by itself with the exit status 0. So when every
run of the child that ends with 0 makes `C` true, `C` is true. -/
theorem of_status_word_zero {f : File} {p : Proc} {C : Prop} {word : Nat}
    (child : EndsWith f p fun s => s = 0 → C)
    (reported : (∃ s, ReportedStatus f p s ∧ word = 256 * s) ∨ word % 256 ≠ 0)
    (zero : word = 0) : C := by
  subst zero
  rcases reported with ⟨s, ⟨-, h⟩, hw⟩ | h
  · exact h _ child (by omega)
  · exact absurd rfl h

/-! ## The statement -/

/-- `--jobs` -/
def jobsArg : List UInt8 := [45, 45, 106, 111, 98, 115]

/-- **The FILE of the arguments after the program's name**: the first that does not begin with `-` (byte 45), where
`--work-gib` and `--jobs` take the argument after them as their number. -/
def fileArgPar : List (List UInt8) → Option (List UInt8)
  | [] => none
  | a :: as =>
    if a.head? = some 45 then
      if a = workGib ∨ a = jobsArg then
        match as with
        | [] => none
        | _ :: as => fileArgPar as
      else fileArgPar as
    else some a

open ConLeche in
open ConLeche.Frontend (parseChunks) in
/-- **The statement about the bytes `f` of `doppio-par`**, proved in `par/DoppioParTheorem/`: `Doppio.Soundness` with the steps of a process
that forks. The parent starts with no child of its own making. Clause 3 speaks of the runs in which every system call
of the parent answers; a child that never ends makes the parent's `wait4` such a call that does not answer. -/
def SoundnessPar.{w} (f : File) (digest : Nat) : Prop :=
  f.sha256 = digest ∧
  (∀ args : List (List UInt8),
    (∀ a ∈ args, 0 ∉ a) → args.length < 2 ^ 32 → (args.map List.length).sum < 2 ^ 32 →
    ∃ p, Entry f args p) ∧
  (∀ (args : List (List UInt8)) (p : Proc), Entry f args p →
    Eventually (parStep f)
      (fun q => ∃ status, Exits f q.p status ∧
        (status = 0 → ∃ name fd b,
          fileArgPar (args.drop 1) = some name ∧ q.p.input = some ⟨name, fd, b, true⟩ ∧
          ∃ r, parseChunks [b] = .ok r ∧
            (∃ pre env, Frontend.builtinPreludeE = .ok pre ∧
              checkDeclsPure .verified (pureOps .verified) natOpPinSets
                (Frontend.preparePrelude pre r.decls).toList = .ok env) ∧
            ∀ (V : Type w) [SetTheory V],
              (∃ model, IsModel V model (· ∈ constantsOf r.decls.toList)) ∧
              ∀ c ∈ constantsOf r.decls.toList, c.type ≠ .const falseName [] ∧ c.type ≠ .const emptyName []))
      ⟨p, []⟩)

end Doppio.Par

#print axioms Doppio.Par.reportedStatus_exists
#print axioms Doppio.Par.of_status_word_zero
