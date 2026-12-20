module

public import Leap.Start.Heap
public import Leap.Start.Lift
import all Leap.Start.Text
import Kraken.Tactics
import Kraken.X64.Sep

/-!
# The run of the start code

THE THEOREM: `parsed_ends`. The program of the process is the start code (`ConLecheX86.Text.Start.code`, as
`Leap/Start/Text.lean` reads it) followed by any rest (`host`); the checker's text sits anywhere in it and meets its
two statements (`Strong.AcceptStatementOf`, `Strong.TwoStepStatementOf`: assumptions here, theorems of the export);
the operating system does what `Leap/Start/Os.lean` says. Then from the directive `_start__parsed` (85), in a state
`Parsed`, every run of the process (`sysStep`) ends at `os_exit` (`Ended`): `rdi` holds one of the four answers or
125, and 0 only if con-leche's pure checker, with its own prelude and pin list and the `And` pin test, accepts the
bytes of the file the process has opened (`PureAcceptsOwnAnd`).

It holds for every file system `fs` and every set `may` of names the process may open (the two parameters of
`sysStep`). In the state `Parsed`, `rbx` is 0 or the address of a name that `may` allows. With 0 the run ends with
the failure line of a missing file. Else that name is the one the process hands to `os_openat` (`parsed_run`): no
byte of it is one of the eight bytes below `rsp`, where the call instruction stores its return address.

The proof follows the start code, one lemma for each stretch between two calls. Each lemma is about a state at a
numbered directive of `Start.code` and ends by applying the lemma of the next stretch:

* `die_run` and the nine `die_*`: a failure prints three lines and exits with 125.
* `answer_run`, `answer_exit`: the answer's line and the exit with the answer.
* `parsed_run` (85), `open_run` (92), `size_run` (98), `map_input_run` (116), `map_work_run` (129): `os_openat`,
  `os_fstat`, the input's `os_mmap`, the work region's `os_mmap`, `os_madvise`; they reach the state `Ready` (140):
  the input holds the open file's bytes, the work region holds zero bytes, and the two, the eight bytes below
  `rsp` and the text's image are apart.
* `one_call_run`: with `--one-call`, the conditions of the one-call statement hold at `callq cl_check`
  (`enter_check`), so the call returns with an answer below 4 that claims what the statement says.
* `two_call_run`, `after_give_run`, `fold_run`: without it, the conditions of the first step hold at
  `callq cl_parse`; after an answer of 4 the input's pages are given back; the conditions of the second step hold
  at `callq cl_fold` on the work region as the first call left it (`Folding`).

Kraken's public tactic `kstep` steps through the instructions of each stretch; `#guard_msgs (drop info)` drops the
progress lines it prints. No shift count is left open and no instruction has a large displacement in a place the
proof must compute with, because the start code is written that way (`checker/start/_start.s`).

The first 85 directives, which read the command line, are the subject of `Leap/Start/Args.lean` (`args_read`);
`Leap/Start/Whole.lean` joins the two parts into the run from the kernel's entry (`start_ends`).
-/

public section

namespace ConLecheX86.Start

open Kraken (WellFormedLayout Labels)
open ConLecheX86.Text ConLecheX86.Check
open Std Std.ExtHashMap

/-- **The end of a run**: the process is at `os_exit` with one of the four answers or 125 in `rdi`, and with 0
only if con-leche's pure checker accepts the bytes of the file the process has open. -/
def Ended [Host] (p : Proc) : Prop :=
  Exited p ∧ (p.m.data.regs.rdi.toNat < 4 ∨ p.m.data.regs.rdi.toNat = 125) ∧
  (p.m.data.regs.rdi.toNat = 0 → ∃ fd b, p.file = some (fd, b) ∧ PureAcceptsOwnAnd b)

variable (rest : Program) [L : WellFormedLayout (Start.code ++ rest)]

/-- **The program of the process**: the start code first, then the rest (the routines of `os.s`, the checker's
text and tables, and what lies between them). -/
@[reducible] def host : Host := ⟨Start.code ++ rest, L⟩

variable (image : Nat → Prop) (fs : List UInt8 → ByteArray → Prop) (may : List UInt8 → Prop)

/-- A run of Kraken's step that ends where runs of the process go on is a run of the process. -/
theorem sys_run (E : @OsEntries (host rest)) {s : MachineState} {file : OpenFile} {post : Proc → Prop}
    (h : Eventually (step1 (Start.code ++ rest).toExecutable)
      (fun m => Eventually (@sysStep (host rest) image fs may) post ⟨m, file⟩) s) :
    Eventually (@sysStep (host rest) image fs may) post ⟨s, file⟩ :=
  @sys_of_step1 (host rest) image fs may E _ s file post h fun _ hm => hm

set_option maxRecDepth 100000 in
/-- `_start__die` is the directive 224 of the program. -/
theorem lbl_die : @Labels.label! (Start.code ++ rest).toExecutable.labels "_start__die" =
    (Start.code ++ rest).toExecutable.addrOf 224 :=
  Labels.label!_of_label? (Kraken.label?_eq_some_addrOf rfl)

/-- The condition of `ja` after `cmp b, a`: `a` is above `b`, unsigned. -/
theorem ja_cond (a b : BitVec 64) :
    (!((a - b).unsigned != a.unsigned - b.unsigned) && !((a - b) == BitVec.zero 64)) =
      decide (b.toNat < a.toNat) := by
  have ha := a.isLt
  have hb := b.isLt
  have hs : (a - b).toNat = (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 := BitVec.toNat_sub a b
  have hz : ((a - b) == BitVec.zero 64) = decide ((a - b).toNat = 0) := by
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj]
    rfl
  have hc : ((a - b).unsigned != a.unsigned - b.unsigned) = decide (a.toNat < b.toNat) := by
    rw [Bool.eq_iff_iff]
    simp only [bne_iff_ne, ne_eq, decide_eq_true_eq, BitVec.unsigned]
    omega
  rw [hz, hc, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

/-- The stack pointer after a routine's return is the one before the call. -/
theorem sub_add_sub (x : BitVec 64) : x - 8#64 + 8#64 - 8#64 = x - 8#64 := by
  rw [BitVec.sub_add_cancel]

/-- The eight bytes below the stack pointer stay mapped over a call and its return. -/
theorem cell_back {m : DataMem} {x : BitVec 64} {v : Int} (hc : Cell m (x - 8#64)) :
    Cell (Mem.storeInt m (x - 8#64) 8 v) (x - 8#64 + 8#64 - 8#64) := by
  rw [sub_add_sub]
  exact hc.storeInt

theorem not_125 : ({ toBitVec := 125#64 } : UInt64).toNat ≠ 0 := by decide

#guard_msgs (drop info) in
/-- 237: `movl $125, %edi; callq os_exit`. -/
theorem die_exit (E : @OsEntries (host rest)) (d : MachineData) (file : OpenFile)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) :
    Eventually (@sysStep (host rest) image fs may) (@Ended (host rest))
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 237⟩, file⟩ := by
  obtain ⟨bs, hl, hf⟩ := hc.focus
  apply sys_run rest image fs may E
  sym =>
  kstep
  tactic =>
  exact .done _ (.done _ ⟨rfl, Or.inr rfl, fun h => absurd h not_125⟩)

#guard_msgs (drop info) in
/-- 233: the usage line, then `die_exit`. -/
theorem die_usage (E : @OsEntries (host rest)) (d : MachineData) (file : OpenFile)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) :
    Eventually (@sysStep (host rest) image fs may) (@Ended (host rest))
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 233⟩, file⟩ := by
  obtain ⟨bs, hl, hf⟩ := hc.focus
  apply sys_run rest image fs may E
  sym =>
  kstep
  tactic =>
  refine .done _ (@sys_call (host rest) image fs may E .write _ _ _ ⟨nofun, fun res =>
    ⟨(Start.code ++ rest).toExecutable.addrOf 237, retAddr_storeInt hc _, ?_⟩⟩)
  intro rcx r11 fl z
  exact die_exit rest image fs may E _ file (cell_back hc)

#guard_msgs (drop info) in
/-- 229: the reason, then `die_usage`. -/
theorem die_why (E : @OsEntries (host rest)) (d : MachineData) (file : OpenFile)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) :
    Eventually (@sysStep (host rest) image fs may) (@Ended (host rest))
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 229⟩, file⟩ := by
  obtain ⟨bs, hl, hf⟩ := hc.focus
  apply sys_run rest image fs may E
  sym =>
  kstep
  tactic =>
  refine .done _ (@sys_call (host rest) image fs may E .write _ _ _ ⟨nofun, fun res =>
    ⟨(Start.code ++ rest).toExecutable.addrOf 233, retAddr_storeInt hc _, ?_⟩⟩)
  intro rcx r11 fl z
  exact die_usage rest image fs may E _ file (cell_back hc)

#guard_msgs (drop info) in
/-- 224 (`_start__die`): "leap: ", then `die_why`. Every failure of the start code ends here: three lines on the
standard error and the exit status 125. -/
theorem die_run (E : @OsEntries (host rest)) (d : MachineData) (file : OpenFile)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) :
    Eventually (@sysStep (host rest) image fs may) (@Ended (host rest))
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 224⟩, file⟩ := by
  obtain ⟨bs, hl, hf⟩ := hc.focus
  apply sys_run rest image fs may E
  sym =>
  kstep
  tactic =>
  refine .done _ (@sys_call (host rest) image fs may E .write _ _ _ ⟨nofun, fun res =>
    ⟨(Start.code ++ rest).toExecutable.addrOf 229, retAddr_storeInt hc _, ?_⟩⟩)
  intro rcx r11 fl z
  exact die_why rest image fs may E _ file (cell_back hc)

#guard_msgs (drop info) in
/-- 188 (`_start__no_map`): the reason's address and length, then `die_run`. -/
theorem die_no_map (E : @OsEntries (host rest)) (d : MachineData) (file : OpenFile)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) :
    Eventually (@sysStep (host rest) image fs may) (@Ended (host rest))
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 188⟩, file⟩ := by
  apply sys_run rest image fs may E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image fs may E _ file hc)

#guard_msgs (drop info) in
/-- 192 (`_start__bad_number`): the reason's address and length, then `die_run`. -/
theorem die_bad_number (E : @OsEntries (host rest)) (d : MachineData) (file : OpenFile)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) :
    Eventually (@sysStep (host rest) image fs may) (@Ended (host rest))
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 192⟩, file⟩ := by
  apply sys_run rest image fs may E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image fs may E _ file hc)

#guard_msgs (drop info) in
/-- 196 (`_start__unknown`): the reason's address and length, then `die_run`. -/
theorem die_unknown (E : @OsEntries (host rest)) (d : MachineData) (file : OpenFile)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) :
    Eventually (@sysStep (host rest) image fs may) (@Ended (host rest))
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 196⟩, file⟩ := by
  apply sys_run rest image fs may E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image fs may E _ file hc)

#guard_msgs (drop info) in
/-- 200 (`_start__no_file`): the reason's address and length, then `die_run`. -/
theorem die_no_file (E : @OsEntries (host rest)) (d : MachineData) (file : OpenFile)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) :
    Eventually (@sysStep (host rest) image fs may) (@Ended (host rest))
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 200⟩, file⟩ := by
  apply sys_run rest image fs may E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image fs may E _ file hc)

#guard_msgs (drop info) in
/-- 204 (`_start__no_open`): the reason's address and length, then `die_run`. -/
theorem die_no_open (E : @OsEntries (host rest)) (d : MachineData) (file : OpenFile)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) :
    Eventually (@sysStep (host rest) image fs may) (@Ended (host rest))
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 204⟩, file⟩ := by
  apply sys_run rest image fs may E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image fs may E _ file hc)

#guard_msgs (drop info) in
/-- 208 (`_start__no_size`): the reason's address and length, then `die_run`. -/
theorem die_no_size (E : @OsEntries (host rest)) (d : MachineData) (file : OpenFile)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) :
    Eventually (@sysStep (host rest) image fs may) (@Ended (host rest))
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 208⟩, file⟩ := by
  apply sys_run rest image fs may E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image fs may E _ file hc)

#guard_msgs (drop info) in
/-- 212 (`_start__parse_accept`): the reason's address and length, then `die_run`. -/
theorem die_parse_accept (E : @OsEntries (host rest)) (d : MachineData) (file : OpenFile)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) :
    Eventually (@sysStep (host rest) image fs may) (@Ended (host rest))
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 212⟩, file⟩ := by
  apply sys_run rest image fs may E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image fs may E _ file hc)

#guard_msgs (drop info) in
/-- 216 (`_start__no_give_back`): the reason's address and length, then `die_run`. -/
theorem die_no_give_back (E : @OsEntries (host rest)) (d : MachineData) (file : OpenFile)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) :
    Eventually (@sysStep (host rest) image fs may) (@Ended (host rest))
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 216⟩, file⟩ := by
  apply sys_run rest image fs may E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image fs may E _ file hc)

#guard_msgs (drop info) in
/-- 220 (`_start__bad_code`): the reason's address and length, then `die_run`. -/
theorem die_bad_code (E : @OsEntries (host rest)) (d : MachineData) (file : OpenFile)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) :
    Eventually (@sysStep (host rest) image fs may) (@Ended (host rest))
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 220⟩, file⟩ := by
  apply sys_run rest image fs may E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image fs may E _ file hc)

/-- What an answer of 0 needs: con-leche's pure checker accepts the bytes of the open file. -/
def Accepts (file : OpenFile) : Prop := ∃ fd b, file = some (fd, b) ∧ PureAcceptsOwnAnd b

#guard_msgs (drop info) in
/-- 186: `movq %r14, %rdi; callq os_exit`: the exit with the answer. -/
theorem answer_exit (E : @OsEntries (host rest)) (d : MachineData) (file : OpenFile)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) (h4 : d.regs.r14.toNat < 4)
    (hacc : d.regs.r14.toNat = 0 → Accepts file) :
    Eventually (@sysStep (host rest) image fs may) (@Ended (host rest))
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 186⟩, file⟩ := by
  obtain ⟨bs, hl, hf⟩ := hc.focus
  apply sys_run rest image fs may E
  sym =>
  kstep
  tactic =>
  exact .done _ (.done _ ⟨rfl, Or.inl h4, hacc⟩)

#guard_msgs (drop info) in
/-- 176 (`_start__answer`): the answer in `rax`. Above 3: the failure line. Else the answer's line, then
`answer_exit`. -/
theorem answer_run (E : @OsEntries (host rest)) (d : MachineData) (file : OpenFile)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64))
    (hacc : d.regs.rax.toNat = 0 → Accepts file) :
    Eventually (@sysStep (host rest) image fs may) (@Ended (host rest))
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 176⟩, file⟩ := by
  obtain ⟨bs, hl, hf⟩ := hc.focus
  apply sys_run rest image fs may E
  sym =>
  kstep
  tactic =>
  rename_i v st
  have hv : v = d.regs.rax.toBitVec - 3#64 := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  clear_value v st
  subst hv
  rw [ja_cond]
  by_cases hgt : (3#64 : BitVec 64).toNat < d.regs.rax.toBitVec.toNat
  · simp only [hgt, decide_true, ↓reduceIte]
    exact .done _ (die_bad_code rest image fs may E _ file hc)
  · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep
    tactic =>
    refine .done _ ?_
    refine @sys_call (host rest) image fs may E .write _ _ _ ⟨nofun, ?_⟩
    intro res
    refine ⟨(Start.code ++ rest).toExecutable.addrOf 186, retAddr_storeInt hc _, ?_⟩
    intro rcx r11 fl z
    refine answer_exit rest image fs may E _ file (cell_back hc) ?_ hacc
    have h3 : (3#64 : BitVec 64).toNat = 3 := rfl
    show d.regs.rax.toBitVec.toNat < 4
    omega

set_option maxRecDepth 100000 in
/-- `_start__answer` is the directive 176 of the program. -/
theorem lbl_answer : @Labels.label! (Start.code ++ rest).toExecutable.labels "_start__answer" =
    (Start.code ++ rest).toExecutable.addrOf 176 :=
  Labels.label!_of_label? (Kraken.label?_eq_some_addrOf rfl)

theorem le_pageUp (n : Nat) : n ≤ pageUp n := by
  unfold pageUp
  omega

open X86WP.Heap in
/-- **The stack and the tables**, from the first system call on: the direction flag is clear, `rsp` is 16-byte
aligned, the eight bytes below it are mapped and are no bytes of the binary's own image, the text's image `himg` is
in memory and has no cell in those eight bytes. (That `himg` is the heap of the text's image is said beside this,
where the placement of the text is at hand.) -/
structure Frame (himg : Heap) (d : MachineData) : Prop where
  df : d.df = false
  aligned : d.regs.rsp.toBitVec.toNat % 16 = 0
  cell : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)
  cellApart : ∀ x : BitVec 64, (x - (d.regs.rsp.toBitVec - 8#64)).toNat < 8 → ¬ image x.toNat
  tablesIn : himg.KMatches d.dmem
  tablesOff : ∀ x : BitVec 64, (x - (d.regs.rsp.toBitVec - 8#64)).toNat < 8 → himg.phys x = none

open X86WP.Heap in
/-- **The input is mapped**: `rbx`, `rbp` its address and its length, the length of the open file; its bytes are
the file's; its pages are mapped, in the lower half of the address space, apart from the eight bytes below `rsp`
and from the text's image. -/
structure Input (himg : Heap) (b : ByteArray) (d : MachineData) : Prop where
  inLen : d.regs.rbp.toNat = b.size
  input : HasAt d.dmem d.regs.rbx.toBitVec b.data.toList
  inOk : d.regs.rbx.toBitVec.toNat + pageUp b.size ≤ 2 ^ 63
  inIn : ∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < pageUp b.size → x ∈ d.dmem
  inStack : ∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < pageUp b.size →
    ¬ (x - (d.regs.rsp.toBitVec - 8#64)).toNat < 8
  inTables : ∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < pageUp b.size → himg.phys x = none

open X86WP.Heap in
/-- **The state when the input and the work region are mapped** (directive 140, after the last system call before
the checker): the stack and the tables (`Frame`), the input (`Input`), and the work region: `r12`, `r13` its
address and its length; it holds zero bytes and is apart from the eight bytes below `rsp`, from the text's image,
from the input's pages and from the binary's own image. -/
structure Ready (himg : Heap) (b : ByteArray) (d : MachineData) : Prop
    extends Frame image himg d, Input himg b d where
  work : HasAt d.dmem d.regs.r12.toBitVec (List.replicate d.regs.r13.toNat 0)
  workOk : d.regs.r12.toBitVec.toNat + d.regs.r13.toNat ≤ 2 ^ 64
  workStack : ∀ x : BitVec 64, (x - d.regs.r12.toBitVec).toNat < d.regs.r13.toNat →
    ¬ (x - (d.regs.rsp.toBitVec - 8#64)).toNat < 8
  workTables : ∀ x : BitVec 64, (x - d.regs.r12.toBitVec).toNat < d.regs.r13.toNat → himg.phys x = none
  workIn : ∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < pageUp b.size →
    ¬ (x - d.regs.r12.toBitVec).toNat < d.regs.r13.toNat
  workApart : ∀ x : BitVec 64, (x - d.regs.r12.toBitVec).toNat < d.regs.r13.toNat → ¬ image x.toNat

/-- A block that is apart from the binary's image, address by address. -/
theorem not_image_of_inBlock {p : BitVec 64} {n : Nat} (hn : n ≤ 2 ^ 64)
    (h : ∀ x : BitVec 64, (x - p).toNat < n → ¬ image x.toNat) {x : Nat} (hx : V2.InBlock p n x) :
    ¬ image x := by
  obtain ⟨i, hi, rfl⟩ := hx
  have := h (p + BitVec.ofNat 64 i) (by rw [sub_add_ofNat (by omega)]; exact hi)
  rwa [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod] at this

open X86WP.Heap Kraken.X64.SysV in
/-- **A call of `cl_check`**: where the conditions of the one-call statement hold, the run of the process returns
to the return address with what the statement says of the return. -/
theorem enter_check (E : @OsEntries (host rest)) {code ro : Program} {k0 k1 : Nat}
    (hcode : @Code (host rest) code k0) (hro : @Code (host rest) ro k1)
    (hacc : Strong.AcceptStatementOf code ro) (h64 : System.Platform.numBits = 64)
    (t : MachineData) (file : OpenFile) (a : Strong.CallArgs) (ra : Int64)
    (hCall : Call STACK_ROOM (Satisfies (@Strong.callPre (host rest) code ro k0 k1 a ∗ X86WP.Heap.emp)) ra t)
    (hIn : Strong.CallIn a t) (hApart : @Strong.CodeApart (host rest) code k0 a t)
    (hk : ∀ s : MachineData,
      Ret STACK_ROOM (Satisfies (@Strong.callPost (host rest) code ro k0 k1 a ∗ X86WP.Heap.emp)) ra t s →
      V2.KeptAtReturn t s → s.regs.rax.toNat < 4 → Strong.ClaimAcc a s.regs.rax.toBitVec →
      Eventually (@sysStep (host rest) image fs may) (@Ended (host rest)) ⟨⟨s, ra⟩, file⟩) :
    Eventually (@sysStep (host rest) image fs may) (@Ended (host rest))
      ⟨⟨t, @Labels.label! (Start.code ++ rest).toExecutable.labels "cl_check"⟩, file⟩ := by
  letI : Host := host rest
  have hrun := hacc.2.1 h64 k0 k1 hcode hro a X86WP.Heap.emp ra t hCall hIn hApart
  refine @sys_of_step1 (host rest) image fs may E _ _ _ _ (eventually_step1_of_checked hrun) ?_
  rintro ⟨s, pc⟩ ⟨hpc, hret, hkept, h4, hclaim⟩
  dsimp only at hpc
  subst hpc
  exact hk s hret hkept h4 hclaim

#guard_msgs (drop info) in
open X86WP.Heap in
/-- 140, with `--one-call`: the call of `cl_check`, then the answer. -/
theorem one_call_run (E : @OsEntries (host rest)) {code ro : Program} {k0 k1 : Nat}
    (hcode : @Code (host rest) code k0) (hro : @Code (host rest) ro k1)
    (himage : ∀ x : Nat, @V2.CodeSet (host rest) code k0 x → image x)
    (hacc : Strong.AcceptStatementOf code ro) (h64 : System.Platform.numBits = 64)
    (d : MachineData) (fd : BitVec 64) (b : ByteArray) (himg : X86WP.Heap.Heap)
    (hI : (@textImage (host rest) code ro k0 k1).holds himg)
    (hr : Ready image himg b d) (h15 : d.regs.r15.toBitVec ≠ 0#64) :
    Eventually (@sysStep (host rest) image fs may) (@Ended (host rest))
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 140⟩, some (fd, b)⟩ := by
  obtain ⟨bs, hl, hf⟩ := hr.cell.focus
  apply sys_run rest image fs may E
  sym =>
  kstep
  tactic =>
  rename_i _ _ _ _ vz _
  have hvz : vz = d.regs.r15.toBitVec := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.and_self]
  have hz : (vz == BitVec.zero 64) = false := by
    rw [hvz]
    exact beq_eq_false_iff_ne.mpr h15
  simp only [hz, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep
  tactic =>
  refine .done _ ?_
  have hio : b.size ≤ 2 ^ 64 := by have := hr.inOk; have := le_pageUp b.size; omega
  have hio' : d.regs.rbx.toBitVec.toNat + b.size ≤ 2 ^ 64 := by
    have := hr.inOk; have := le_pageUp b.size; omega
  have hpg : ∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < b.size →
      (x - d.regs.rbx.toBitVec).toNat < pageUp b.size := fun x hx => Nat.lt_of_lt_of_le hx (le_pageUp _)
  have hwo : d.regs.r13.toNat ≤ 2 ^ 64 := by have := hr.workOk; omega
  refine enter_check rest image fs may E hcode hro hacc h64 _ _
    ⟨d.regs.rbx.toBitVec, b, d.regs.r12.toBitVec, d.regs.r13.toNat⟩
    ((Start.code ++ rest).toExecutable.addrOf 149) ⟨?_, hr.df, ?_⟩
    ⟨rfl, hr.inLen, rfl, rfl, hio', hr.workOk, Nat.zero_le _⟩ ?_ ?_
  · show (d.regs.rsp.toBitVec - 8#64).toNat % 16 = 8
    have := hr.aligned
    bv_omega
  · obtain ⟨h, hh, hkm, hcells⟩ := @satisfies_callPre (host rest) code ro k0 k1
      ⟨d.regs.rbx.toBitVec, b, d.regs.r12.toBitVec, d.regs.r13.toNat⟩ himg d.dmem hI hr.tablesIn hr.input hr.work
      hio hwo (fun x hx => hr.workIn x (hpg x hx)) (fun x hx => hr.inTables x (hpg x hx)) hr.workTables
    refine call_mem _ hr.cell (satisfies_without hh hkm fun x hx => ?_)
    apply Classical.byContradiction
    intro hne
    rcases hcells x hne with h1 | h2 | h3
    · exact hr.inStack x (hpg x h1) hx
    · exact hr.workStack x h2 hx
    · exact h3 (hr.tablesOff x hx)
  · intro x hx hcs
    have himg' := himage x hcs
    rcases hx with hw | hs
    · exact not_image_of_inBlock image hwo hr.workApart hw himg'
    · refine not_image_of_inBlock image (n := 8) (by omega) (fun y hy => hr.cellApart y ?_) hs himg'
      have e : d.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 STACK_ROOM = d.regs.rsp.toBitVec - 8#64 := by
        simp [STACK_ROOM]
      rw [← e]
      exact hy
  · intro s hret hkept h4 hclaim
    apply sys_run rest image fs may E
    sym =>
    kstep 1
    tactic =>
    try rw [lbl_answer rest]
    refine .done _ (answer_run rest image fs may E s _ ?_ fun h0 => ⟨fd, b, rfl, hclaim (BitVec.eq_of_toNat_eq h0)⟩)
    rw [hret.1]
    show Cell s.dmem (d.regs.rsp.toBitVec - 8#64 + 8#64 - 8#64)
    rw [sub_add_sub]
    intro i hi
    exact (hkept _).mpr (mem_storeInt (hr.cell i hi))

/-- **The memory `m'` keeps the memory `m` but for the eight bytes at `c`**: every byte of `m` is mapped in `m'`,
and holds what it held unless it is one of the eight. A call's push, a new mapping and a system call that leaves
the memory alone all keep it so. -/
def Keeps (c : BitVec 64) (m m' : DataMem) : Prop :=
  (∀ x : BitVec 64, x ∈ m → x ∈ m') ∧
  (∀ x : BitVec 64, x ∈ m → ¬ (x - c).toNat < 8 → m'[x]? = m[x]?)

theorem keeps_storeInt (c : BitVec 64) (m : DataMem) (v : Int) : Keeps c m (Mem.storeInt m c 8 v) :=
  ⟨fun _ hx => mem_storeInt hx, fun _ _ hx => getElem?_storeInt_out (by omega) hx⟩

theorem Keeps.trans {c : BitVec 64} {m m' m'' : DataMem} (h : Keeps c m m') (h' : Keeps c m' m'') :
    Keeps c m m'' :=
  ⟨fun x hx => h'.1 x (h.1 x hx), fun x hx hc => (h'.2 x (h.1 x hx) hc).trans (h.2 x hx hc)⟩

theorem mem_of_getElem? {m : DataMem} {x : BitVec 64} {v : UInt8} (h : m[x]? = some v) : x ∈ m := by
  rw [mem_iff_isSome_getElem?, h]
  rfl

open X86WP.Heap in
theorem Frame.keeps {himg : Heap} {d d' : MachineData} (h : Frame image himg d)
    (hdf : d'.df = d.df) (hsp : d'.regs.rsp.toBitVec = d.regs.rsp.toBitVec)
    (hm : Keeps (d.regs.rsp.toBitVec - 8#64) d.dmem d'.dmem) : Frame image himg d' := by
  refine ⟨hdf.trans h.df, hsp ▸ h.aligned, ?_, ?_, ?_, ?_⟩
  · rw [hsp]
    exact fun i hi => hm.1 _ (h.cell i hi)
  · rw [hsp]
    exact h.cellApart
  · refine kmatches_agree h.tablesIn fun x c hc => hm.2 x ?_ fun hx => ?_
    · have := h.tablesIn x c hc
      rw [get?_eq_getElem?] at this
      exact mem_of_getElem? this
    · rw [h.tablesOff x hx] at hc
      cases hc
  · rw [hsp]
    exact h.tablesOff

open X86WP.Heap in
theorem Input.keeps {himg : Heap} {b : ByteArray} {d d' : MachineData} (h : Input himg b d)
    (hsp : d'.regs.rsp.toBitVec = d.regs.rsp.toBitVec) (hbx : d'.regs.rbx = d.regs.rbx)
    (hbp : d'.regs.rbp = d.regs.rbp) (hm : Keeps (d.regs.rsp.toBitVec - 8#64) d.dmem d'.dmem) :
    Input himg b d' := by
  have hpg := le_pageUp b.size
  have hdl : b.data.toList.length = b.size := by rw [Array.length_toList]; rfl
  refine ⟨hbp ▸ h.inLen, ?_, hbx ▸ h.inOk, ?_, ?_, hbx ▸ h.inTables⟩
  · intro i hi
    rw [hbx]
    have hlt : (d.regs.rbx.toBitVec + BitVec.ofNat 64 i - d.regs.rbx.toBitVec).toNat < pageUp b.size := by
      have := h.inOk
      rw [sub_add_ofNat (by omega)]
      omega
    rw [hm.2 _ (h.inIn _ hlt) (h.inStack _ hlt)]
    exact h.input i hi
  · rw [hbx]
    exact fun x hx => hm.1 x (h.inIn x hx)
  · rw [hbx, hsp]
    exact h.inStack

/-- **Fresh zero pages**: `n` bytes at `q`, in the lower half of the address space; they hold zero bytes and are
apart from the eight bytes below `rsp`, from the text's image, from the input's pages and from the binary's own
image. What a successful anonymous `os_mmap` leaves. -/
structure ZeroPages (himg : X86WP.Heap.Heap) (b : ByteArray) (d : MachineData) (q : BitVec 64) (n : Nat) :
    Prop where
  ok : q.toNat + n ≤ 2 ^ 63
  zero : ∀ x : BitVec 64, (x - q).toNat < n → d.dmem[x]? = some 0
  stack : ∀ x : BitVec 64, (x - q).toNat < n → ¬ (x - (d.regs.rsp.toBitVec - 8#64)).toNat < 8
  tables : ∀ x : BitVec 64, (x - q).toNat < n → himg.phys x = none
  input : ∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < pageUp b.size → ¬ (x - q).toNat < n
  apart : ∀ x : BitVec 64, (x - q).toNat < n → ¬ image x.toNat

/-- The address `q + 2 MiB - 1` without its low 21 bits is `q` rounded up to a multiple of 2 MiB: at least `q`,
less than 2 MiB above it. -/
theorem round_2m (q : BitVec 64) (hq : q.toNat + 2097152 ≤ 2 ^ 63) :
    q.toNat ≤ ((2097151#64 + q) - ((2097151#64 + q) &&& 2097151#64)).toNat ∧
    ((2097151#64 + q) - ((2097151#64 + q) &&& 2097151#64)).toNat ≤ q.toNat + 2097151 := by
  have h1 : (2097151#64 + q).toNat = (2097151 + q.toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_add]
    rfl
  have h2 : ((2097151#64 + q) &&& 2097151#64).toNat = (2097151#64 + q).toNat % 2097152 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 21
  rw [BitVec.toNat_sub, h2, h1]
  omega

/-- A block inside a block. -/
theorem block_in {q w x : BitVec 64} {m n : Nat} (h1 : q.toNat ≤ w.toNat) (h2 : w.toNat + m ≤ q.toNat + n)
    (h3 : q.toNat + n ≤ 2 ^ 64) (hx : (x - w).toNat < m) : (x - q).toNat < n := by
  have e1 := BitVec.toNat_sub x w
  have e2 := BitVec.toNat_sub x q
  have := x.isLt
  have := w.isLt
  have := q.isLt
  omega

theorem lit_4096 : (18446744073709547520#64 : BitVec 64).toNat = 2 ^ 64 - 4096 := by decide

#guard_msgs (drop info) in
/-- 129: after the work region's `os_mmap`. A failure: the failure line. Else the work region's address is
rounded up to 2 MiB, `os_madvise` asks for huge pages, and the state is `Ready`. -/
theorem map_work_run (E : @OsEntries (host rest)) (d : MachineData) (file : OpenFile)
    (himg : X86WP.Heap.Heap) (b : ByteArray) (hf : Frame image himg d) (hi : Input himg b d)
    (h13 : d.regs.r13.toNat ≤ 2 ^ 46)
    (hz : ¬ 2 ^ 64 - 4096 < d.regs.rax.toNat →
      ZeroPages image himg b d d.regs.rax.toBitVec (pageUp (d.regs.r13.toNat + 2097152)))
    (hk : ∀ d' : MachineData, Ready image himg b d' →
      Eventually (@sysStep (host rest) image fs may) (@Ended (host rest))
        ⟨⟨d', (Start.code ++ rest).toExecutable.addrOf 140⟩, file⟩) :
    Eventually (@sysStep (host rest) image fs may) (@Ended (host rest))
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 129⟩, file⟩ := by
  obtain ⟨bs, hl, hfc⟩ := hf.cell.focus
  apply sys_run rest image fs may E
  sym =>
  kstep
  tactic =>
  rename_i v st
  have hv : v = d.regs.rax.toBitVec - 18446744073709547520#64 := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  clear_value v st
  subst hv
  rw [ja_cond]
  by_cases hgt : (18446744073709547520#64 : BitVec 64).toNat < d.regs.rax.toBitVec.toNat
  · simp only [hgt, decide_true, ↓reduceIte]
    exact .done _ (die_no_map rest image fs may E _ file hf.cell)
  · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep
    tactic =>
    rename_i _ _ _ _ vw _ _
    have hw : vw = (2097151#64 + d.regs.rax.toBitVec) - ((2097151#64 + d.regs.rax.toBitVec) &&& 2097151#64) := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have zp := hz (by rw [lit_4096] at hgt; exact hgt)
    have hn := le_pageUp (d.regs.r13.toNat + 2097152)
    have hzo := zp.ok
    have hq := round_2m d.regs.rax.toBitVec (by omega)
    rw [← hw] at hq
    have hin : ∀ x : BitVec 64, (x - vw).toNat < d.regs.r13.toNat →
        (x - d.regs.rax.toBitVec).toNat < pageUp (d.regs.r13.toNat + 2097152) :=
      fun x hx => block_in hq.1 (by omega) (by omega) hx
    refine .done _ ?_
    refine @sys_call (host rest) image fs may E .madvise _ _ _ ⟨nofun, ?_⟩
    refine Or.inl ⟨rfl, fun res => ⟨(Start.code ++ rest).toExecutable.addrOf 140, retAddr_storeInt hf.cell _, ?_⟩⟩
    intro rcx r11 fl z
    have hsp : d.regs.rsp.toBitVec - 8#64 + 8#64 = d.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
    refine hk _ ⟨hf.keeps image rfl hsp (keeps_storeInt _ _ _), hi.keeps hsp rfl rfl (keeps_storeInt _ _ _),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi'
      rw [List.getElem_replicate]
      have hi2 : i < d.regs.r13.toNat := by
        rw [List.length_replicate] at hi'
        exact hi'
      have hx : (vw + BitVec.ofNat 64 i - vw).toNat < d.regs.r13.toNat := by
        rw [sub_add_ofNat (by omega)]
        exact hi2
      exact (getElem?_storeInt_out (by omega) (zp.stack _ (hin _ hx))).trans (zp.zero _ (hin _ hx))
    · show vw.toNat + d.regs.r13.toNat ≤ 2 ^ 64
      omega
    · intro x hx
      show ¬ (x - (d.regs.rsp.toBitVec - 8#64 + 8#64 - 8#64)).toNat < 8
      rw [sub_add_sub]
      exact zp.stack x (hin x hx)
    · exact fun x hx => zp.tables x (hin x hx)
    · exact fun x hx hx' => zp.input x hx (hin x hx')
    · exact fun x hx => zp.apart x (hin x hx)

/-- A store of fresh bytes keeps the memory. -/
theorem keeps_fresh {c p : BitVec 64} {m : DataMem} {bs : List UInt8} (hl : bs.length ≤ 2 ^ 64)
    (hfr : ∀ i, i < bs.length → (p + BitVec.ofNat 64 i) ∉ m) : Keeps c m (Mem.storeBytes m p bs) :=
  ⟨fun _ hx => mem_storeBytes hx, fun x hx _ =>
    getElem?_storeBytes_out hl fun hlt => hfr _ hlt (by rw [← eq_add_of_sub]; exact hx)⟩

/-- **What a successful anonymous `os_mmap` leaves**: the fresh pages are zero pages, apart from what the process
held when it made the call (`d` is the state before the call instruction, `d'` a state after the return). -/
theorem zeroPages_intro {himg : X86WP.Heap.Heap} {b : ByteArray} {d d' : MachineData} {q : BitVec 64} {n : Nat}
    {v : Int} (hf : Frame image himg d) (hi : Input himg b d)
    (hfr : Fresh image (Mem.storeInt d.dmem (d.regs.rsp.toBitVec - 8#64) 8 v) q n)
    (hmem : d'.dmem = Mem.storeBytes (Mem.storeInt d.dmem (d.regs.rsp.toBitVec - 8#64) 8 v) q
      (List.replicate n 0))
    (hsp : d'.regs.rsp.toBitVec = d.regs.rsp.toBitVec) (hbx : d'.regs.rbx = d.regs.rbx) :
    ZeroPages image himg b d' q n := by
  obtain ⟨-, hok, hnew, hap⟩ := hfr
  have hfresh : ∀ x : BitVec 64, (x - q).toNat < n → x ∈ d.dmem → False := fun x hx hm =>
    hnew _ hx (by rw [← eq_add_of_sub]; exact mem_storeInt hm)
  refine ⟨hok, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have h := getElem?_storeBytes_in (m := Mem.storeInt d.dmem (d.regs.rsp.toBitVec - 8#64) 8 v) (a := q)
      (bs := List.replicate n (0 : UInt8)) (by rw [List.length_replicate]; omega)
      (i := (x - q).toNat) (by rw [List.length_replicate]; exact hx)
    rw [← eq_add_of_sub, List.getElem_replicate] at h
    rw [hmem]
    exact h
  · intro x hx hs
    rw [hsp] at hs
    refine hfresh x hx ?_
    have := hf.cell _ hs
    rwa [← eq_add_of_sub] at this
  · intro x hx
    apply Classical.byContradiction
    intro hne
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hne
    have := hf.tablesIn x c hc
    rw [get?_eq_getElem?] at this
    exact hfresh x hx (mem_of_getElem? this)
  · intro x hx hq
    rw [hbx] at hx
    exact hfresh x hq (hi.inIn x hx)
  · intro x hx
    have h := hap _ hx
    have e : x.toNat = q.toNat + (x - q).toNat := by
      have e1 := BitVec.toNat_sub x q
      have := x.isLt
      have := q.isLt
      omega
    rw [e]
    exact h

#guard_msgs (drop info) in
/-- 116: after the input's `os_mmap`. A failure: the failure line. Else the work region's length (the number of
GiB times 2^30) and its `os_mmap`, then `map_work_run`. -/
theorem map_input_run (E : @OsEntries (host rest)) (d : MachineData) (file : OpenFile)
    (himg : X86WP.Heap.Heap) (b : ByteArray) (hf : Frame image himg d)
    (h12 : d.regs.r12.toNat ≤ 65536)
    (hin : ¬ 2 ^ 64 - 4096 < d.regs.rax.toNat →
      Input himg b { d with regs := { d.regs with rbx := d.regs.rax } })
    (hk : ∀ d' : MachineData, Ready image himg b d' →
      Eventually (@sysStep (host rest) image fs may) (@Ended (host rest))
        ⟨⟨d', (Start.code ++ rest).toExecutable.addrOf 140⟩, file⟩) :
    Eventually (@sysStep (host rest) image fs may) (@Ended (host rest))
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 116⟩, file⟩ := by
  obtain ⟨bs, hl, hfc⟩ := hf.cell.focus
  apply sys_run rest image fs may E
  sym =>
  kstep
  tactic =>
  rename_i v st
  have hv : v = d.regs.rax.toBitVec - 18446744073709547520#64 := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  clear_value v st
  subst hv
  rw [ja_cond]
  by_cases hgt : (18446744073709547520#64 : BitVec 64).toNat < d.regs.rax.toBitVec.toNat
  · simp only [hgt, decide_true, ↓reduceIte]
    exact .done _ (die_no_map rest image fs may E _ file hf.cell)
  · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep
    tactic =>
    rename_i count
    have hc : count = 30 := rfl
    clear_value count
    subst hc
    simp only [show ((30 : Nat) == 0) = false from rfl, show (30 : Nat) < 64 from by decide,
      show ((30 : Nat) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep
    tactic =>
    rename_i _ _ v4 _ vs _ v1 _ _
    have h4 : BitVec.setWidth 64 v4 = 0#64 := by simp (config := { zetaDelta := true })
    have h1 : BitVec.setWidth 64 v1 = 0#64 := by simp (config := { zetaDelta := true })
    have hs : vs = 2097152#64 + d.regs.r12.toBitVec <<< 30 := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have h12' : d.regs.r12.toBitVec.toNat ≤ 65536 := h12
    have h13 : (d.regs.r12.toBitVec <<< 30).toNat = d.regs.r12.toBitVec.toNat * 2 ^ 30 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (by omega)
    have hsn : vs.toNat = (d.regs.r12.toBitVec <<< 30).toNat + 2097152 := by
      have e : (2097152#64 : BitVec 64).toNat = 2097152 := rfl
      rw [hs, BitVec.toNat_add, e, h13]
      omega
    have hnot : ¬ 2 ^ 64 - 4096 < d.regs.rax.toNat := by rw [lit_4096] at hgt; exact hgt
    have hsp : d.regs.rsp.toBitVec - 8#64 + 8#64 = d.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
    have hf2 : Frame image himg { d with regs := { d.regs with rbx := d.regs.rax } } :=
      ⟨hf.df, hf.aligned, hf.cell, hf.cellApart, hf.tablesIn, hf.tablesOff⟩
    refine .done _ ?_
    refine @sys_call (host rest) image fs may E .mmap _ _ _ ⟨nofun, ?_⟩
    refine ⟨h4, h1, ?_, Or.inl ⟨Or.inr rfl, Or.inr rfl, ?_⟩⟩
    · intro res hres
      refine ⟨(Start.code ++ rest).toExecutable.addrOf 129, retAddr_storeInt hf.cell _, ?_⟩
      intro rcx r11 fl z
      refine map_work_run rest image fs may E _ file himg b (hf.keeps image rfl hsp (keeps_storeInt _ _ _))
        ((hin hnot).keeps hsp rfl rfl (keeps_storeInt _ _ _)) ?_ (fun hn => absurd hres hn) hk
      show (d.regs.r12.toBitVec <<< 30).toNat ≤ 2 ^ 46
      omega
    · intro q hfr0
      have hfr : Fresh image (Mem.storeInt d.dmem (d.regs.rsp.toBitVec - 8#64) 8
          ((Start.code ++ rest).toExecutable.addrOf 129).toBitVec.toInt) q (pageUp vs.toNat) := hfr0
      have hN : pageUp vs.toNat ≤ 2 ^ 64 := by have := hfr.2.1; omega
      refine ⟨(Start.code ++ rest).toExecutable.addrOf 129,
        retAddr_fresh (bs := List.replicate (pageUp vs.toNat) (0 : UInt8)) _ hf.cell
          (by rw [List.length_replicate]; exact hN)
          (fun i hi => hfr.2.2.1 i (by rw [List.length_replicate] at hi; exact hi)), ?_⟩
      intro rcx r11 fl z
      have hkeep := (keeps_storeInt (d.regs.rsp.toBitVec - 8#64) d.dmem
        ((Start.code ++ rest).toExecutable.addrOf 129).toBitVec.toInt).trans
        (keeps_fresh (bs := List.replicate (pageUp vs.toNat) (0 : UInt8)) (by rw [List.length_replicate]; exact hN)
          fun i hi => hfr.2.2.1 i (by rw [List.length_replicate] at hi; exact hi))
      refine map_work_run rest image fs may E _ file himg b (hf.keeps image rfl hsp hkeep)
        ((hin hnot).keeps hsp rfl rfl hkeep) ?_ (fun _ => ?_) hk
      · show (d.regs.r12.toBitVec <<< 30).toNat ≤ 2 ^ 46
        omega
      · have e : pageUp vs.toNat = pageUp ((d.regs.r12.toBitVec <<< 30).toNat + 2097152) := by rw [hsn]
        refine zeroPages_intro image hf2 (hin hnot) (e ▸ hfr) ?_ hsp rfl
        show Mem.storeBytes _ q (List.replicate (pageUp vs.toNat) 0) = _
        rw [e]
        rfl

/-- **What a successful `os_mmap` of the open file leaves**: the input (`d` is the state before the call
instruction, `d'` a state after the return, with the pages' address in `rbx` and the file's length in `rbp`). -/
theorem input_intro {himg : X86WP.Heap.Heap} {b : ByteArray} {d d' : MachineData} {p : BitVec 64}
    {tail : List UInt8} {v : Int} (hf : Frame image himg d)
    (hfr : Fresh image (Mem.storeInt d.dmem (d.regs.rsp.toBitVec - 8#64) 8 v) p (pageUp b.size))
    (htl : b.size + tail.length = pageUp b.size)
    (hmem : d'.dmem = Mem.storeBytes (Mem.storeInt d.dmem (d.regs.rsp.toBitVec - 8#64) 8 v) p
      (b.data.toList ++ tail))
    (hsp : d'.regs.rsp.toBitVec = d.regs.rsp.toBitVec) (hbx : d'.regs.rbx.toBitVec = p)
    (hbp : d'.regs.rbp.toNat = b.size) : Input himg b d' := by
  obtain ⟨-, hok, hnew, -⟩ := hfr
  have hdl : b.data.toList.length = b.size := by rw [Array.length_toList]; rfl
  have hlen : (b.data.toList ++ tail).length = pageUp b.size := by rw [List.length_append, hdl, htl]
  have hpg := le_pageUp b.size
  have hfresh : ∀ x : BitVec 64, (x - p).toNat < pageUp b.size → x ∈ d.dmem → False := fun x hx hm =>
    hnew _ hx (by rw [← eq_add_of_sub]; exact mem_storeInt hm)
  have hget : ∀ x : BitVec 64, (x - p).toNat < pageUp b.size →
      d'.dmem[x]? = (b.data.toList ++ tail)[(x - p).toNat]? := by
    intro x hx
    have hx' : (x - p).toNat < (b.data.toList ++ tail).length := by rw [hlen]; exact hx
    have h := getElem?_storeBytes_in (m := Mem.storeInt d.dmem (d.regs.rsp.toBitVec - 8#64) 8 v) (a := p)
      (bs := b.data.toList ++ tail) (by rw [hlen]; omega) hx'
    rw [← eq_add_of_sub] at h
    rw [hmem, h, List.getElem?_eq_getElem hx']
  refine ⟨hbp, ?_, by rw [hbx]; exact hok, ?_, ?_, ?_⟩
  · intro i hi
    rw [hbx]
    have hi' : i < b.size := hdl ▸ hi
    have hx : (p + BitVec.ofNat 64 i - p).toNat = i := sub_add_ofNat (by omega)
    rw [hget _ (by rw [hx]; omega), hx, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  · intro x hx
    rw [hbx] at hx
    have hx' : (x - p).toNat < (b.data.toList ++ tail).length := by rw [hlen]; exact hx
    rw [mem_iff_isSome_getElem?, hget x hx, List.getElem?_eq_getElem hx']
    rfl
  · intro x hx hs
    rw [hbx] at hx
    rw [hsp] at hs
    refine hfresh x hx ?_
    have := hf.cell _ hs
    rwa [← eq_add_of_sub] at this
  · intro x hx
    rw [hbx] at hx
    apply Classical.byContradiction
    intro hne
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hne
    have := hf.tablesIn x c hc
    rw [get?_eq_getElem?] at this
    exact hfresh x hx (mem_of_getElem? this)

/-- The input of an empty file: no byte, no page. -/
theorem input_empty {himg : X86WP.Heap.Heap} {b : ByteArray} {d' : MachineData} (h0 : b.size = 0)
    (hbp : d'.regs.rbp.toNat = b.size) (hbx : d'.regs.rbx.toBitVec.toNat ≤ 2 ^ 63) : Input himg b d' := by
  have hp : pageUp b.size = 0 := by rw [h0]; rfl
  have hdl : b.data.toList.length = 0 := by rw [Array.length_toList]; exact h0
  refine ⟨hbp, fun i hi => absurd hi (by rw [hdl]; omega), by rw [hp]; omega, ?_, ?_, ?_⟩ <;>
    (intro x hx; rw [hp] at hx; omega)

/-- The address of `k(%reg)`, as Kraken computes it. -/
theorem addr_disp (x : UInt64) (k : Int64) :
    BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 x.toNat).toInt + BitVec.ofInt 64 0 +
      BitVec.ofInt 64 k.toInt) = x.toBitVec + k.toBitVec := by
  have e1 : BitVec.ofNat 64 x.toNat = x.toBitVec := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt x.toBitVec.isLt)
  have e2 : BitVec.ofInt 64 k.toInt = k.toBitVec := by
    rw [← Int64.toInt_toBitVec, BitVec.ofInt_toInt]
  rw [e1, e2, BitVec.ofInt_toInt, BitVec.setWidth_eq]
  simp

theorem toInt_small (n : Nat) (h : n < 2 ^ 63) : (BitVec.ofNat 64 n).toInt = (n : Int) := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  split <;> omega

/-- The eight bytes of a length below 2^63, read back as a 64-bit word, are the length. -/
theorem size_roundtrip (n : Nat) (h : n < 2 ^ 63) :
    (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (n : Int)))).toNat = n := by
  have := BitVec.ofInt_ofBytes_toBytes 64 8 rfl (BitVec.ofNat 64 n)
  rw [toInt_small n h] at this
  rw [this, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

#guard_msgs (drop info) in
/-- 98: after `os_fstat`. A failure: the failure line. Else the input's length is read from the buffer and the
input is mapped: the open file at its whole length, or one anonymous page for an empty file; then
`map_input_run`. -/
theorem size_run (E : @OsEntries (host rest)) (d : MachineData) (fd : BitVec 64) (b : ByteArray)
    (himg : X86WP.Heap.Heap) (hf : Frame image himg d) (h12 : d.regs.r12.toNat ≤ 65536)
    (hfd : d.regs.r14.toBitVec = fd) (hsz : b.size < 2 ^ 63)
    (hst : d.regs.rax.toBitVec.msb = false →
      HasAt d.dmem (d.regs.rsp.toBitVec + 48#64) (Int.toBytes 8 b.size))
    (hk : ∀ d' : MachineData, Ready image himg b d' →
      Eventually (@sysStep (host rest) image fs may) (@Ended (host rest))
        ⟨⟨d', (Start.code ++ rest).toExecutable.addrOf 140⟩, some (fd, b)⟩) :
    Eventually (@sysStep (host rest) image fs may) (@Ended (host rest))
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 98⟩, some (fd, b)⟩ := by
  obtain ⟨bs, hl, hfc⟩ := hf.cell.focus
  apply sys_run rest image fs may E
  sym =>
  kstep
  tactic =>
  rename_i vt _
  have hvt : vt = d.regs.rax.toBitVec := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.and_self]
  by_cases hneg : d.regs.rax.toBitVec.msb = true
  · simp only [hvt, hneg, ↓reduceIte]
    exact .done _ (die_no_size rest image fs may E _ _ hf.cell)
  · simp only [hvt, hneg, Bool.false_eq_true, ↓reduceIte]
    have hst' := hst (by simpa using hneg)
    have hfs := focus hst' (by rw [Int.toBytes_length]; omega)
    have ea : BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 d.regs.rsp.toNat).toInt + BitVec.ofInt 64 0 +
        BitVec.ofInt 64 (Int64.toInt 48)) = d.regs.rsp.toBitVec + 48#64 := addr_disp d.regs.rsp 48
    rw [← ea] at hfs
    sym =>
    kstep
    case h_mem => tactic => exact hfs
    case h_len => tactic => exact Int.toBytes_length _ _
    kstep
    tactic =>
    rename_i v5 _ v3 _ vz _
    have h5 : BitVec.setWidth 64 v5 = 0#64 := by simp (config := { zetaDelta := true })
    have h3 : BitVec.setWidth 64 v3 = 0#64 := by simp (config := { zetaDelta := true })
    have hvz : vz = BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 ↑b.size)) := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
        BitVec.and_self]
    have hS := size_roundtrip b.size hsz
    have hsp : d.regs.rsp.toBitVec - 8#64 + 8#64 = d.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
    by_cases h0 : b.size = 0
    · have hz : (vz == BitVec.zero 64) = true := by
        rw [hvz, beq_iff_eq]
        exact BitVec.eq_of_toNat_eq (hS.trans h0)
      simp only [hz, ↓reduceIte]
      sym =>
      kstep
      tactic =>
      sym =>
      kstep
      tactic =>
      sym =>
      kstep
      tactic =>
      refine .done _ ?_
      refine @sys_call (host rest) image fs may E .mmap _ _ _ ⟨nofun, ?_⟩
      refine ⟨h5, h3, ?_, Or.inl ⟨Or.inl rfl, Or.inl rfl, ?_⟩⟩
      · intro res hres
        refine ⟨(Start.code ++ rest).toExecutable.addrOf 116, retAddr_storeInt hf.cell _, ?_⟩
        intro rcx r11 fl z
        exact map_input_run rest image fs may E _ _ himg b (hf.keeps image rfl hsp (keeps_storeInt _ _ _)) h12
          (fun hn => absurd hres hn) hk
      · intro q hfr0
        have hfr : Fresh image (Mem.storeInt d.dmem (d.regs.rsp.toBitVec - 8#64) 8
            ((Start.code ++ rest).toExecutable.addrOf 116).toBitVec.toInt) q (pageUp 4096) := hfr0
        refine ⟨(Start.code ++ rest).toExecutable.addrOf 116,
          retAddr_fresh (bs := List.replicate (pageUp 4096) (0 : UInt8)) _ hf.cell
            (by rw [List.length_replicate]; have := hfr.2.1; omega)
            (fun i hi => hfr.2.2.1 i (by rw [List.length_replicate] at hi; exact hi)), ?_⟩
        intro rcx r11 fl z
        have hkeep := (keeps_storeInt (d.regs.rsp.toBitVec - 8#64) d.dmem
          ((Start.code ++ rest).toExecutable.addrOf 116).toBitVec.toInt).trans
          (keeps_fresh (bs := List.replicate (pageUp 4096) (0 : UInt8))
            (by rw [List.length_replicate]; have := hfr.2.1; omega)
            fun i hi => hfr.2.2.1 i (by rw [List.length_replicate] at hi; exact hi))
        exact map_input_run rest image fs may E _ _ himg b (hf.keeps image rfl hsp hkeep) h12
          (fun _ => input_empty h0 hS (by have := hfr.2.1; show q.toNat ≤ 2 ^ 63; omega)) hk
    · have hz : (vz == BitVec.zero 64) = false := by
        rw [hvz, beq_eq_false_iff_ne]
        intro he
        have := congrArg BitVec.toNat he
        rw [hS] at this
        exact h0 this
      simp only [hz, Bool.false_eq_true, ↓reduceIte]
      sym =>
      kstep
      tactic =>
      sym =>
      kstep
      tactic =>
      refine .done _ ?_
      refine @sys_call (host rest) image fs may E .mmap _ _ _ ⟨nofun, ?_⟩
      refine ⟨h5, h3, ?_, Or.inr ⟨b, by rw [← hfd], rfl, rfl, ?_, ?_⟩⟩
      · intro res hres
        refine ⟨(Start.code ++ rest).toExecutable.addrOf 116, retAddr_storeInt hf.cell _, ?_⟩
        intro rcx r11 fl z
        exact map_input_run rest image fs may E _ _ himg b (hf.keeps image rfl hsp (keeps_storeInt _ _ _)) h12
          (fun hn => absurd hres hn) hk
      · show (BitVec.ofNat 64 (BitVec.ofNat 64
          (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 ↑b.size))).toNat).toNat).toNat = b.size
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        exact hS
      · intro q tail hfr htl
        have hdl : b.data.toList.length = b.size := by rw [Array.length_toList]; rfl
        refine ⟨(Start.code ++ rest).toExecutable.addrOf 116,
          retAddr_fresh (bs := b.data.toList ++ tail) _ hf.cell
            (by rw [List.length_append, hdl, htl]; have := hfr.2.1; omega)
            (fun i hi => hfr.2.2.1 i (by rw [List.length_append, hdl, htl] at hi; exact hi)), ?_⟩
        intro rcx r11 fl z
        have hkeep := (keeps_storeInt (d.regs.rsp.toBitVec - 8#64) d.dmem
          ((Start.code ++ rest).toExecutable.addrOf 116).toBitVec.toInt).trans
          (keeps_fresh (bs := b.data.toList ++ tail)
            (by rw [List.length_append, hdl, htl]; have := hfr.2.1; omega)
            fun i hi => hfr.2.2.1 i (by rw [List.length_append, hdl, htl] at hi; exact hi))
        exact map_input_run rest image fs may E _ _ himg b (hf.keeps image rfl hsp hkeep) h12
          (fun _ => input_intro image hf hfr htl rfl hsp rfl hS) hk

/-- The eight bytes of the length that `os_fstat` has written at offset 48 of its buffer. -/
theorem hasAt_stat {m : DataMem} {a : BitVec 64} {before sz after : List UInt8} (hb : before.length = 48)
    (hs : sz.length = 8) (ha : after.length = 88) :
    HasAt (Mem.storeBytes m a (before ++ (sz ++ after))) (a + 48#64) sz := by
  intro i hi
  have hlen : (before ++ (sz ++ after)).length = 144 := by
    rw [List.length_append, List.length_append, hb, hs, ha]
  have hk : 48 + i < (before ++ (sz ++ after)).length := by rw [hlen]; omega
  have h := getElem?_storeBytes_in (m := m) (a := a) (bs := before ++ (sz ++ after)) (by rw [hlen]; omega) hk
  have e : a + BitVec.ofNat 64 (48 + i) = a + 48#64 + BitVec.ofNat 64 i := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  have e2 : (before ++ (sz ++ after))[48 + i]? = sz[i]? := by
    rw [List.getElem?_append_right (by omega), hb, Nat.add_sub_cancel_left, List.getElem?_append_left hi]
  rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hi] at e2
  rw [← e, h, e2]

/-- A byte of the 144 at `a` is none of the eight below `a`. -/
theorem buf_not_cell {a x : BitVec 64} (h : (x - a).toNat < 144) : ¬ (x - (a - 8#64)).toNat < 8 := by
  bv_omega

open X86WP.Heap in
/-- **The state when the arguments are read** (directive 85, `_start__parsed`): the stack and the tables
(`Frame`); the text's image has no cell in the 144 bytes at `rsp` (the buffer of `os_fstat`); `r12` is the number
of GiB, at most 65536; `rbx`, when it is not 0, is the address of a name that the process may open (`may`). No
byte of that name, the zero byte counted, is one of the eight bytes below `rsp`, so the return address that the
call of `os_openat` stores there leaves the name as it is. -/
structure Parsed (himg : Heap) (d : MachineData) : Prop extends Frame image himg d where
  bufOff : ∀ x : BitVec 64, (x - d.regs.rsp.toBitVec).toNat < 144 → himg.phys x = none
  gib : d.regs.r12.toNat ≤ 65536
  name : d.regs.rbx.toBitVec ≠ 0#64 → ∃ path : List UInt8, CStr d.dmem d.regs.rbx.toBitVec path ∧ may path ∧
    ∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat ≤ path.length →
      ¬ (x - (d.regs.rsp.toBitVec - 8#64)).toNat < 8

#guard_msgs (drop info) in
/-- 92: after `os_openat`. A failure: the failure line. Else `os_fstat` of the descriptor, then `size_run`. -/
theorem open_run (E : @OsEntries (host rest)) (d : MachineData) (file : OpenFile)
    (himg : X86WP.Heap.Heap) (hp : Parsed image may himg d)
    (hfile : d.regs.rax.toBitVec.msb = false → ∃ b, file = some (d.regs.rax.toBitVec, b) ∧ b.size < 2 ^ 63)
    (hk : ∀ (d' : MachineData) (fd : BitVec 64) (b : ByteArray), Ready image himg b d' →
      Eventually (@sysStep (host rest) image fs may) (@Ended (host rest))
        ⟨⟨d', (Start.code ++ rest).toExecutable.addrOf 140⟩, some (fd, b)⟩) :
    Eventually (@sysStep (host rest) image fs may) (@Ended (host rest))
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 92⟩, file⟩ := by
  have hf := hp.toFrame
  obtain ⟨bs, hl, hfc⟩ := hf.cell.focus
  apply sys_run rest image fs may E
  sym =>
  kstep
  tactic =>
  rename_i vt _
  have hvt : vt = d.regs.rax.toBitVec := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.and_self]
  by_cases hneg : d.regs.rax.toBitVec.msb = true
  · simp only [hvt, hneg, ↓reduceIte]
    exact .done _ (die_no_open rest image fs may E _ _ hf.cell)
  · simp only [hvt, hneg, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨b, rfl, hsz⟩ := hfile (by simpa using hneg)
    have hsp : d.regs.rsp.toBitVec - 8#64 + 8#64 = d.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
    sym =>
    kstep
    tactic =>
    refine .done _ ?_
    refine @sys_call (host rest) image fs may E .fstat _ _ _ ⟨nofun, ?_⟩
    refine ⟨b, rfl, ?_, ?_⟩
    · intro res hres
      refine ⟨(Start.code ++ rest).toExecutable.addrOf 98, retAddr_storeInt hf.cell _, ?_⟩
      intro rcx r11 fl z
      exact size_run rest image fs may E _ _ b himg (hf.keeps image rfl hsp (keeps_storeInt _ _ _)) hp.gib rfl hsz
        (fun h => by rw [show (back _ res _ rcx r11 fl z).regs.rax.toBitVec = res from rfl, hres] at h; cases h)
        (hk · _ b)
    · intro before after hb ha
      have hlen : (before ++ (Int.toBytes 8 (b.size : Int) ++ after)).length = 144 := by
        rw [List.length_append, List.length_append, hb, Int.toBytes_length, ha]
      refine ⟨(Start.code ++ rest).toExecutable.addrOf 98,
        retAddr_out (b := d.regs.rsp.toBitVec) (bs := before ++ (Int.toBytes 8 (b.size : Int) ++ after)) _
          hf.cell (by rw [hlen]; omega) (fun i hi => by rw [hlen]; exact cell_not_at hi (by omega)), ?_⟩
      intro rcx r11 fl z
      refine size_run rest image fs may E _ _ b himg ⟨hf.df, ?_, ?_, ?_, ?_, ?_⟩ hp.gib rfl hsz
        (fun _ => ?_) (hk · _ b)
      · exact hsp ▸ hf.aligned
      · show Cell (Mem.storeBytes _ _ _) (d.regs.rsp.toBitVec - 8#64 + 8#64 - 8#64)
        rw [sub_add_sub]
        exact hf.cell.storeInt.storeBytes
      · show ∀ x : BitVec 64, (x - (d.regs.rsp.toBitVec - 8#64 + 8#64 - 8#64)).toNat < 8 → ¬ image x.toNat
        rw [sub_add_sub]
        exact hf.cellApart
      · refine kmatches_agree hf.tablesIn fun x c hc => ?_
        refine (getElem?_storeBytes_out (by rw [hlen]; omega) fun hx => ?_).trans
          (getElem?_storeInt_out (by omega) fun hx => ?_)
        · rw [hlen] at hx
          rw [hp.bufOff x hx] at hc
          cases hc
        · rw [hf.tablesOff x hx] at hc
          cases hc
      · show ∀ x : BitVec 64, (x - (d.regs.rsp.toBitVec - 8#64 + 8#64 - 8#64)).toNat < 8 → himg.phys x = none
        rw [sub_add_sub]
        exact hf.tablesOff
      · show HasAt (Mem.storeBytes _ d.regs.rsp.toBitVec _) (d.regs.rsp.toBitVec - 8#64 + 8#64 + 48#64) _
        rw [hsp]
        exact hasAt_stat hb (Int.toBytes_length _ _) ha

#guard_msgs (drop info) in
/-- 85 (`_start__parsed`): no file was named: the failure line. Else `os_openat`, then `open_run`. -/
theorem parsed_run (E : @OsEntries (host rest)) (d : MachineData) (file : OpenFile)
    (himg : X86WP.Heap.Heap) (hp : Parsed image may himg d)
    (hk : ∀ (d' : MachineData) (fd : BitVec 64) (b : ByteArray), Ready image himg b d' →
      Eventually (@sysStep (host rest) image fs may) (@Ended (host rest))
        ⟨⟨d', (Start.code ++ rest).toExecutable.addrOf 140⟩, some (fd, b)⟩) :
    Eventually (@sysStep (host rest) image fs may) (@Ended (host rest))
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 85⟩, file⟩ := by
  have hf := hp.toFrame
  obtain ⟨bs, hl, hfc⟩ := hf.cell.focus
  have hsp : d.regs.rsp.toBitVec - 8#64 + 8#64 = d.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
  apply sys_run rest image fs may E
  sym =>
  kstep
  tactic =>
  sym =>
  kstep
  tactic =>
  rename_i vz _
  have hvz : vz = d.regs.rbx.toBitVec := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.and_self]
  by_cases h0 : (vz == BitVec.zero 64) = true
  · simp only [h0, ↓reduceIte]
    exact .done _ (die_no_file rest image fs may E _ _ hf.cell)
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    -- the file's name, in the memory that holds the return address of the call
    obtain ⟨path, hc, hmay, hoff⟩ := hp.name fun hz => h0 (by rw [hvz, hz]; rfl)
    have hname : ∀ v : Int, d.regs.rbx.toBitVec ≠ 0#64 → ∃ path : List UInt8,
        CStr (Mem.storeInt d.dmem (d.regs.rsp.toBitVec - 8#64) 8 v) d.regs.rbx.toBitVec path ∧ may path ∧
        ∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat ≤ path.length →
          ¬ (x - (d.regs.rsp.toBitVec - 8#64 + 8#64 - 8#64)).toNat < 8 :=
      fun v _ => ⟨path, hc.storeInt hoff, hmay, by rw [sub_add_sub]; exact hoff⟩
    sym =>
    kstep
    tactic =>
    refine .done _ ?_
    refine @sys_call (host rest) image fs may E .openat _ _ _
      ⟨fun _ => ⟨path, hc.storeInt hoff, hmay⟩,
        (show (18446744073709551516#64 : BitVec 64).toInt = -100 by decide),
        by simp (config := { zetaDelta := true }), path,
        hc.storeInt hoff, ?_, ?_⟩
    · intro res hres
      refine ⟨(Start.code ++ rest).toExecutable.addrOf 92, retAddr_storeInt hf.cell _, ?_⟩
      intro rcx r11 fl z
      refine open_run rest image fs may E _ _ himg
        ⟨hf.keeps image rfl hsp (keeps_storeInt _ _ _), ?_, hp.gib, hname _⟩
        (fun h => by rw [show (back _ res _ rcx r11 fl z).regs.rax.toBitVec = res from rfl, hres] at h; cases h) hk
      show ∀ x : BitVec 64, (x - (d.regs.rsp.toBitVec - 8#64 + 8#64)).toNat < 144 → himg.phys x = none
      rw [hsp]
      exact hp.bufOff
    · intro res b hres hsz _
      refine ⟨(Start.code ++ rest).toExecutable.addrOf 92, retAddr_storeInt hf.cell _, ?_⟩
      intro rcx r11 fl z
      refine open_run rest image fs may E _ _ himg
        ⟨hf.keeps image rfl hsp (keeps_storeInt _ _ _), ?_, hp.gib, hname _⟩
        (fun _ => ⟨b, rfl, hsz⟩) hk
      show ∀ x : BitVec 64, (x - (d.regs.rsp.toBitVec - 8#64 + 8#64)).toNat < 144 → himg.phys x = none
      rw [hsp]
      exact hp.bufOff

/-- A run of the checked step of the program, continued from its end states, is a run of the process. -/
theorem sys_of_checked (E : @OsEntries (host rest)) {Rd Wr : Nat → Prop} {Ex : Std.Rco Int64 → Prop}
    {Q : MachineState → Prop} {s : MachineState} {file : OpenFile} {post : Proc → Prop}
    (h : Eventually (V2.step1P Rd Wr Ex (@Host.exe (host rest))) Q s)
    (hQ : ∀ m, Q m → Eventually (@sysStep (host rest) image fs may) post ⟨m, file⟩) :
    Eventually (@sysStep (host rest) image fs may) post ⟨s, file⟩ :=
  @sys_of_step1 (host rest) image fs may E _ _ _ _ (eventually_step1_of_checked h) hQ

/-- A length plus 4095 without its low 12 bits is the length of its pages. -/
theorem round_page (x : BitVec 64) (h : x.toNat ≤ 2 ^ 63) :
    ((4095#64 + x) - ((4095#64 + x) &&& 4095#64)).toNat = pageUp x.toNat := by
  have h1 : (4095#64 + x).toNat = (4095 + x.toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_add]
    rfl
  have h2 : ((4095#64 + x) &&& 4095#64).toNat = (4095#64 + x).toNat % 4096 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 12
  rw [BitVec.toNat_sub, h2, h1]
  unfold pageUp
  omega

open X86WP.Heap in
/-- **The state between the two calls and at the second** (directives 152 to 175): the stack and the tables
(`Frame`); `rbx`, `rbp` the input's address and length; `r12`, `r13` the work region, which holds the bytes `w`
that the first call left and is apart from the eight bytes below `rsp`, from the text's image and from the binary's
own image. Nothing is said of the input's bytes: the second call is not handed them. -/
structure Folding (himg : Heap) (b : ByteArray) (w : List (BitVec 8)) (d : MachineData) : Prop
    extends Frame image himg d where
  inLen : d.regs.rbp.toNat = b.size
  inOk : d.regs.rbx.toBitVec.toNat + b.size ≤ 2 ^ 64
  wlen : w.length = d.regs.r13.toNat
  work : (rwBlock d.regs.r12.toBitVec w).KMatches d.dmem
  workOk : d.regs.r12.toBitVec.toNat + d.regs.r13.toNat ≤ 2 ^ 64
  workStack : ∀ x : BitVec 64, (x - d.regs.r12.toBitVec).toNat < d.regs.r13.toNat →
    ¬ (x - (d.regs.rsp.toBitVec - 8#64)).toNat < 8
  workTables : ∀ x : BitVec 64, (x - d.regs.r12.toBitVec).toNat < d.regs.r13.toNat → himg.phys x = none
  workApart : ∀ x : BitVec 64, (x - d.regs.r12.toBitVec).toNat < d.regs.r13.toNat → ¬ image x.toNat

/-- The state's flags and vector registers do not matter. -/
theorem Folding.congr {himg : X86WP.Heap.Heap} {b : ByteArray} {w : List (BitVec 8)} {d d' : MachineData}
    (h : Folding image himg b w d) (hdf : d'.df = d.df) (hregs : d'.regs = d.regs) (hmem : d'.dmem = d.dmem) :
    Folding image himg b w d' := by
  obtain ⟨r, z, st, f, m⟩ := d
  obtain ⟨r', z', st', f', m'⟩ := d'
  dsimp only at hdf hregs hmem
  subst hdf hregs hmem
  exact ⟨⟨h.df, h.aligned, h.cell, h.cellApart, h.tablesIn, h.tablesOff⟩, h.inLen, h.inOk, h.wlen, h.work,
    h.workOk, h.workStack, h.workTables, h.workApart⟩

/-- **After the input's pages were given back** (`os_madvise` with the advice 4 over `n` bytes at `rbx`, a range
apart from the text's image and from the work region): the state is as before. -/
theorem Folding.given {himg : X86WP.Heap.Heap} {b : ByteArray} {w : List (BitVec 8)} {d d' : MachineData}
    {v : Int} {n : Nat} (h : Folding image himg b w d) (hdf : d'.df = d.df)
    (hregs : d'.regs.rsp.toBitVec = d.regs.rsp.toBitVec ∧ d'.regs.rbx = d.regs.rbx ∧ d'.regs.rbp = d.regs.rbp ∧
      d'.regs.r12 = d.regs.r12 ∧ d'.regs.r13 = d.regs.r13)
    (hg : GivenBack (Mem.storeInt d.dmem (d.regs.rsp.toBitVec - 8#64) 8 v) d.regs.rbx.toBitVec n d'.dmem)
    (htab : ∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < n → himg.phys x = none)
    (hwork : ∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < n →
      ¬ (x - d.regs.r12.toBitVec).toNat < d.regs.r13.toNat) :
    Folding image himg b w d' := by
  obtain ⟨hsp, hbx, hbp, h12, h13⟩ := hregs
  have hmem : ∀ x : BitVec 64, ¬ (x - d.regs.rbx.toBitVec).toNat < n →
      ¬ (x - (d.regs.rsp.toBitVec - 8#64)).toNat < 8 → d'.dmem[x]? = d.dmem[x]? :=
    fun x h1 h2 => (hg.2 x h1).trans (getElem?_storeInt_out (by omega) h2)
  refine ⟨⟨hdf.trans h.df, hsp ▸ h.aligned, ?_, ?_, ?_, ?_⟩, hbp ▸ h.inLen, hbx ▸ h.inOk, h13 ▸ h.wlen, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [hsp]
    exact fun i hi => (hg.1 _).mpr (mem_storeInt (h.cell i hi))
  · rw [hsp]
    exact h.cellApart
  · refine kmatches_agree h.tablesIn fun x c hc => hmem x (fun hx => ?_) fun hx => ?_
    · rw [htab x hx] at hc
      cases hc
    · rw [h.tablesOff x hx] at hc
      cases hc
  · rw [hsp]
    exact h.tablesOff
  · rw [h12]
    refine kmatches_agree h.work fun x c hc => ?_
    obtain ⟨hi, -⟩ := block_some hc
    rw [h.wlen] at hi
    exact hmem x (fun hx => hwork x hx hi) (h.workStack x hi)
  · rw [h12, h13]
    exact h.workOk
  · rw [h12, h13, hsp]
    exact h.workStack
  · rw [h12, h13]
    exact h.workTables
  · rw [h12, h13]
    exact h.workApart

#guard_msgs (drop info) in
open X86WP.Heap in
/-- 168 (`_start__fold`): the call of `cl_fold`, then the answer. -/
theorem fold_run (E : @OsEntries (host rest)) {code ro : Program} {k0 k1 : Nat}
    (himage : ∀ x : Nat, @V2.CodeSet (host rest) code k0 x → image x)
    {P : Strong.CallArgs → List (BitVec 8) → Prop}
    (hfold : @Strong.FoldStepAt (host rest) P (@Strong.FoldConcl Strong.ClaimAcc code ro (host rest)) code ro
      k0 k1)
    (d : MachineData) (fd : BitVec 64) (b : ByteArray) (himg : X86WP.Heap.Heap) (w : List (BitVec 8))
    (hI : (@textImage (host rest) code ro k0 k1).holds himg)
    (hP : P ⟨d.regs.rbx.toBitVec, b, d.regs.r12.toBitVec, d.regs.r13.toNat⟩ w)
    (hfo : Folding image himg b w d) :
    Eventually (@sysStep (host rest) image fs may) (@Ended (host rest))
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 168⟩, some (fd, b)⟩ := by
  obtain ⟨bs, hl, hf⟩ := hfo.cell.focus
  apply sys_run rest image fs may E
  sym =>
  kstep
  tactic =>
  sym =>
  kstep
  tactic =>
  refine .done _ ?_
  have hwo : d.regs.r13.toNat ≤ 2 ^ 64 := by have := hfo.workOk; omega
  refine sys_of_checked rest image fs may E
    (hfold ⟨d.regs.rbx.toBitVec, b, d.regs.r12.toBitVec, d.regs.r13.toNat⟩ w X86WP.Heap.emp
      ((Start.code ++ rest).toExecutable.addrOf 176) _ hP hfo.wlen ⟨?_, hfo.df, ?_⟩
      ⟨rfl, hfo.inLen, rfl, rfl, hfo.inOk, hfo.workOk, Nat.zero_le _⟩ ?_) ?_
  · show (d.regs.rsp.toBitVec - 8#64).toNat % 16 = 8
    have := hfo.aligned
    bv_omega
  · obtain ⟨h, hh, hkm, hcells⟩ := @satisfies_callPreFold (host rest) code ro k0 k1
      ⟨d.regs.rbx.toBitVec, b, d.regs.r12.toBitVec, d.regs.r13.toNat⟩ w himg d.dmem hI hfo.tablesIn hfo.work
      hfo.wlen hwo hfo.workTables
    refine call_mem _ hfo.cell (satisfies_without hh hkm fun x hx => ?_)
    apply Classical.byContradiction
    intro hne
    rcases hcells x hne with h2 | h3
    · exact hfo.workStack x h2 hx
    · exact h3 (hfo.tablesOff x hx)
  · intro x hx hcs
    have himg' := himage x hcs
    rcases hx with hw | hs
    · exact not_image_of_inBlock image hwo hfo.workApart hw himg'
    · refine not_image_of_inBlock image (n := 8) (by omega) (fun y hy => hfo.cellApart y ?_) hs himg'
      have e : d.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 STACK_ROOM = d.regs.rsp.toBitVec - 8#64 := by
        simp [STACK_ROOM]
      rw [← e]
      exact hy
  · rintro ⟨s, pc⟩ ⟨hpc, hret, hkept, h4, hclaim⟩
    dsimp only at hpc
    subst hpc
    refine answer_run rest image fs may E s _ ?_ fun h0 => ⟨fd, b, rfl, hclaim (BitVec.eq_of_toNat_eq h0)⟩
    rw [hret.1]
    show Cell s.dmem (d.regs.rsp.toBitVec - 8#64 + 8#64 - 8#64)
    rw [sub_add_sub]
    intro i hi
    exact (hkept _).mpr (mem_storeInt (hfo.cell i hi))

#guard_msgs (drop info) in
/-- 166: after the `os_madvise` that gives the input's pages back. A failure: the failure line. Else
`fold_run`. -/
theorem after_give_run (E : @OsEntries (host rest)) {code ro : Program} {k0 k1 : Nat}
    (himage : ∀ x : Nat, @V2.CodeSet (host rest) code k0 x → image x)
    {P : Strong.CallArgs → List (BitVec 8) → Prop}
    (hfold : @Strong.FoldStepAt (host rest) P (@Strong.FoldConcl Strong.ClaimAcc code ro (host rest)) code ro
      k0 k1)
    (d : MachineData) (fd : BitVec 64) (b : ByteArray) (himg : X86WP.Heap.Heap) (w : List (BitVec 8))
    (hI : (@textImage (host rest) code ro k0 k1).holds himg)
    (hP : P ⟨d.regs.rbx.toBitVec, b, d.regs.r12.toBitVec, d.regs.r13.toNat⟩ w)
    (hfo : Folding image himg b w d) :
    Eventually (@sysStep (host rest) image fs may) (@Ended (host rest))
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 166⟩, some (fd, b)⟩ := by
  apply sys_run rest image fs may E
  sym =>
  kstep
  tactic =>
  rename_i vt _
  have hvt : vt = d.regs.rax.toBitVec := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.and_self]
  by_cases hneg : d.regs.rax.toBitVec.msb = true
  · simp only [hvt, hneg, ↓reduceIte]
    exact .done _ (die_no_give_back rest image fs may E _ _ hfo.cell)
  · simp only [hvt, hneg, Bool.false_eq_true, ↓reduceIte]
    exact .done _ (fold_run rest image fs may E himage hfold _ fd b himg w hI hP (hfo.congr image rfl rfl rfl))

#guard_msgs (drop info) in
open X86WP.Heap in
/-- 140, without `--one-call`: the call of `cl_parse`. Its answer 0: the failure line. Another answer than 4: that
answer. The answer 4: the input's pages are given back (unless the input is empty), then `fold_run`. -/
theorem two_call_run (E : @OsEntries (host rest)) {code ro : Program} {k0 k1 : Nat}
    (hcode : @Code (host rest) code k0) (hro : @Code (host rest) ro k1)
    (himage : ∀ x : Nat, @V2.CodeSet (host rest) code k0 x → image x)
    (htwo : Strong.TwoStepStatementOf code ro) (h64 : System.Platform.numBits = 64)
    (d : MachineData) (fd : BitVec 64) (b : ByteArray) (himg : X86WP.Heap.Heap)
    (hI : (@textImage (host rest) code ro k0 k1).holds himg)
    (hr : Ready image himg b d) (h15 : d.regs.r15.toBitVec = 0#64) :
    Eventually (@sysStep (host rest) image fs may) (@Ended (host rest))
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 140⟩, some (fd, b)⟩ := by
  letI : Host := host rest
  obtain ⟨P, hparse, hfold⟩ := htwo.2.2.2.1 h64 k0 k1 hcode hro
  obtain ⟨bs, hl, hf⟩ := hr.cell.focus
  apply sys_run rest image fs may E
  sym =>
  kstep
  tactic =>
  rename_i _ _ _ _ vz _
  have hvz : vz = d.regs.r15.toBitVec := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.and_self]
  have hz : (vz == BitVec.zero 64) = true := by
    rw [hvz, h15]
    rfl
  simp only [hz, ↓reduceIte]
  sym =>
  kstep
  tactic =>
  sym =>
  kstep
  tactic =>
  refine .done _ ?_
  have hio : b.size ≤ 2 ^ 64 := by have := hr.inOk; have := le_pageUp b.size; omega
  have hio' : d.regs.rbx.toBitVec.toNat + b.size ≤ 2 ^ 64 := by
    have := hr.inOk; have := le_pageUp b.size; omega
  have hpg : ∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < b.size →
      (x - d.regs.rbx.toBitVec).toNat < pageUp b.size := fun x hx => Nat.lt_of_lt_of_le hx (le_pageUp _)
  have hwo : d.regs.r13.toNat ≤ 2 ^ 64 := by have := hr.workOk; omega
  refine sys_of_checked rest image fs may E
    (hparse ⟨d.regs.rbx.toBitVec, b, d.regs.r12.toBitVec, d.regs.r13.toNat⟩ X86WP.Heap.emp
      ((Start.code ++ rest).toExecutable.addrOf 152) _ ⟨?_, hr.df, ?_⟩
      ⟨rfl, hr.inLen, rfl, rfl, hio', hr.workOk, Nat.zero_le _⟩ ?_) ?_
  · show (d.regs.rsp.toBitVec - 8#64).toNat % 16 = 8
    have := hr.aligned
    bv_omega
  · obtain ⟨h, hh, hkm, hcells⟩ := @satisfies_callPre (host rest) code ro k0 k1
      ⟨d.regs.rbx.toBitVec, b, d.regs.r12.toBitVec, d.regs.r13.toNat⟩ himg d.dmem hI hr.tablesIn hr.input hr.work
      hio hwo (fun x hx => hr.workIn x (hpg x hx)) (fun x hx => hr.inTables x (hpg x hx)) hr.workTables
    refine call_mem _ hr.cell (satisfies_without hh hkm fun x hx => ?_)
    apply Classical.byContradiction
    intro hne
    rcases hcells x hne with h1 | h2 | h3
    · exact hr.inStack x (hpg x h1) hx
    · exact hr.workStack x h2 hx
    · exact h3 (hr.tablesOff x hx)
  · intro x hx hcs
    have himg' := himage x hcs
    rcases hx with hw | hs
    · exact not_image_of_inBlock image hwo hr.workApart hw himg'
    · refine not_image_of_inBlock image (n := 8) (by omega) (fun y hy => hr.cellApart y ?_) hs himg'
      have e : d.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 STACK_ROOM = d.regs.rsp.toBitVec - 8#64 := by
        simp [STACK_ROOM]
      rw [← e]
      exact hy
  · rintro ⟨s, pc⟩ ⟨hpc, ⟨w, hwl, hret, hP⟩, hkept, h1, h4⟩
    dsimp only at hpc hwl hret hP hkept h1 h4
    subst hpc
    -- the state after the return, in the registers of the state before the call
    have ersp : s.regs.rsp.toBitVec = d.regs.rsp.toBitVec := by
      rw [hret.1]
      exact BitVec.sub_add_cancel _ _
    obtain ⟨ebx, ebp, e12, e13, -, -⟩ := hret.2.2.1
    have ebx' : s.regs.rbx = d.regs.rbx := ebx
    have ebp' : s.regs.rbp = d.regs.rbp := ebp
    have e12' : s.regs.r12 = d.regs.r12 := e12
    have e13' : s.regs.r13 = d.regs.r13 := e13
    obtain ⟨hwk, htab⟩ := @parse_ret_facts (host rest) code ro k0 k1 _ w himg _ _ s hI (by rw [hwl]; exact hwo) hret
    have hfo : Folding image himg b w s := by
      refine ⟨⟨hret.2.1, ersp ▸ hr.aligned, ?_, ?_, htab, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [ersp]
        exact fun i hi => (hkept _).mpr (mem_storeInt (hr.cell i hi))
      · rw [ersp]
        exact hr.cellApart
      · rw [ersp]
        exact hr.tablesOff
      · rw [ebp']
        exact hr.inLen
      · rw [ebx']
        exact hio'
      · rw [e13']
        exact hwl
      · rw [e12']
        exact hwk
      · rw [e12', e13']
        exact hr.workOk
      · rw [e12', e13', ersp]
        exact hr.workStack
      · rw [e12', e13']
        exact hr.workTables
      · rw [e12', e13']
        exact hr.workApart
    obtain ⟨bs', hl', hf'⟩ := hfo.cell.focus
    apply sys_run rest image fs may E
    sym =>
    kstep
    tactic =>
    rename_i vt _
    have hvt : vt = s.regs.rax.toBitVec := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
        BitVec.and_self]
    by_cases h0 : s.regs.rax.toBitVec = 0#64
    · have hz0 : (vt == BitVec.zero 64) = true := by
        rw [hvt, h0]
        rfl
      simp only [hz0, ↓reduceIte]
      exact .done _ (die_parse_accept rest image fs may E _ _ hfo.cell)
    · have hz0 : (vt == BitVec.zero 64) = false := by
        rw [hvt]
        exact beq_eq_false_iff_ne.mpr h0
      simp only [hz0, Bool.false_eq_true, ↓reduceIte]
      sym =>
      kstep
      tactic =>
      rename_i vc stc
      have hvc : vc = s.regs.rax.toBitVec - 4#64 := by
        simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      by_cases h4eq : s.regs.rax.toBitVec = 4#64
      · have hz4 : (!(vc == BitVec.zero 64)) = false := by
          rw [hvc, h4eq]
          rfl
        simp only [hz4, Bool.false_eq_true, ↓reduceIte]
        have hPw := hP h4eq
        sym =>
        kstep
        tactic =>
        rename_i vb _
        have hvb : vb = s.regs.rbp.toBitVec := by
          simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
            BitVec.and_self]
        have hPw' : P ⟨s.regs.rbx.toBitVec, b, s.regs.r12.toBitVec, s.regs.r13.toNat⟩ w := by
          rw [ebx', e12', e13']
          exact hPw
        by_cases hb0 : b.size = 0
        · have hzb : (vb == BitVec.zero 64) = true := by
            rw [hvb, beq_iff_eq]
            exact BitVec.eq_of_toNat_eq (hfo.inLen.trans hb0)
          simp only [hzb, ↓reduceIte]
          exact .done _ (fold_run rest image fs may E himage hfold _ fd b himg w hI hPw' (hfo.congr image rfl rfl rfl))
        · have hzb : (vb == BitVec.zero 64) = false := by
            rw [hvb, beq_eq_false_iff_ne]
            intro he
            have := congrArg BitVec.toNat he
            exact hb0 (hfo.inLen.symm.trans this)
          simp only [hzb, Bool.false_eq_true, ↓reduceIte]
          sym =>
          kstep
          tactic =>
          rename_i _ _ _ _ vs _ _
          have hvs : vs = (4095#64 + s.regs.rbp.toBitVec) - ((4095#64 + s.regs.rbp.toBitVec) &&& 4095#64) := by
            simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
          have hN : vs.toNat = pageUp b.size := by
            have hle : s.regs.rbp.toBitVec.toNat ≤ 2 ^ 63 := by
              have h1 : s.regs.rbp.toBitVec.toNat = b.size := hfo.inLen
              have := hr.inOk
              have := le_pageUp b.size
              omega
            rw [hvs, round_page _ hle]
            exact congrArg pageUp hfo.inLen
          refine .done _ ?_
          refine @sys_call (host rest) image fs may E .madvise _ _ _ ⟨nofun, ?_⟩
          refine Or.inr ⟨rfl, ?_⟩
          intro res mem hg
          have hcellOut : ∀ i, i < 8 →
              ¬ (s.regs.rsp.toBitVec - 8#64 + BitVec.ofNat 64 i - s.regs.rbx.toBitVec).toNat < vs.toNat := by
            intro i hi hx
            rw [hN, ebx', ersp] at hx
            exact hr.inStack _ hx (by rw [sub_add_ofNat (by omega)]; exact hi)
          refine ⟨(Start.code ++ rest).toExecutable.addrOf 166,
            retAddr_agree _ hfo.cell (fun i hi => hg.2 _ (hcellOut i hi)), ?_⟩
          intro rcx r11 fl z
          refine after_give_run rest image fs may E himage hfold _ fd b himg w hI hPw'
            (hfo.given image (n := pageUp b.size)
              (v := ((Start.code ++ rest).toExecutable.addrOf 166).toBitVec.toInt) rfl
              ⟨BitVec.sub_add_cancel _ _, rfl, rfl, rfl, rfl⟩ ?_ ?_ ?_)
          · have hg' : GivenBack (Mem.storeInt s.dmem (s.regs.rsp.toBitVec - 8#64) 8
                ((Start.code ++ rest).toExecutable.addrOf 166).toBitVec.toInt) s.regs.rbx.toBitVec vs.toNat mem := hg
            rw [hN] at hg'
            exact hg'
          · rw [ebx']
            exact hr.inTables
          · rw [ebx', e12', e13']
            exact hr.workIn
      · have hz4 : (!(vc == BitVec.zero 64)) = true := by
          rw [hvc, Bool.not_eq_true', beq_eq_false_iff_ne]
          intro he
          apply h4eq
          have he' : s.regs.rax.toBitVec - 4#64 = 0#64 := he
          bv_omega
        simp only [hz4, ↓reduceIte]
        exact .done _ (answer_run rest image fs may E _ _ hfo.cell fun hn => absurd (h0 (BitVec.eq_of_toNat_eq hn)) id)

/-- 140: the state is `Ready`: the call of `cl_check` with `--one-call`, the two calls without. -/
theorem ready_run (E : @OsEntries (host rest)) {code ro : Program} {k0 k1 : Nat}
    (hcode : @Code (host rest) code k0) (hro : @Code (host rest) ro k1)
    (himage : ∀ x : Nat, @V2.CodeSet (host rest) code k0 x → image x)
    (hacc : Strong.AcceptStatementOf code ro) (htwo : Strong.TwoStepStatementOf code ro)
    (h64 : System.Platform.numBits = 64)
    (d : MachineData) (fd : BitVec 64) (b : ByteArray) (himg : X86WP.Heap.Heap)
    (hI : (@textImage (host rest) code ro k0 k1).holds himg) (hr : Ready image himg b d) :
    Eventually (@sysStep (host rest) image fs may) (@Ended (host rest))
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 140⟩, some (fd, b)⟩ := by
  by_cases h15 : d.regs.r15.toBitVec = 0#64
  · exact two_call_run rest image fs may E hcode hro himage htwo h64 d fd b himg hI hr h15
  · exact one_call_run rest image fs may E hcode hro himage hacc h64 d fd b himg hI hr h15

/-- **From the directive `_start__parsed` (85), where the arguments are read, every run of the process ends at
`os_exit`** with one of the four answers or 125 in `rdi`, and with 0 only if con-leche's pure checker, with its own
prelude and pin list and the `And` pin test, accepts the bytes of the file the process has opened. -/
theorem parsed_ends (E : @OsEntries (host rest)) {code ro : Program} {k0 k1 : Nat}
    (hcode : @Code (host rest) code k0) (hro : @Code (host rest) ro k1)
    (himage : ∀ x : Nat, @V2.CodeSet (host rest) code k0 x → image x)
    (hacc : Strong.AcceptStatementOf code ro) (htwo : Strong.TwoStepStatementOf code ro)
    (h64 : System.Platform.numBits = 64)
    (d : MachineData) (file : OpenFile) (himg : X86WP.Heap.Heap)
    (hI : (@textImage (host rest) code ro k0 k1).holds himg) (hp : Parsed image may himg d) :
    Eventually (@sysStep (host rest) image fs may) (@Ended (host rest))
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 85⟩, file⟩ :=
  parsed_run rest image fs may E d file himg hp fun d' fd b hr =>
    ready_run rest image fs may E hcode hro himage hacc htwo h64 d' fd b himg hI hr

end ConLecheX86.Start
