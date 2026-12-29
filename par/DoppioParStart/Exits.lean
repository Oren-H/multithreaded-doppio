import DoppioParStart.State
import Doppio.Start.Fail
import Kraken.Tactics
import Kraken.X64.Sep

/-!
# The ends of the parent

The release's `Doppio/Start/Fail.lean` for the start code of `doppio-par`: the same lemmas with the same proofs, at the numbers
of the directives of this text. Three failures are new: a fork that failed, a `wait4` that failed, a child that did not leave
an answer.

* `die_run` and the thirteen `die_*`: a failure prints three lines and exits with 125.
* `answer_run` (181, `_start__answer`): the answer's line and the exit with the answer.
-/

open Kraken.X64

namespace Doppio.Par.Fork

open Kraken (WellFormedLayout Labels)
open ConLecheX86.Check ConLecheX86.Start
open Std Std.ExtHashMap

variable (rest : Program) [L : WellFormedLayout (Text.Start.code ++ rest)] (image : Nat → Prop)
  (isFile : ZeroMeans)

/-- A label takes no bytes: it is at the address of the directive behind it. -/
theorem label_place {n : Nat} {s : String} (hl : (Text.Start.code ++ rest)[n]? = some (.label s)) :
    (Text.Start.code ++ rest).toExecutable.addrOf n = (Text.Start.code ++ rest).toExecutable.addrOf (n + 1) := by
  have hs : L.toLayout.size n = 0 := by
    unfold Kraken.Layout.size
    rw [hl]
  have hp : (Text.Start.code ++ rest).toExecutable.program[n]? = some ⟨.label s, 0⟩ := by
    simp only [Kraken.Layout.apply, List.getElem?_mapIdx, hl, Option.map_some, hs]
  rw [Kraken.Executable.addrOf_succ _ hp]
  exact (Int64.add_zero _).symm

/-- A run of Kraken's step that ends where runs of the process go on is a run of the process. -/
theorem sys_run (E : @OsEntries (host rest)) {s : MachineState} {inp : Option Input} {post : Proc → Prop}
    (h : Eventually (step1 (Text.Start.code ++ rest).toExecutable)
      (fun m => Eventually (@sysStep (host rest) image) post ⟨m, inp⟩) s) :
    Eventually (@sysStep (host rest) image) post ⟨s, inp⟩ :=
  @sys_of_step1 (host rest) image E _ s inp post h fun _ hm => hm

set_option maxRecDepth 100000 in
/-- `_start__die` is the directive 334 of the program. -/
theorem lbl_die : @Labels.label! (Text.Start.code ++ rest).toExecutable.labels "_start__die" =
    (Text.Start.code ++ rest).toExecutable.addrOf 334 :=
  Labels.label!_of_label? (Kraken.label?_eq_some_addrOf rfl)

#guard_msgs (drop info) in
/-- 347: `movl $125, %edi; callq os_exit`. -/
theorem die_exit (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) :
    Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 347⟩, inp⟩ := by
  obtain ⟨bs, hl, hf⟩ := hc.focus
  apply sys_run rest image E
  sym =>
  kstep
  tactic =>
  exact .done _ (.done _ ⟨rfl, Or.inr rfl, fun h => absurd h not_125⟩)

#guard_msgs (drop info) in
/-- 343: the usage line, then `die_exit`. -/
theorem die_usage (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) :
    Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 343⟩, inp⟩ := by
  obtain ⟨bs, hl, hf⟩ := hc.focus
  apply sys_run rest image E
  sym =>
  kstep
  tactic =>
  refine .done _ ?_
  refine @sys_call (host rest) image E .write _ _ _ ?_
  intro res
  refine ⟨(Text.Start.code ++ rest).toExecutable.addrOf 347, retAddr_storeInt hc _, ?_⟩
  intro rcx r11 fl z
  exact die_exit rest image isFile E _ inp (cell_back hc)

#guard_msgs (drop info) in
/-- 339: the reason, then `die_usage`. -/
theorem die_why (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) :
    Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 339⟩, inp⟩ := by
  obtain ⟨bs, hl, hf⟩ := hc.focus
  apply sys_run rest image E
  sym =>
  kstep
  tactic =>
  refine .done _ ?_
  refine @sys_call (host rest) image E .write _ _ _ ?_
  intro res
  refine ⟨(Text.Start.code ++ rest).toExecutable.addrOf 343, retAddr_storeInt hc _, ?_⟩
  intro rcx r11 fl z
  exact die_usage rest image isFile E _ inp (cell_back hc)

#guard_msgs (drop info) in
/-- 334 (`_start__die`): "doppio: ", then `die_why`. Every failure of the start code ends here: three lines on the
standard error and the exit status 125. -/
theorem die_run (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) :
    Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 334⟩, inp⟩ := by
  obtain ⟨bs, hl, hf⟩ := hc.focus
  apply sys_run rest image E
  sym =>
  kstep
  tactic =>
  refine .done _ ?_
  refine @sys_call (host rest) image E .write _ _ _ ?_
  intro res
  refine ⟨(Text.Start.code ++ rest).toExecutable.addrOf 339, retAddr_storeInt hc _, ?_⟩
  intro rcx r11 fl z
  exact die_why rest image isFile E _ inp (cell_back hc)

#guard_msgs (drop info) in
/-- 286 (`_start__no_map`): the reason's address and length, then `die_run`. -/
theorem die_no_map (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) :
    Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 286⟩, inp⟩ := by
  apply sys_run rest image E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image isFile E _ inp hc)

#guard_msgs (drop info) in
/-- 290 (`_start__bad_number`): the reason's address and length, then `die_run`. -/
theorem die_bad_number (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) :
    Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 290⟩, inp⟩ := by
  apply sys_run rest image E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image isFile E _ inp hc)

#guard_msgs (drop info) in
/-- 294 (`_start__unknown`): the reason's address and length, then `die_run`. -/
theorem die_unknown (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) :
    Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 294⟩, inp⟩ := by
  apply sys_run rest image E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image isFile E _ inp hc)

#guard_msgs (drop info) in
/-- 298 (`_start__no_file`): the reason's address and length, then `die_run`. -/
theorem die_no_file (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) :
    Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 298⟩, inp⟩ := by
  apply sys_run rest image E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image isFile E _ inp hc)

#guard_msgs (drop info) in
/-- 302 (`_start__no_open`): the reason's address and length, then `die_run`. -/
theorem die_no_open (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) :
    Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 302⟩, inp⟩ := by
  apply sys_run rest image E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image isFile E _ inp hc)

#guard_msgs (drop info) in
/-- 306 (`_start__no_read`): the reason's address and length, then `die_run`. -/
theorem die_no_read (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) :
    Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 306⟩, inp⟩ := by
  apply sys_run rest image E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image isFile E _ inp hc)

#guard_msgs (drop info) in
/-- 126 (`_start__too_large`): the reason's address and length, then `die_run`. -/
theorem die_too_large (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) :
    Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 126⟩, inp⟩ := by
  apply sys_run rest image E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image isFile E _ inp hc)

#guard_msgs (drop info) in
/-- 310 (`_start__parse_accept`): the reason's address and length, then `die_run`. -/
theorem die_parse_accept (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) :
    Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 310⟩, inp⟩ := by
  apply sys_run rest image E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image isFile E _ inp hc)

#guard_msgs (drop info) in
/-- 314 (`_start__no_give_back`): the reason's address and length, then `die_run`. -/
theorem die_no_give_back (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) :
    Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 314⟩, inp⟩ := by
  apply sys_run rest image E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image isFile E _ inp hc)

#guard_msgs (drop info) in
/-- 318 (`_start__bad_code`): the reason's address and length, then `die_run`. -/
theorem die_bad_code (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) :
    Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 318⟩, inp⟩ := by
  apply sys_run rest image E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image isFile E _ inp hc)

#guard_msgs (drop info) in
/-- 322 (`_start__no_fork`): the reason's address and length, then `die_run`. -/
theorem die_no_fork (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) :
    Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 322⟩, inp⟩ := by
  apply sys_run rest image E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image isFile E _ inp hc)

#guard_msgs (drop info) in
/-- 326 (`_start__no_wait`): the reason's address and length, then `die_run`. -/
theorem die_no_wait (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) :
    Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 326⟩, inp⟩ := by
  apply sys_run rest image E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image isFile E _ inp hc)

#guard_msgs (drop info) in
/-- 330 (`_start__no_status`): the reason's address and length, then `die_run`. -/
theorem die_no_status (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) :
    Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 330⟩, inp⟩ := by
  apply sys_run rest image E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image isFile E _ inp hc)

#guard_msgs (drop info) in
/-- 191: `movq %r14, %rdi; callq os_exit`: the exit with the answer. -/
theorem answer_exit (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) (h4 : d.regs.r14.toNat < 4)
    (hacc : d.regs.r14.toNat = 0 → Accepts isFile inp) :
    Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 191⟩, inp⟩ := by
  obtain ⟨bs, hl, hf⟩ := hc.focus
  apply sys_run rest image E
  sym =>
  kstep
  tactic =>
  exact .done _ (.done _ ⟨rfl, Or.inl h4, hacc⟩)

#guard_msgs (drop info) in
/-- 181 (`_start__answer`): the answer in `rax`. Above 3: the failure line. Else the answer's line, then
`answer_exit`. -/
theorem answer_run (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64))
    (hacc : d.regs.rax.toNat = 0 → Accepts isFile inp) :
    Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 181⟩, inp⟩ := by
  obtain ⟨bs, hl, hf⟩ := hc.focus
  apply sys_run rest image E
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
    exact .done _ (die_bad_code rest image isFile E _ inp hc)
  · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep
    tactic =>
    refine .done _ ?_
    refine @sys_call (host rest) image E .write _ _ _ ?_
    intro res
    refine ⟨(Text.Start.code ++ rest).toExecutable.addrOf 191, retAddr_storeInt hc _, ?_⟩
    intro rcx r11 fl z
    refine answer_exit rest image isFile E _ inp (cell_back hc) ?_ hacc
    have h3 : (3#64 : BitVec 64).toNat = 3 := rfl
    show d.regs.rax.toBitVec.toNat < 4
    omega

set_option maxRecDepth 100000 in
/-- `_start__answer` is the directive 181 of the program. -/
theorem lbl_answer : @Labels.label! (Text.Start.code ++ rest).toExecutable.labels "_start__answer" =
    (Text.Start.code ++ rest).toExecutable.addrOf 181 :=
  Labels.label!_of_label? (Kraken.label?_eq_some_addrOf rfl)

end Doppio.Par.Fork
