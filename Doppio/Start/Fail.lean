module

public import Doppio.Start.State
import all Doppio.Start.Text
import Kraken.Tactics
import Kraken.X64.Sep

open Kraken.X64

/-!
# The two ends of the start code

Each lemma is about a state at a numbered directive of the start code (`Start.code`: labels and instructions, counted
from 0) and says that every run from it ends (`Ended`).

* `die_run` and the ten `die_*`: a failure prints three lines and exits with 125.
* `answer_run`, `answer_exit`: the answer's line and the exit with the answer.
-/

public section

namespace ConLecheX86.Start

open Kraken (WellFormedLayout Labels)
open ConLecheX86.Text ConLecheX86.Check
open Std Std.ExtHashMap

variable (rest : Program) [L : WellFormedLayout (Start.code ++ rest)] (image : Nat → Prop)
  (isFile : ZeroMeans)

set_option maxRecDepth 100000 in
/-- `_start__die` is the directive 198 of the program. -/
theorem lbl_die : @Labels.label! (Start.code ++ rest).toExecutable.labels "_start__die" =
    (Start.code ++ rest).toExecutable.addrOf 198 :=
  Labels.label!_of_label? (Kraken.label?_eq_some_addrOf rfl)

/-- A conditional jump: both ways. -/
theorem all_ite {post : MachineState → Prop} {c : Prop} [Decidable c] {a b : Effects}
    (ha : c → Kraken.Effects.All post a) (hb : ¬ c → Kraken.Effects.All post b) :
    Kraken.Effects.All post (if c then a else b) := by
  by_cases h : c
  · simpa only [h, ↓reduceIte] using ha h
  · simpa only [h, ↓reduceIte] using hb h

#guard_msgs (drop info) in
/-- 211: `movl $125, %edi; callq os_exit`. -/
theorem die_exit (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) :
    Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 211⟩, inp⟩ := by
  obtain ⟨bs, hl, hf⟩ := hc.focus
  apply sys_run rest image E
  sym =>
  kstep
  tactic =>
  exact .done _ (.done _ ⟨rfl, Or.inr rfl, fun h => absurd h not_125⟩)

#guard_msgs (drop info) in
/-- 207: the usage line, then `die_exit`. -/
theorem die_usage (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) :
    Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 207⟩, inp⟩ := by
  obtain ⟨bs, hl, hf⟩ := hc.focus
  apply sys_run rest image E
  sym =>
  kstep
  tactic =>
  refine .done _ ?_
  refine @sys_call (host rest) image E .write _ _ _ ?_
  intro res
  refine ⟨(Start.code ++ rest).toExecutable.addrOf 211, retAddr_storeInt hc _, ?_⟩
  intro rcx r11 fl z
  exact die_exit rest image isFile E _ inp (cell_back hc)

#guard_msgs (drop info) in
/-- 203: the reason, then `die_usage`. -/
theorem die_why (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) :
    Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 203⟩, inp⟩ := by
  obtain ⟨bs, hl, hf⟩ := hc.focus
  apply sys_run rest image E
  sym =>
  kstep
  tactic =>
  refine .done _ ?_
  refine @sys_call (host rest) image E .write _ _ _ ?_
  intro res
  refine ⟨(Start.code ++ rest).toExecutable.addrOf 207, retAddr_storeInt hc _, ?_⟩
  intro rcx r11 fl z
  exact die_usage rest image isFile E _ inp (cell_back hc)

#guard_msgs (drop info) in
/-- 198 (`_start__die`): "doppio: ", then `die_why`. Every failure of the start code ends here: three lines on the
standard error and the exit status 125. -/
theorem die_run (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) :
    Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 198⟩, inp⟩ := by
  obtain ⟨bs, hl, hf⟩ := hc.focus
  apply sys_run rest image E
  sym =>
  kstep
  tactic =>
  refine .done _ ?_
  refine @sys_call (host rest) image E .write _ _ _ ?_
  intro res
  refine ⟨(Start.code ++ rest).toExecutable.addrOf 203, retAddr_storeInt hc _, ?_⟩
  intro rcx r11 fl z
  exact die_why rest image isFile E _ inp (cell_back hc)

#guard_msgs (drop info) in
/-- 162 (`_start__no_map`): the reason's address and length, then `die_run`. -/
theorem die_no_map (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) :
    Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 162⟩, inp⟩ := by
  apply sys_run rest image E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image isFile E _ inp hc)

#guard_msgs (drop info) in
/-- 166 (`_start__bad_number`): the reason's address and length, then `die_run`. -/
theorem die_bad_number (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) :
    Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 166⟩, inp⟩ := by
  apply sys_run rest image E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image isFile E _ inp hc)

#guard_msgs (drop info) in
/-- 170 (`_start__unknown`): the reason's address and length, then `die_run`. -/
theorem die_unknown (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) :
    Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 170⟩, inp⟩ := by
  apply sys_run rest image E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image isFile E _ inp hc)

#guard_msgs (drop info) in
/-- 174 (`_start__no_file`): the reason's address and length, then `die_run`. -/
theorem die_no_file (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) :
    Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 174⟩, inp⟩ := by
  apply sys_run rest image E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image isFile E _ inp hc)

#guard_msgs (drop info) in
/-- 178 (`_start__no_open`): the reason's address and length, then `die_run`. -/
theorem die_no_open (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) :
    Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 178⟩, inp⟩ := by
  apply sys_run rest image E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image isFile E _ inp hc)

#guard_msgs (drop info) in
/-- 182 (`_start__no_read`): the reason's address and length, then `die_run`. -/
theorem die_no_read (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) :
    Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 182⟩, inp⟩ := by
  apply sys_run rest image E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image isFile E _ inp hc)

#guard_msgs (drop info) in
/-- 102 (`_start__too_large`): the reason's address and length, then `die_run`. -/
theorem die_too_large (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) :
    Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 102⟩, inp⟩ := by
  apply sys_run rest image E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image isFile E _ inp hc)

#guard_msgs (drop info) in
/-- 186 (`_start__parse_accept`): the reason's address and length, then `die_run`. -/
theorem die_parse_accept (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) :
    Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 186⟩, inp⟩ := by
  apply sys_run rest image E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image isFile E _ inp hc)

#guard_msgs (drop info) in
/-- 190 (`_start__no_give_back`): the reason's address and length, then `die_run`. -/
theorem die_no_give_back (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) :
    Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 190⟩, inp⟩ := by
  apply sys_run rest image E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image isFile E _ inp hc)

#guard_msgs (drop info) in
/-- 194 (`_start__bad_code`): the reason's address and length, then `die_run`. -/
theorem die_bad_code (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) :
    Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 194⟩, inp⟩ := by
  apply sys_run rest image E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image isFile E _ inp hc)

#guard_msgs (drop info) in
/-- 160: `movq %r14, %rdi; callq os_exit`: the exit with the answer. -/
theorem answer_exit (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) (h4 : d.regs.r14.toNat < 4)
    (hacc : d.regs.r14.toNat = 0 → Accepts isFile inp) :
    Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 160⟩, inp⟩ := by
  obtain ⟨bs, hl, hf⟩ := hc.focus
  apply sys_run rest image E
  sym =>
  kstep
  tactic =>
  exact .done _ (.done _ ⟨rfl, Or.inl h4, hacc⟩)

#guard_msgs (drop info) in
/-- 150 (`_start__answer`): the answer in `rax`. Above 3: the failure line. Else the answer's line, then
`answer_exit`. -/
theorem answer_run (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64))
    (hacc : d.regs.rax.toNat = 0 → Accepts isFile inp) :
    Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 150⟩, inp⟩ := by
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
    refine ⟨(Start.code ++ rest).toExecutable.addrOf 160, retAddr_storeInt hc _, ?_⟩
    intro rcx r11 fl z
    refine answer_exit rest image isFile E _ inp (cell_back hc) ?_ hacc
    have h3 : (3#64 : BitVec 64).toNat = 3 := rfl
    show d.regs.rax.toBitVec.toNat < 4
    omega

set_option maxRecDepth 100000 in
/-- `_start__answer` is the directive 150 of the program. -/
theorem lbl_answer : @Labels.label! (Start.code ++ rest).toExecutable.labels "_start__answer" =
    (Start.code ++ rest).toExecutable.addrOf 150 :=
  Labels.label!_of_label? (Kraken.label?_eq_some_addrOf rfl)

end ConLecheX86.Start
