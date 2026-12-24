module

public import Doppio.Start.Fail
public import Doppio.Safe.State
import all Doppio.Start.Text
import Doppio.Safe.Tactic
import Kraken.Tactics
import Kraken.X64.Sep

open Kraken.X64

public section

namespace ConLecheX86.Start.Safe

open Kraken (WellFormedLayout Labels)
open ConLecheX86.Text ConLecheX86.Check
open Std Std.ExtHashMap
open Doppio (BlockIn)

variable (rest : Program) [L : WellFormedLayout (Start.code ++ rest)] (image Ow Ar Rd Wr : Nat → Prop)
  (M0 : DataMem) (isFile : ZeroMeans)

/-- 211: `movl $125, %edi; callq os_exit`. -/
theorem die_exit (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) (hw : BlockIn Wr (d.regs.rsp.toBitVec - 8#64) 8) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 211⟩, inp⟩ := by
  obtain ⟨bs, hl, hf⟩ := hc.focus
  apply sysS_run rest E
  sym =>
  kstep
  tactic =>
  exact .done _ (.done _ ⟨rfl, Or.inr rfl, fun h => absurd h not_125⟩)

/-- 207: the usage line, then `die_exit`. -/
theorem die_usage (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64))
    (hw : BlockIn Wr (d.regs.rsp.toBitVec - 8#64) 8) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 207⟩, inp⟩ := by
  obtain ⟨bs, hl, hf⟩ := hc.focus
  apply sysS_run rest E
  sym =>
  kstep
  tactic =>
  refine .done _ ?_
  refine @sysS_call (host rest) image Ow Ar Rd Wr E .write _ _ _ ⟨Or.inr rfl, blockIn_rip G.usage⟩
    (blockIn_mono G.wr_rd hw) ?_
  intro res
  refine ⟨(Start.code ++ rest).toExecutable.addrOf 211, retAddr_storeInt hc _, ?_⟩
  intro rcx r11 fl z
  exact die_exit rest image Ow Ar Rd Wr isFile E _ inp (cell_back hc) (slot_back hw)

/-- 203: the reason, then `die_usage`. -/
theorem die_why (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64))
    (hw : BlockIn Wr (d.regs.rsp.toBitVec - 8#64) 8)
    (hmsg : BlockIn image d.regs.r14.toBitVec d.regs.r15.toNat) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 203⟩, inp⟩ := by
  obtain ⟨bs, hl, hf⟩ := hc.focus
  apply sysS_run rest E
  sym =>
  kstep
  tactic =>
  refine .done _ ?_
  refine @sysS_call (host rest) image Ow Ar Rd Wr E .write _ _ _ ⟨Or.inr rfl, hmsg⟩
    (blockIn_mono G.wr_rd hw) ?_
  intro res
  refine ⟨(Start.code ++ rest).toExecutable.addrOf 207, retAddr_storeInt hc _, ?_⟩
  intro rcx r11 fl z
  exact die_usage rest image Ow Ar Rd Wr M0 isFile G E _ inp (cell_back hc) (slot_back hw)

/-- 198 (`_start__die`): "leap: ", then `die_why`. Every failure of the start code ends here: three lines on the
standard error and the exit status 125. `hmsg`: the reason's text, at `r14` with its length in `r15`, is a block of
the image. -/
theorem die_run (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64))
    (hw : BlockIn Wr (d.regs.rsp.toBitVec - 8#64) 8)
    (hmsg : BlockIn image d.regs.r14.toBitVec d.regs.r15.toNat) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 198⟩, inp⟩ := by
  obtain ⟨bs, hl, hf⟩ := hc.focus
  apply sysS_run rest E
  sym =>
  kstep
  tactic =>
  refine .done _ ?_
  refine @sysS_call (host rest) image Ow Ar Rd Wr E .write _ _ _ ⟨Or.inr rfl, blockIn_rip G.leap⟩
    (blockIn_mono G.wr_rd hw) ?_
  intro res
  refine ⟨(Start.code ++ rest).toExecutable.addrOf 203, retAddr_storeInt hc _, ?_⟩
  intro rcx r11 fl z
  exact die_why rest image Ow Ar Rd Wr M0 isFile G E _ inp (cell_back hc) (slot_back hw) hmsg

/-- 162 (`_start__no_map`): the reason's address and length, then `die_run`. -/
theorem die_no_map (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64))
    (hw : BlockIn Wr (d.regs.rsp.toBitVec - 8#64) 8) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 162⟩, inp⟩ := by
  apply sysS_run rest E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image Ow Ar Rd Wr M0 isFile G E _ inp hc hw (blockIn_rip G.no_map))

/-- 166 (`_start__bad_number`): the reason's address and length, then `die_run`. -/
theorem die_bad_number (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest))
    (d : MachineData) (inp : Option Input) (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64))
    (hw : BlockIn Wr (d.regs.rsp.toBitVec - 8#64) 8) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 166⟩, inp⟩ := by
  apply sysS_run rest E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image Ow Ar Rd Wr M0 isFile G E _ inp hc hw (blockIn_rip G.bad_number))

/-- 170 (`_start__unknown`): the reason's address and length, then `die_run`. -/
theorem die_unknown (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64))
    (hw : BlockIn Wr (d.regs.rsp.toBitVec - 8#64) 8) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 170⟩, inp⟩ := by
  apply sysS_run rest E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image Ow Ar Rd Wr M0 isFile G E _ inp hc hw (blockIn_rip G.unknown))

/-- 174 (`_start__no_file`): the reason's address and length, then `die_run`. -/
theorem die_no_file (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64))
    (hw : BlockIn Wr (d.regs.rsp.toBitVec - 8#64) 8) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 174⟩, inp⟩ := by
  apply sysS_run rest E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image Ow Ar Rd Wr M0 isFile G E _ inp hc hw (blockIn_rip G.no_file))

/-- 178 (`_start__no_open`): the reason's address and length, then `die_run`. -/
theorem die_no_open (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64))
    (hw : BlockIn Wr (d.regs.rsp.toBitVec - 8#64) 8) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 178⟩, inp⟩ := by
  apply sysS_run rest E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image Ow Ar Rd Wr M0 isFile G E _ inp hc hw (blockIn_rip G.no_open))

/-- 182 (`_start__no_read`): the reason's address and length, then `die_run`. -/
theorem die_no_read (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64))
    (hw : BlockIn Wr (d.regs.rsp.toBitVec - 8#64) 8) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 182⟩, inp⟩ := by
  apply sysS_run rest E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image Ow Ar Rd Wr M0 isFile G E _ inp hc hw (blockIn_rip G.no_read))

/-- 102 (`_start__too_large`): the reason's address and length, then `die_run`. -/
theorem die_too_large (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64))
    (hw : BlockIn Wr (d.regs.rsp.toBitVec - 8#64) 8) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 102⟩, inp⟩ := by
  apply sysS_run rest E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image Ow Ar Rd Wr M0 isFile G E _ inp hc hw (blockIn_rip G.too_large))

/-- 186 (`_start__parse_accept`): the reason's address and length, then `die_run`. -/
theorem die_parse_accept (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest))
    (d : MachineData) (inp : Option Input) (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64))
    (hw : BlockIn Wr (d.regs.rsp.toBitVec - 8#64) 8) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 186⟩, inp⟩ := by
  apply sysS_run rest E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image Ow Ar Rd Wr M0 isFile G E _ inp hc hw (blockIn_rip G.parse_accept))

/-- 190 (`_start__no_give_back`): the reason's address and length, then `die_run`. -/
theorem die_no_give_back (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest))
    (d : MachineData) (inp : Option Input) (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64))
    (hw : BlockIn Wr (d.regs.rsp.toBitVec - 8#64) 8) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 190⟩, inp⟩ := by
  apply sysS_run rest E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image Ow Ar Rd Wr M0 isFile G E _ inp hc hw (blockIn_rip G.no_give_back))

/-- 194 (`_start__bad_code`): the reason's address and length, then `die_run`. -/
theorem die_bad_code (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64))
    (hw : BlockIn Wr (d.regs.rsp.toBitVec - 8#64) 8) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 194⟩, inp⟩ := by
  apply sysS_run rest E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image Ow Ar Rd Wr M0 isFile G E _ inp hc hw (blockIn_rip G.bad_code))

/-- 160: `movq %r14, %rdi; callq os_exit`: the exit with the answer. -/
theorem answer_exit (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) (hw : BlockIn Wr (d.regs.rsp.toBitVec - 8#64) 8)
    (h4 : d.regs.r14.toNat < 4) (hacc : d.regs.r14.toNat = 0 → Accepts isFile inp) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 160⟩, inp⟩ := by
  obtain ⟨bs, hl, hf⟩ := hc.focus
  apply sysS_run rest E
  sym =>
  kstep
  tactic =>
  exact .done _ (.done _ ⟨rfl, Or.inl h4, hacc⟩)

/-- The address of the answer's line: the line `v` of the four, 16 bytes each, as the two `leaq` compute it. -/
theorem verdict_line {S : Nat → Prop} {a l : Int64} {v : UInt64} (hv : v.toNat ≤ 3)
    (h : BlockIn S l.toBitVec 64) :
    BlockIn S
      (BitVec.setWidth 64
        (BitVec.ofInt 64 (BitVec.ofNat 64 (UInt64.ofBitVec (BitVec.setWidth 64
          (BitVec.ofInt 64 (BitVec.ofNat 64 (UInt64.ofBitVec (BitVec.setWidth 64
            (BitVec.ofInt 64 a.toInt + BitVec.ofInt 64 0 + BitVec.ofInt 64 (l - a).toInt))).toNat).toInt +
            BitVec.ofInt 64 ((BitVec.ofNat 64 v.toNat).toInt * ((8 : Nat) : Int)) +
            BitVec.ofInt 64 (Int64.toInt 0)))).toNat).toInt +
          BitVec.ofInt 64 ((BitVec.ofNat 64 v.toNat).toInt * ((8 : Nat) : Int)) +
          BitVec.ofInt 64 (Int64.toInt 0))) 10 := by
  rw [addr_rip]
  have e := addr_bid (UInt64.ofBitVec l.toBitVec) v 0
  have e0 : (UInt64.ofBitVec l.toBitVec).toBitVec = l.toBitVec := rfl
  rw [e0] at e
  rw [e]
  have e' := addr_bid (UInt64.ofBitVec (l.toBitVec + v.toBitVec * 8#64 + (0 : Int64).toBitVec)) v 0
  have e1 : (UInt64.ofBitVec (l.toBitVec + v.toBitVec * 8#64 + (0 : Int64).toBitVec)).toBitVec =
      l.toBitVec + v.toBitVec * 8#64 + (0 : Int64).toBitVec := rfl
  rw [e1] at e'
  rw [e']
  have hv' : v.toBitVec.toNat ≤ 3 := hv
  have e2 : l.toBitVec + v.toBitVec * 8#64 + (0 : Int64).toBitVec + v.toBitVec * 8#64 + (0 : Int64).toBitVec =
      l.toBitVec + BitVec.ofNat 64 (16 * v.toBitVec.toNat) := by
    have z : (0 : Int64).toBitVec = 0#64 := rfl
    rw [z]
    bv_omega
  rw [e2]
  exact BlockIn.sub h _ _ (by omega)

/-- 150 (`_start__answer`): the answer in `rax`. Above 3: the failure line. Else the answer's line, then
`answer_exit`. -/
theorem answer_run (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64))
    (hw : BlockIn Wr (d.regs.rsp.toBitVec - 8#64) 8)
    (hacc : d.regs.rax.toNat = 0 → Accepts isFile inp) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 150⟩, inp⟩ := by
  obtain ⟨bs, hl, hf⟩ := hc.focus
  apply sysS_run rest E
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
    exact .done _ (die_bad_code rest image Ow Ar Rd Wr M0 isFile G E _ inp hc hw)
  · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
    have h3 : (3#64 : BitVec 64).toNat = 3 := rfl
    have hle : d.regs.rax.toNat ≤ 3 := by
      show d.regs.rax.toBitVec.toNat ≤ 3
      omega
    sym =>
    kstep
    tactic =>
    refine .done _ ?_
    refine @sysS_call (host rest) image Ow Ar Rd Wr E .write _ _ _ ⟨Or.inl rfl, verdict_line hle G.verdict⟩
      (blockIn_mono G.wr_rd hw) ?_
    intro res
    refine ⟨(Start.code ++ rest).toExecutable.addrOf 160, retAddr_storeInt hc _, ?_⟩
    intro rcx r11 fl z
    refine answer_exit rest image Ow Ar Rd Wr isFile E _ inp (cell_back hc) (slot_back hw) ?_ hacc
    show d.regs.rax.toBitVec.toNat < 4
    omega

end ConLecheX86.Start.Safe
