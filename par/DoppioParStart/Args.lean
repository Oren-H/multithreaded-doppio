import DoppioParStart.Exits
import Doppio.Start.Args
import Kraken.Tactics
import Kraken.X64.Sep

/-!
# The start code reads the command line

The release's `Doppio/Start/Args.lean` for the start code of `doppio-par`, which knows `--jobs N` beside `--work-gib N`. What does
not speak of the text (`Reading`, the comparison of bytes) is the release's; the rest is the same proof at this text's numbers,
with these differences:

* a number is counted in `rcx`, and `edx` says which of the two it is (`number_run`);
* `r15` is the number of jobs, 1 to 16 at every point, 4 without `--jobs` (`Jobs`);
* the FILE is `fileArgPar` of the contract: `--jobs` takes the argument after it, too.

`args_read`: from the kernel's entry every run ends with the exit status 125 or reaches `_start__parsed` (86) in the state
`Parsed`.
-/

open Kraken.X64

namespace Doppio.Par.Fork

open Kraken (WellFormedLayout Labels)
open ConLecheX86.Check ConLecheX86.Start
open Std Std.ExtHashMap

variable (rest : Program) [L : WellFormedLayout (Text.Start.code ++ rest)] (image : Nat → Prop)

/-- The number of GiB in `r12` is 1 to 65536, the number of jobs in `r15` is 1 to 16. -/
def Nums (r : Reg64s) : Prop :=
  (1 ≤ r.r12.toNat ∧ r.r12.toNat ≤ 65536) ∧ (1 ≤ r.r15.toNat ∧ r.r15.toNat ≤ 16)

/-- The number of jobs in `r15` is 1 to 16. -/
def Jobs (d : MachineData) : Prop := 1 ≤ d.regs.r15.toNat ∧ d.regs.r15.toNat ≤ 16

/-- **The kernel's entry state**, with the command line `args` (the program's name first). -/
structure StartState (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (p : Proc) : Prop where
  pc : p.m.pc = (Text.Start.code ++ rest).toExecutable.addrOf 0
  df : p.m.data.df = false
  aligned : p.m.data.regs.rsp.toBitVec.toNat % 16 = 0
  stack : ∀ x : BitVec 64, (x - (p.m.data.regs.rsp.toBitVec - 8#64)).toNat < 8 → x ∈ p.m.data.dmem
  stackApart : ∀ x : BitVec 64, (x - (p.m.data.regs.rsp.toBitVec - 8#64)).toNat < 8 → ¬ image x.toNat
  tablesIn : himg.KMatches p.m.data.dmem
  tablesOff : ∀ x : BitVec 64, (x - (p.m.data.regs.rsp.toBitVec - 8#64)).toNat < 8 → himg.phys x = none
  argv : ArgsAt p.m.data.dmem p.m.data.regs.rsp.toBitVec args
  input : p.input = none

variable (isFile : ZeroMeans)

/-- **Where the reading of the command line ends**: at the end of the run (a failure line and the exit status
125), or at `_start__parsed` in the state `Parsed` with the input record `inp` that the process entered with. -/
def ArgPost (himg : X86WP.Heap.Heap) (inp : Option Input) (q : Proc) : Prop :=
  @Ended (host rest) isFile q ∨
    (q.m.pc = (Text.Start.code ++ rest).toExecutable.addrOf 86 ∧ q.input = inp ∧
      Parsed image isFile himg q.m.data ∧ Jobs q.m.data)

/-- **The reading of the command line**: from the kernel's entry state with the command line `args`, when the FILE of
`args` counts as FILE (`isFile`), every run of the process ends (a failure line and the exit status 125) or reaches
`_start__parsed` in the state `Parsed` and with no file opened: `rbx` is 0 or the address of a name that counts as
FILE. -/
def ArgsRead : Prop :=
  ∀ (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (p : Proc), StartState rest image himg args p →
    (∀ path : List UInt8, fileArgPar (args.drop 1) = some path → isFile path) →
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg none) p

/-- `fileArgPar`, as one equation. -/
theorem fileArg_cons (a : List UInt8) (as : List (List UInt8)) :
    fileArgPar (a :: as) =
      if a.head? = some 45 then (if a = workGib ∨ a = jobsArg then fileArgPar (as.drop 1) else fileArgPar as) else some a := by
  cases as <;> rfl

/-- **What the reading knows of the file's name**, at the head of the loop over the arguments with the argument
index `i`: no file was named (`rbx` is 0), and the FILE of the command line is the FILE of the arguments from `i`
on; or `rbx` is the address of the FILE of the command line, a name in the memory `m` none of whose bytes, the zero
byte counted, is one of the 8 bytes below `sp`. -/
def Named (args : List (List UInt8)) (sp : BitVec 64) (m : DataMem) (rbx : BitVec 64) (i : Nat) : Prop :=
  (rbx = 0#64 ∧ fileArgPar (args.drop 1) = fileArgPar (args.drop i)) ∨
  (rbx ≠ 0#64 ∧ ∃ name : List UInt8, fileArgPar (args.drop 1) = some name ∧ CStr m rbx name ∧
    ∀ x : BitVec 64, (x - rbx).toNat ≤ name.length → ¬ (x - (sp - 8#64)).toNat < 8)

/-- The argument `i` is `--work-gib` or `--jobs`: the argument `i + 1` is its number, the next argument is `i + 2`. -/
theorem Named.number {args : List (List UInt8)} {sp : BitVec 64} {m : DataMem} {rbx : BitVec 64} {i : Nat} {s : List UInt8}
    (h : Named args sp m rbx i) (hs : s = workGib ∨ s = jobsArg) (ha : args[i]? = some s) : Named args sp m rbx (i + 2) := by
  rcases h with ⟨h0, hf⟩ | h
  · refine Or.inl ⟨h0, ?_⟩
    have hd : s.head? = some 45 := by rcases hs with rfl | rfl <;> rfl
    rw [hf, drop_of_arg ha, fileArg_cons, ite_eq_left hd, ite_eq_left hs, List.drop_drop]
  · exact Or.inr h

/-- The argument `i` does not begin with `-` and no file was named: it is the FILE of the command line, and
`rbx` becomes its address `p`. -/
theorem Named.file {args : List (List UInt8)} {sp : BitVec 64} {m : DataMem} {rbx p : BitVec 64} {i : Nat}
    {s : List UInt8} (h : Named args sp m rbx i) (h0 : rbx = 0#64) (ha : args[i]? = some s)
    (hd : s.head? ≠ some 45) (hc : CStr m p s) (hp : p ≠ 0#64)
    (hoff : ∀ x : BitVec 64, (x - p).toNat ≤ s.length → ¬ (x - (sp - 8#64)).toNat < 8) :
    Named args sp m p (i + 1) := by
  rcases h with ⟨-, hf⟩ | ⟨hn, -⟩
  · exact Or.inr ⟨hp, s, by rw [hf, drop_of_arg ha, fileArg_cons, ite_eq_right hd], hc, hoff⟩
  · exact absurd h0 hn

/-- At `_start__parsed` the state is `Parsed`: `rbx` is 0, or it is the address of the FILE of the command line,
which counts as FILE. -/
theorem parsed_of {himg : X86WP.Heap.Heap} {args : List (List UInt8)} {sp : BitVec 64} {d : MachineData}
    {i : Nat} (h : Reading image himg args sp d.regs d.df d.dmem)
    (hg : Nums d.regs)
    (hN : Named args sp d.dmem d.regs.rbx.toBitVec i)
    (hfile : ∀ path : List UInt8, fileArgPar (args.drop 1) = some path → isFile path) :
    Parsed image isFile himg d := by
  have e : d.regs.rsp.toBitVec = sp := h.rsp
  refine ⟨⟨h.df, by rw [e]; exact h.aligned, h.cell, by rw [e]; exact h.stackApart, h.tablesIn,
    by rw [e]; exact h.tablesOff⟩, hg.1, ?_⟩
  intro hnz
  rcases hN with ⟨h0, -⟩ | ⟨-, name, hf, hc, hoff⟩
  · exact absurd h0 hnz
  · exact ⟨name, hc, hfile name hf, by rw [e]; exact hoff⟩

/-- A run that ends is a run that ends the reading of the command line. -/
theorem die_goal {himg : X86WP.Heap.Heap} {inp : Option Input} {p : Proc}
    (h : Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile) p) :
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp) p :=
  eventually_weaken _ _ _ _ (fun _ h => Or.inl h) h

/-- **One round of the loop over the arguments**: the state of `Reading`; the number of GiB is at most 65536;
`rbp` is the index `i` of an argument, which is `s`; `rsi` is the address of the argument's bytes, it is not 0, and
none of the bytes, the zero byte counted, is one of the 8 bytes below `sp`; and what the reading knows of the
file's name at the index `i` (`Named`). -/
structure Round (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (s : List UInt8) (r : Reg64s) (df : Bool) (m : DataMem) : Prop
    extends Reading image himg args sp r df m where
  gib : Nums r
  idx : r.rbp.toNat = i
  lt : i < args.length
  str : CStr m r.rsi.toBitVec s
  arg : args[i]? = some s
  nz : r.rsi.toBitVec ≠ 0#64
  off : ∀ x : BitVec 64, (x - r.rsi.toBitVec).toNat ≤ s.length → ¬ (x - (sp - 8#64)).toNat < 8
  named : Named args sp m r.rbx.toBitVec i

/-- **What the rest of the loop over the arguments does**, as one round is proved: from the loop's head
(`_start__arg`, 7) with a larger argument index than `i`, and with what the reading knows of the file's name at
that index (`Named`), the reading of the command line ends. -/
def Next (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (inp : Option Input) (i : Nat) :
    Prop :=
  ∀ d' : MachineData, Reading image himg args sp d'.regs d'.df d'.dmem →
    Nums d'.regs →
    i < d'.regs.rbp.toNat → Named args sp d'.dmem d'.regs.rbx.toBitVec d'.regs.rbp.toNat →
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
      ⟨⟨d', (Text.Start.code ++ rest).toExecutable.addrOf 6⟩, inp⟩

set_option maxRecDepth 100000 in
/-- `_start__arg` is the directive 6 of the program. -/
theorem lbl_arg : @Labels.label! (Text.Start.code ++ rest).toExecutable.labels "_start__arg" =
    (Text.Start.code ++ rest).toExecutable.addrOf 6 :=
  Labels.label!_of_label? (Kraken.label?_eq_some_addrOf rfl)

#guard_msgs (drop info) in
/-- 83 (`_start__next`): the next argument: `incq %rbp`, and back to the loop's head. `hN`: what the reading
knows of the file's name at the next index. -/
theorem next_run (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (hR : Reading image himg args sp d.regs d.df d.dmem)
    (hg : Nums d.regs)
    (hi : i ≤ d.regs.rbp.toNat) (hlt : d.regs.rbp.toNat < args.length)
    (hN : Named args sp d.dmem d.regs.rbx.toBitVec (d.regs.rbp.toNat + 1))
    (hnext : Next rest image isFile himg args sp inp i) :
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 83⟩, inp⟩ := by
  have hb := hR.argv.1
  apply sys_run rest image E
  sym =>
  kstep 2
  tactic =>
  try rw [lbl_arg rest]
  rename_i vr str
  have hvr : vr = d.regs.rbp.toBitVec + 1 := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e1 : (1 : BitVec 64).toNat = 1 := rfl
  have e2 : d.regs.rbp.toNat = d.regs.rbp.toBitVec.toNat := rfl
  have hidx : vr.toNat = d.regs.rbp.toNat + 1 := by
    rw [hvr, BitVec.toNat_add, e1]
    omega
  refine .done _ (hnext _ (hR.regs rfl rfl) hg ?_ ?_)
  · show i < vr.toNat
    omega
  · show Named args sp d.dmem d.regs.rbx.toBitVec vr.toNat
    rw [hidx]
    exact hN

set_option maxRecDepth 100000 in
/-- `_start__next` is the directive 83 of the program. -/
theorem lbl_next : @Labels.label! (Text.Start.code ++ rest).toExecutable.labels "_start__next" =
    (Text.Start.code ++ rest).toExecutable.addrOf 83 :=
  Labels.label!_of_label? (Kraken.label?_eq_some_addrOf rfl)

#guard_msgs (drop info) in
/-- 79 (`_start__file`): an argument that does not begin with `-`: a failure if a file was named already. Else
it is the FILE of the command line, and `rbx` becomes its address; then the next argument. -/
theorem file_run (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat) (s : List UInt8)
    (hR : Round image himg args sp i s d.regs d.df d.dmem) (hd : s.head? ≠ some 45)
    (hnext : Next rest image isFile himg args sp inp i) :
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 79⟩, inp⟩ := by
  apply sys_run rest image E
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = d.regs.rbx.toBitVec := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.and_self]
  refine all_ite (fun _ => ?_) (fun hz => ?_)
  · exact .done _ (die_goal rest image isFile (die_unknown rest image isFile E _ inp hR.toReading.cell))
  · have h0 : d.regs.rbx.toBitVec = 0#64 := by
      rw [← hvt]
      apply Classical.byContradiction
      intro hn
      apply hz
      rw [Bool.not_eq_true', beq_eq_false_iff_ne]
      exact hn
    sym =>
    kstep 1
    tactic =>
    refine .done _ (next_run rest image isFile E _ inp himg args sp i (hR.toReading.regs rfl rfl) hR.gib
      (Nat.le_of_eq hR.idx.symm) (by rw [hR.idx]; exact hR.lt) ?_ hnext)
    show Named args sp d.dmem d.regs.rsi.toBitVec (d.regs.rbp.toNat + 1)
    rw [hR.idx]
    exact hR.named.file h0 hR.arg hd hR.str hR.nz hR.off

#guard_msgs (drop info) in
/-- 65 (`_start__number`): the end of a number: 0 is a failure. The number of GiB is at most 65536, the number of jobs at
most 16; then the next argument. -/
theorem number_run (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (hR : Reading image himg args sp d.regs d.df d.dmem) (hg : Nums d.regs)
    (hi : i ≤ d.regs.rbp.toNat) (hlt : d.regs.rbp.toNat < args.length)
    (hN : Named args sp d.dmem d.regs.rbx.toBitVec (d.regs.rbp.toNat + 1))
    (hnext : Next rest image isFile himg args sp inp i) :
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 65⟩, inp⟩ := by
  apply sys_run rest image E
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = d.regs.rcx.toBitVec := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.and_self]
  refine all_ite (fun _ => ?_) (fun hz => ?_)
  · exact .done _ (die_goal rest image isFile (die_bad_number rest image isFile E _ inp hR.cell))
  have hpos : 1 ≤ d.regs.rcx.toBitVec.toNat := by
    apply Classical.byContradiction
    intro hn
    apply hz
    rw [hvt, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [show (BitVec.zero 64).toNat = 0 from rfl]
    omega
  sym =>
  kstep 2
  tactic =>
  refine all_ite (fun _ => ?_) (fun _ => ?_)
  · sym =>
    kstep 2
    tactic =>
    rename_i v st
    have hv : v = d.regs.rcx.toBitVec - 16#64 := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    clear_value v st
    subst hv
    rw [ja_cond]
    by_cases hgt : (16#64 : BitVec 64).toNat < d.regs.rcx.toBitVec.toNat
    · simp only [hgt, decide_true, ↓reduceIte]
      exact .done _ (die_goal rest image isFile (die_bad_number rest image isFile E _ inp hR.cell))
    · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
      sym =>
      kstep 2
      tactic =>
      have e : (16#64 : BitVec 64).toNat = 16 := rfl
      exact .done _ (next_run rest image isFile E _ inp himg args sp i (hR.regs rfl rfl)
        ⟨hg.1, hpos, by show d.regs.rcx.toBitVec.toNat ≤ 16; omega⟩ hi hlt hN hnext)
  · sym =>
    kstep 2
    tactic =>
    rename_i v st
    have hv : v = d.regs.rcx.toBitVec - 65536#64 := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    clear_value v st
    subst hv
    rw [ja_cond]
    by_cases hgt : (65536#64 : BitVec 64).toNat < d.regs.rcx.toBitVec.toNat
    · simp only [hgt, decide_true, ↓reduceIte]
      exact .done _ (die_goal rest image isFile (die_bad_number rest image isFile E _ inp hR.cell))
    · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
      sym =>
      kstep 2
      tactic =>
      have e : (65536#64 : BitVec 64).toNat = 65536 := rfl
      exact .done _ (next_run rest image isFile E _ inp himg args sp i (hR.regs rfl rfl)
        ⟨⟨hpos, by show d.regs.rcx.toBitVec.toNat ≤ 65536; omega⟩, hg.2⟩ hi hlt hN hnext)

set_option maxRecDepth 100000 in
/-- `_start__digit` is the directive 52 of the program. -/
theorem lbl_digit : @Labels.label! (Text.Start.code ++ rest).toExecutable.labels "_start__digit" =
    (Text.Start.code ++ rest).toExecutable.addrOf 52 :=
  Labels.label!_of_label? (Kraken.label?_eq_some_addrOf rfl)

#guard_msgs (drop info) in
/-- 52 (`_start__digit`), one round of the loop over the bytes of the number of GiB: a zero byte ends the number
(`number_run`); a byte that is no digit, or a number already above 65536, is a failure; else the digit is added
and the loop goes on with the next byte. -/
theorem digit_body (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat) (t : List UInt8)
    (hR : Reading image himg args sp d.regs d.df d.dmem) (hg : Nums d.regs)
    (hi : i ≤ d.regs.rbp.toNat) (hlt : d.regs.rbp.toNat < args.length)
    (hs : CStr d.dmem d.regs.rsi.toBitVec t)
    (hN : Named args sp d.dmem d.regs.rbx.toBitVec (d.regs.rbp.toNat + 1))
    (hnext : Next rest image isFile himg args sp inp i)
    (hloop : ∀ (c : UInt8) (t' : List UInt8) (d' : MachineData), t = c :: t' →
      Reading image himg args sp d'.regs d'.df d'.dmem → Nums d'.regs → i ≤ d'.regs.rbp.toNat →
      d'.regs.rbp.toNat < args.length → CStr d'.dmem d'.regs.rsi.toBitVec t' →
      Named args sp d'.dmem d'.regs.rbx.toBitVec (d'.regs.rbp.toNat + 1) →
      Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
        ⟨⟨d', (Text.Start.code ++ rest).toExecutable.addrOf 52⟩, inp⟩) :
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 52⟩, inp⟩ := by
  have hfs := hs.sep (K := 0) (k := 0) rfl (Nat.zero_le _)
  apply sys_run rest image E
  sym =>
  kstep 1
  case h_mem => tactic => exact hfs
  case h_len => tactic => rfl
  kstep 2
  tactic =>
  refine all_ite (fun hz => ?_) (fun hz => ?_)
  · exact .done _ (number_run rest image isFile E _ inp himg args sp i (hR.regs rfl rfl) hg hi hlt hN hnext)
  · rename_i vt _
    have hvt : vt = BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
        (BitVec.ofInt 8 (Int.ofBytes [cbyte t 0])))) := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
        BitVec.and_self]
    have hne : (cbyte t 0).toBitVec ≠ 0#8 := by
      intro h0
      apply hz
      rw [hvt, byte_val, h0]
      rfl
    have hlen : 0 + 1 ≤ t.length := cbyte_lt rfl hne
    obtain ⟨c, t', rfl⟩ : ∃ c t', t = c :: t' := by
      cases t with
      | nil => exact absurd hlen (by simp)
      | cons c t' => exact ⟨c, t', rfl⟩
    sym =>
    kstep 3
    tactic =>
    refine all_ite (fun _ => ?_) (fun _ => ?_)
    · exact .done _ (die_goal rest image isFile (die_bad_number rest image isFile E _ inp hR.cell))
    · sym =>
      kstep 2
      tactic =>
      refine all_ite (fun _ => ?_) (fun _ => ?_)
      · exact .done _ (die_goal rest image isFile (die_bad_number rest image isFile E _ inp hR.cell))
      · sym =>
        kstep 4
        tactic =>
        try rw [lbl_digit rest]
        refine .done _ (hloop c t' _ rfl (hR.regs rfl rfl) hg hi hlt ?_ hN)
        simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        exact hs.tail

#guard_msgs (drop info) in
/-- 52 (`_start__digit`): the loop over the bytes of the number of GiB ends the reading of the command line, by
induction on the bytes left. -/
theorem digit_loop (E : @OsEntries (host rest)) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (hnext : Next rest image isFile himg args sp inp i) (t : List UInt8) :
    ∀ d : MachineData, Reading image himg args sp d.regs d.df d.dmem → Nums d.regs → i ≤ d.regs.rbp.toNat →
      d.regs.rbp.toNat < args.length → CStr d.dmem d.regs.rsi.toBitVec t →
      Named args sp d.dmem d.regs.rbx.toBitVec (d.regs.rbp.toNat + 1) →
      Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
        ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 52⟩, inp⟩ := by
  induction t with
  | nil =>
    intro d hR hg hi hlt hs hN
    exact digit_body rest image isFile E d inp himg args sp i [] hR hg hi hlt hs hN hnext
      (fun c t' d' he => absurd he (by simp))
  | cons c t ih =>
    intro d hR hg hi hlt hs hN
    refine digit_body rest image isFile E d inp himg args sp i (c :: t) hR hg hi hlt hs hN hnext ?_
    intro c' t' d' he hR' hg' hi' hlt' hs' hN'
    obtain ⟨-, rfl⟩ := List.cons.inj he
    exact ih d' hR' hg' hi' hlt' hs' hN'

#guard_msgs (drop info) in
/-- 48: after `--work-gib` or `--jobs`: no argument follows: a failure. Else the next argument is the number: its address
is read, the number starts at 0, and the loop over its bytes begins (`digit_loop`). -/
theorem work_arg_run (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (hR : Reading image himg args sp d.regs d.df d.dmem) (hg : Nums d.regs) (hi : i ≤ d.regs.rbp.toNat)
    (hN : Named args sp d.dmem d.regs.rbx.toBitVec (d.regs.rbp.toNat + 1))
    (hnext : Next rest image isFile himg args sp inp i) :
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 48⟩, inp⟩ := by
  apply sys_run rest image E
  sym =>
  kstep 2
  tactic =>
  rename_i v st
  have hv : v = d.regs.rbp.toBitVec - d.regs.r14.toBitVec := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  clear_value v st
  subst hv
  rw [jae_cond]
  by_cases hge : d.regs.r14.toBitVec.toNat ≤ d.regs.rbp.toBitVec.toNat
  · simp only [hge, decide_true, ↓reduceIte]
    exact .done _ (die_goal rest image isFile (die_unknown rest image isFile E _ inp hR.cell))
  · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hlt : d.regs.rbp.toNat < args.length := by
      have h1 : d.regs.r14.toBitVec.toNat = args.length := hR.argc
      have h2 : d.regs.rbp.toNat = d.regs.rbp.toBitVec.toNat := rfl
      omega
    obtain ⟨p, hc, -, -, hsep⟩ := hR.arg_sep hlt rfl
    sym =>
    kstep 1
    case h_mem => tactic => exact hsep
    case h_len => tactic => exact Int.toBytes_length _ _
    kstep 1
    tactic =>
    refine .done _ (digit_loop rest image isFile E inp himg args sp i hnext (args[d.regs.rbp.toNat]'hlt) _
      (hR.regs rfl rfl) hg hi hlt ?_ hN)
    show CStr d.dmem (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 p.toInt))) _
    rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
    exact hc

#guard_msgs (drop info) in
/-- 46 (`_start__value`): `--work-gib` or `--jobs` was read: `incq %rbp`, then `work_arg_run`. `hN`: what the reading knows of the file's
name two arguments on, after the number. -/
theorem work_inc_run (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (hR : Reading image himg args sp d.regs d.df d.dmem) (hg : Nums d.regs) (hidx : d.regs.rbp.toNat = i)
    (hlt : i < args.length) (hN : Named args sp d.dmem d.regs.rbx.toBitVec (i + 2))
    (hnext : Next rest image isFile himg args sp inp i) :
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 46⟩, inp⟩ := by
  have hb := hR.argv.1
  apply sys_run rest image E
  sym =>
  kstep 1
  tactic =>
  rename_i vr str
  have hvr : vr = d.regs.rbp.toBitVec + 1 := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e1 : (1 : BitVec 64).toNat = 1 := rfl
  have e2 : d.regs.rbp.toNat = d.regs.rbp.toBitVec.toNat := rfl
  have hidx' : vr.toNat = i + 1 := by
    rw [hvr, BitVec.toNat_add, e1]
    omega
  refine .done _ (work_arg_run rest image isFile E _ inp himg args sp i (hR.regs rfl rfl) hg ?_ ?_ hnext)
  · show i ≤ vr.toNat
    omega
  · show Named args sp d.dmem d.regs.rbx.toBitVec (vr.toNat + 1)
    rw [hidx']
    exact hN

#guard_msgs (drop info) in
/-- 32: the byte 10 of the argument against the zero byte of `--work-gib`; another byte is a failure. Else the
argument is `--work-gib` (`eq_of_pre`), and the next argument after its number is two arguments on. -/
theorem cmp_b10 (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat) (s : List UInt8)
    (hR : Round image himg args sp i s d.regs d.df d.dmem) (hk : 10 ≤ s.length)
    (hp : Pre s workGib 10) (hnext : Next rest image isFile himg args sp inp i) :
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 32⟩, inp⟩ := by
  have hfs := hR.str.sep (10 : Int64) (k := 10) rfl hk
  apply sys_run rest image E
  sym =>
  kstep 1
  case h_mem => tactic => exact hfs
  case h_len => tactic => rfl
  kstep 1
  tactic =>
  refine all_ite (fun _ => ?_) (fun hc => ?_)
  · exact .done _ (die_goal rest image isFile (die_unknown rest image isFile E _ inp hR.toReading.cell))
  · have hbc : (cbyte s 10).toBitVec = 0#8 :=
      Classical.byContradiction fun hn => hc ((jne_cond (cbyte s 10) 0#8).trans (decide_eq_true hn))
    have hs : s = workGib := eq_of_pre hR.str.2.1 (by decide) (hp.succ hbc rfl)
    sym =>
    kstep 2
    tactic =>
    have hN := hR.named.number (.inl hs) hR.arg
    have hgib := hR.gib
    have hidx := hR.idx
    refine .done _ (work_inc_run rest image isFile E _ inp himg args sp i (hR.toReading.regs ?_ ?_) ?_ ?_ hR.lt ?_ hnext)
    · rfl
    · rfl
    · exact hgib
    · exact hidx
    · exact hN

#guard_msgs (drop info) in
/-- 30: the byte 9 of the argument against 'b' of `--work-gib`; another byte is a failure. -/
theorem cmp_b9 (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat) (s : List UInt8)
    (hR : Round image himg args sp i s d.regs d.df d.dmem) (hk : 9 ≤ s.length)
    (hp : Pre s workGib 9) (hnext : Next rest image isFile himg args sp inp i) :
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 30⟩, inp⟩ := by
  have hfs := hR.str.sep (9 : Int64) (k := 9) rfl hk
  apply sys_run rest image E
  sym =>
  kstep 1
  case h_mem => tactic => exact hfs
  case h_len => tactic => rfl
  kstep 1
  tactic =>
  refine all_ite (fun _ => ?_) (fun hc => ?_)
  · exact .done _ (die_goal rest image isFile (die_unknown rest image isFile E _ inp hR.toReading.cell))
  · have hbc : (cbyte s 9).toBitVec = 98#8 :=
      Classical.byContradiction fun hn => hc ((jne_cond (cbyte s 9) 98#8).trans (decide_eq_true hn))
    exact .done _ (cmp_b10 rest image isFile E _ inp himg args sp i s hR (cbyte_lt hbc (by decide))
      (hp.succ hbc rfl) hnext)

#guard_msgs (drop info) in
/-- 28: the byte 8 of the argument against 'i' of `--work-gib`; another byte is a failure. -/
theorem cmp_b8 (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat) (s : List UInt8)
    (hR : Round image himg args sp i s d.regs d.df d.dmem) (hk : 8 ≤ s.length)
    (hp : Pre s workGib 8) (hnext : Next rest image isFile himg args sp inp i) :
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 28⟩, inp⟩ := by
  have hfs := hR.str.sep (8 : Int64) (k := 8) rfl hk
  apply sys_run rest image E
  sym =>
  kstep 1
  case h_mem => tactic => exact hfs
  case h_len => tactic => rfl
  kstep 1
  tactic =>
  refine all_ite (fun _ => ?_) (fun hc => ?_)
  · exact .done _ (die_goal rest image isFile (die_unknown rest image isFile E _ inp hR.toReading.cell))
  · have hbc : (cbyte s 8).toBitVec = 105#8 :=
      Classical.byContradiction fun hn => hc ((jne_cond (cbyte s 8) 105#8).trans (decide_eq_true hn))
    exact .done _ (cmp_b9 rest image isFile E _ inp himg args sp i s hR (cbyte_lt hbc (by decide))
      (hp.succ hbc rfl) hnext)

#guard_msgs (drop info) in
/-- 26: the byte 7 of the argument against 'g' of `--work-gib`; another byte is a failure. -/
theorem cmp_b7 (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat) (s : List UInt8)
    (hR : Round image himg args sp i s d.regs d.df d.dmem) (hk : 7 ≤ s.length)
    (hp : Pre s workGib 7) (hnext : Next rest image isFile himg args sp inp i) :
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 26⟩, inp⟩ := by
  have hfs := hR.str.sep (7 : Int64) (k := 7) rfl hk
  apply sys_run rest image E
  sym =>
  kstep 1
  case h_mem => tactic => exact hfs
  case h_len => tactic => rfl
  kstep 1
  tactic =>
  refine all_ite (fun _ => ?_) (fun hc => ?_)
  · exact .done _ (die_goal rest image isFile (die_unknown rest image isFile E _ inp hR.toReading.cell))
  · have hbc : (cbyte s 7).toBitVec = 103#8 :=
      Classical.byContradiction fun hn => hc ((jne_cond (cbyte s 7) 103#8).trans (decide_eq_true hn))
    exact .done _ (cmp_b8 rest image isFile E _ inp himg args sp i s hR (cbyte_lt hbc (by decide))
      (hp.succ hbc rfl) hnext)

#guard_msgs (drop info) in
/-- 24: the byte 6 of the argument against '-' of `--work-gib`; another byte is a failure. -/
theorem cmp_b6 (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat) (s : List UInt8)
    (hR : Round image himg args sp i s d.regs d.df d.dmem) (hk : 6 ≤ s.length)
    (hp : Pre s workGib 6) (hnext : Next rest image isFile himg args sp inp i) :
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 24⟩, inp⟩ := by
  have hfs := hR.str.sep (6 : Int64) (k := 6) rfl hk
  apply sys_run rest image E
  sym =>
  kstep 1
  case h_mem => tactic => exact hfs
  case h_len => tactic => rfl
  kstep 1
  tactic =>
  refine all_ite (fun _ => ?_) (fun hc => ?_)
  · exact .done _ (die_goal rest image isFile (die_unknown rest image isFile E _ inp hR.toReading.cell))
  · have hbc : (cbyte s 6).toBitVec = 45#8 :=
      Classical.byContradiction fun hn => hc ((jne_cond (cbyte s 6) 45#8).trans (decide_eq_true hn))
    exact .done _ (cmp_b7 rest image isFile E _ inp himg args sp i s hR (cbyte_lt hbc (by decide))
      (hp.succ hbc rfl) hnext)

#guard_msgs (drop info) in
/-- 22: the byte 5 of the argument against 'k' of `--work-gib`; another byte is a failure. -/
theorem cmp_b5 (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat) (s : List UInt8)
    (hR : Round image himg args sp i s d.regs d.df d.dmem) (hk : 5 ≤ s.length)
    (hp : Pre s workGib 5) (hnext : Next rest image isFile himg args sp inp i) :
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 22⟩, inp⟩ := by
  have hfs := hR.str.sep (5 : Int64) (k := 5) rfl hk
  apply sys_run rest image E
  sym =>
  kstep 1
  case h_mem => tactic => exact hfs
  case h_len => tactic => rfl
  kstep 1
  tactic =>
  refine all_ite (fun _ => ?_) (fun hc => ?_)
  · exact .done _ (die_goal rest image isFile (die_unknown rest image isFile E _ inp hR.toReading.cell))
  · have hbc : (cbyte s 5).toBitVec = 107#8 :=
      Classical.byContradiction fun hn => hc ((jne_cond (cbyte s 5) 107#8).trans (decide_eq_true hn))
    exact .done _ (cmp_b6 rest image isFile E _ inp himg args sp i s hR (cbyte_lt hbc (by decide))
      (hp.succ hbc rfl) hnext)

#guard_msgs (drop info) in
/-- 20: the byte 4 of the argument against 'r' of `--work-gib`; another byte is a failure. -/
theorem cmp_b4 (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat) (s : List UInt8)
    (hR : Round image himg args sp i s d.regs d.df d.dmem) (hk : 4 ≤ s.length)
    (hp : Pre s workGib 4) (hnext : Next rest image isFile himg args sp inp i) :
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 20⟩, inp⟩ := by
  have hfs := hR.str.sep (4 : Int64) (k := 4) rfl hk
  apply sys_run rest image E
  sym =>
  kstep 1
  case h_mem => tactic => exact hfs
  case h_len => tactic => rfl
  kstep 1
  tactic =>
  refine all_ite (fun _ => ?_) (fun hc => ?_)
  · exact .done _ (die_goal rest image isFile (die_unknown rest image isFile E _ inp hR.toReading.cell))
  · have hbc : (cbyte s 4).toBitVec = 114#8 :=
      Classical.byContradiction fun hn => hc ((jne_cond (cbyte s 4) 114#8).trans (decide_eq_true hn))
    exact .done _ (cmp_b5 rest image isFile E _ inp himg args sp i s hR (cbyte_lt hbc (by decide))
      (hp.succ hbc rfl) hnext)

#guard_msgs (drop info) in
/-- 18: the byte 3 of the argument against 'o' of `--work-gib`; another byte is a failure. -/
theorem cmp_b3 (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat) (s : List UInt8)
    (hR : Round image himg args sp i s d.regs d.df d.dmem) (hk : 3 ≤ s.length)
    (hp : Pre s workGib 3) (hnext : Next rest image isFile himg args sp inp i) :
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 18⟩, inp⟩ := by
  have hfs := hR.str.sep (3 : Int64) (k := 3) rfl hk
  apply sys_run rest image E
  sym =>
  kstep 1
  case h_mem => tactic => exact hfs
  case h_len => tactic => rfl
  kstep 1
  tactic =>
  refine all_ite (fun _ => ?_) (fun hc => ?_)
  · exact .done _ (die_goal rest image isFile (die_unknown rest image isFile E _ inp hR.toReading.cell))
  · have hbc : (cbyte s 3).toBitVec = 111#8 :=
      Classical.byContradiction fun hn => hc ((jne_cond (cbyte s 3) 111#8).trans (decide_eq_true hn))
    exact .done _ (cmp_b4 rest image isFile E _ inp himg args sp i s hR (cbyte_lt hbc (by decide))
      (hp.succ hbc rfl) hnext)

#guard_msgs (drop info) in
/-- 16: the byte 2 of the argument against 'w'; another byte is a failure. -/
theorem cmp_w2 (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat) (s : List UInt8)
    (hR : Round image himg args sp i s d.regs d.df d.dmem) (hk : 2 ≤ s.length)
    (hp : Pre s workGib 2) (hnext : Next rest image isFile himg args sp inp i) :
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 16⟩, inp⟩ := by
  have hfs := hR.str.sep (2 : Int64) (k := 2) rfl hk
  apply sys_run rest image E
  sym =>
  kstep 1
  case h_mem => tactic => exact hfs
  case h_len => tactic => rfl
  kstep 1
  tactic =>
  refine all_ite (fun _ => ?_) (fun hc => ?_)
  · exact .done _ (die_goal rest image isFile (die_unknown rest image isFile E _ inp hR.toReading.cell))
  · have hbc : (cbyte s 2).toBitVec = 119#8 :=
      Classical.byContradiction fun hn => hc ((jne_cond (cbyte s 2) 119#8).trans (decide_eq_true hn))
    exact .done _ (cmp_b3 rest image isFile E _ inp himg args sp i s hR (cbyte_lt hbc (by decide))
      (hp.succ hbc rfl) hnext)

#guard_msgs (drop info) in
/-- 43: the byte 6 of the argument against the zero byte of `--jobs`; another byte is a failure. Else the
argument is `--jobs` (`eq_of_pre`), and the next argument after its number is two arguments on. -/
theorem cmp_j6 (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat) (s : List UInt8)
    (hR : Round image himg args sp i s d.regs d.df d.dmem) (hk : 6 ≤ s.length)
    (hp : Pre s jobsArg 6) (hnext : Next rest image isFile himg args sp inp i) :
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 43⟩, inp⟩ := by
  have hfs := hR.str.sep (6 : Int64) (k := 6) rfl hk
  apply sys_run rest image E
  sym =>
  kstep 1
  case h_mem => tactic => exact hfs
  case h_len => tactic => rfl
  kstep 1
  tactic =>
  refine all_ite (fun _ => ?_) (fun hc => ?_)
  · exact .done _ (die_goal rest image isFile (die_unknown rest image isFile E _ inp hR.toReading.cell))
  · have hbc : (cbyte s 6).toBitVec = 0#8 :=
      Classical.byContradiction fun hn => hc ((jne_cond (cbyte s 6) 0#8).trans (decide_eq_true hn))
    have hs : s = jobsArg := eq_of_pre hR.str.2.1 (by decide) (hp.succ hbc rfl)
    sym =>
    kstep 1
    tactic =>
    have hN := hR.named.number (.inr hs) hR.arg
    have hgib := hR.gib
    have hidx := hR.idx
    refine .done _ (work_inc_run rest image isFile E _ inp himg args sp i (hR.toReading.regs ?_ ?_) ?_ ?_ hR.lt ?_ hnext)
    · rfl
    · rfl
    · exact hgib
    · exact hidx
    · exact hN

#guard_msgs (drop info) in
/-- 41: the byte 5 of the argument against 's' of `--jobs`; another byte is a failure. -/
theorem cmp_j5 (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat) (s : List UInt8)
    (hR : Round image himg args sp i s d.regs d.df d.dmem) (hk : 5 ≤ s.length)
    (hp : Pre s jobsArg 5) (hnext : Next rest image isFile himg args sp inp i) :
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 41⟩, inp⟩ := by
  have hfs := hR.str.sep (5 : Int64) (k := 5) rfl hk
  apply sys_run rest image E
  sym =>
  kstep 1
  case h_mem => tactic => exact hfs
  case h_len => tactic => rfl
  kstep 1
  tactic =>
  refine all_ite (fun _ => ?_) (fun hc => ?_)
  · exact .done _ (die_goal rest image isFile (die_unknown rest image isFile E _ inp hR.toReading.cell))
  · have hbc : (cbyte s 5).toBitVec = 115#8 :=
      Classical.byContradiction fun hn => hc ((jne_cond (cbyte s 5) 115#8).trans (decide_eq_true hn))
    exact .done _ (cmp_j6 rest image isFile E _ inp himg args sp i s hR (cbyte_lt hbc (by decide))
      (hp.succ hbc rfl) hnext)

#guard_msgs (drop info) in
/-- 39: the byte 4 of the argument against 'b' of `--jobs`; another byte is a failure. -/
theorem cmp_j4 (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat) (s : List UInt8)
    (hR : Round image himg args sp i s d.regs d.df d.dmem) (hk : 4 ≤ s.length)
    (hp : Pre s jobsArg 4) (hnext : Next rest image isFile himg args sp inp i) :
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 39⟩, inp⟩ := by
  have hfs := hR.str.sep (4 : Int64) (k := 4) rfl hk
  apply sys_run rest image E
  sym =>
  kstep 1
  case h_mem => tactic => exact hfs
  case h_len => tactic => rfl
  kstep 1
  tactic =>
  refine all_ite (fun _ => ?_) (fun hc => ?_)
  · exact .done _ (die_goal rest image isFile (die_unknown rest image isFile E _ inp hR.toReading.cell))
  · have hbc : (cbyte s 4).toBitVec = 98#8 :=
      Classical.byContradiction fun hn => hc ((jne_cond (cbyte s 4) 98#8).trans (decide_eq_true hn))
    exact .done _ (cmp_j5 rest image isFile E _ inp himg args sp i s hR (cbyte_lt hbc (by decide))
      (hp.succ hbc rfl) hnext)

#guard_msgs (drop info) in
/-- 37: the byte 3 of the argument against 'o' of `--jobs`; another byte is a failure. -/
theorem cmp_j3 (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat) (s : List UInt8)
    (hR : Round image himg args sp i s d.regs d.df d.dmem) (hk : 3 ≤ s.length)
    (hp : Pre s jobsArg 3) (hnext : Next rest image isFile himg args sp inp i) :
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 37⟩, inp⟩ := by
  have hfs := hR.str.sep (3 : Int64) (k := 3) rfl hk
  apply sys_run rest image E
  sym =>
  kstep 1
  case h_mem => tactic => exact hfs
  case h_len => tactic => rfl
  kstep 1
  tactic =>
  refine all_ite (fun _ => ?_) (fun hc => ?_)
  · exact .done _ (die_goal rest image isFile (die_unknown rest image isFile E _ inp hR.toReading.cell))
  · have hbc : (cbyte s 3).toBitVec = 111#8 :=
      Classical.byContradiction fun hn => hc ((jne_cond (cbyte s 3) 111#8).trans (decide_eq_true hn))
    exact .done _ (cmp_j4 rest image isFile E _ inp himg args sp i s hR (cbyte_lt hbc (by decide))
      (hp.succ hbc rfl) hnext)

#guard_msgs (drop info) in
/-- 14: the byte 2 of the argument against 'j': `--jobs` (`cmp_j3`), else `--work-gib` (`cmp_w2`). -/
theorem cmp_b2 (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat) (s : List UInt8)
    (hR : Round image himg args sp i s d.regs d.df d.dmem) (hk : 2 ≤ s.length)
    (hp : Pre s workGib 2) (hnext : Next rest image isFile himg args sp inp i) :
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 14⟩, inp⟩ := by
  have hfs := hR.str.sep (2 : Int64) (k := 2) rfl hk
  apply sys_run rest image E
  sym =>
  kstep 1
  case h_mem => tactic => exact hfs
  case h_len => tactic => rfl
  kstep 1
  tactic =>
  refine all_ite (fun hc => ?_) (fun _ => ?_)
  · have hbc : (cbyte s 2).toBitVec = 106#8 :=
      Classical.byContradiction fun hn => by
        have h1 := (jne_cond (cbyte s 2) 106#8).trans (decide_eq_true hn)
        rw [Bool.not_eq_true'] at h1
        exact Bool.false_ne_true (h1.symm.trans hc)
    have hp' : Pre s jobsArg 2 := fun j hj => (hp j hj).trans (by
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl <;> rfl)
    rw [label_place rest (n := 36) (s := "_start__jobs") rfl]
    exact .done _ (cmp_j3 rest image isFile E _ inp himg args sp i s hR (cbyte_lt hbc (by decide))
      (hp'.succ hbc rfl) hnext)
  · exact .done _ (cmp_w2 rest image isFile E _ inp himg args sp i s hR hk hp hnext)

#guard_msgs (drop info) in
/-- 12: the byte 1 of the argument against '-'; another byte is a failure. -/
theorem cmp_b1 (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat) (s : List UInt8)
    (hR : Round image himg args sp i s d.regs d.df d.dmem) (hk : 1 ≤ s.length)
    (hp : Pre s workGib 1) (hnext : Next rest image isFile himg args sp inp i) :
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 12⟩, inp⟩ := by
  have hfs := hR.str.sep (1 : Int64) (k := 1) rfl hk
  apply sys_run rest image E
  sym =>
  kstep 1
  case h_mem => tactic => exact hfs
  case h_len => tactic => rfl
  kstep 1
  tactic =>
  refine all_ite (fun _ => ?_) (fun hc => ?_)
  · exact .done _ (die_goal rest image isFile (die_unknown rest image isFile E _ inp hR.toReading.cell))
  · have hbc : (cbyte s 1).toBitVec = 45#8 :=
      Classical.byContradiction fun hn => hc ((jne_cond (cbyte s 1) 45#8).trans (decide_eq_true hn))
    exact .done _ (cmp_b2 rest image isFile E _ inp himg args sp i s hR (cbyte_lt hbc (by decide))
      (hp.succ hbc rfl) hnext)

#guard_msgs (drop info) in
/-- 10: the byte 0 of the argument against '-'; another byte: the argument does not begin with `-`
(`file_run`). -/
theorem cmp_b0 (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat) (s : List UInt8)
    (hR : Round image himg args sp i s d.regs d.df d.dmem) (hk : 0 ≤ s.length)
    (hnext : Next rest image isFile himg args sp inp i) :
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 10⟩, inp⟩ := by
  have hfs := hR.str.sep (0 : Int64) (k := 0) rfl hk
  apply sys_run rest image E
  sym =>
  kstep 1
  case h_mem => tactic => exact hfs
  case h_len => tactic => rfl
  kstep 1
  tactic =>
  refine all_ite (fun hne => ?_) (fun hc => ?_)
  · have hd : (cbyte s 0).toBitVec ≠ 45#8 := of_decide_eq_true ((jne_cond (cbyte s 0) 45#8).symm.trans hne)
    exact .done _ (file_run rest image isFile E _ inp himg args sp i s hR (head_ne hd) hnext)
  · have hbc : (cbyte s 0).toBitVec = 45#8 :=
      Classical.byContradiction fun hn => hc ((jne_cond (cbyte s 0) 45#8).trans (decide_eq_true hn))
    exact .done _ (cmp_b1 rest image isFile E _ inp himg args sp i s hR (cbyte_lt hbc (by decide))
      ((Pre.zero s workGib).succ hbc rfl) hnext)

#guard_msgs (drop info) in
/-- 6 (`_start__arg`), one round of the loop over the arguments: no argument is left: `_start__parsed`, in the
state `Parsed`. Else the argument's address is read and its bytes are compared (`cmp_b0`). -/
theorem arg_run (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64)
    (hR : Reading image himg args sp d.regs d.df d.dmem)
    (hg : Nums d.regs)
    (hN : Named args sp d.dmem d.regs.rbx.toBitVec d.regs.rbp.toNat)
    (hfile : ∀ path : List UInt8, fileArgPar (args.drop 1) = some path → isFile path)
    (hnext : d.regs.rbp.toNat < args.length → Next rest image isFile himg args sp inp d.regs.rbp.toNat) :
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 6⟩, inp⟩ := by
  apply sys_run rest image E
  sym =>
  kstep 2
  tactic =>
  rename_i v st
  have hv : v = d.regs.rbp.toBitVec - d.regs.r14.toBitVec := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  clear_value v st
  subst hv
  rw [jae_cond]
  by_cases hge : d.regs.r14.toBitVec.toNat ≤ d.regs.rbp.toBitVec.toNat
  · simp only [hge, decide_true, ↓reduceIte]
    exact .done _ (.done _ (Or.inr ⟨rfl, rfl, parsed_of image isFile
      (d := { regs := d.regs, zmms := d.zmms, status := st, df := d.df, dmem := d.dmem }) hR hg hN hfile, hg.2⟩))
  · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hlt : d.regs.rbp.toNat < args.length := by
      have h1 : d.regs.r14.toBitVec.toNat = args.length := hR.argc
      have h2 : d.regs.rbp.toNat = d.regs.rbp.toBitVec.toNat := rfl
      omega
    obtain ⟨p, hc, hnz, hoff, hsep⟩ := hR.arg_sep hlt rfl
    sym =>
    kstep 1
    case h_mem => tactic => exact hsep
    case h_len => tactic => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    have e : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 p.toInt)) = p := BitVec.ofInt_ofBytes_toBytes 64 8 rfl p
    refine .done _ (cmp_b0 rest image isFile E _ inp himg args sp _ (args[d.regs.rbp.toNat]'hlt)
      ⟨hR.regs rfl rfl, hg, rfl, hlt, ?_, List.getElem?_eq_getElem hlt, ?_, ?_, hN⟩ (Nat.zero_le _) (hnext hlt))
    · show CStr d.dmem (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 p.toInt))) _
      rw [e]
      exact hc
    · show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 p.toInt)) ≠ 0#64
      rw [e]
      exact hnz
    · show ∀ x : BitVec 64, (x - BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 p.toInt))).toNat ≤ _ → _
      rw [e]
      exact hoff

/-- 6 (`_start__arg`): the loop over the arguments ends the reading of the command line, by induction on the
arguments left. -/
theorem arg_loop (E : @OsEntries (host rest)) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64)
    (hfile : ∀ path : List UInt8, fileArgPar (args.drop 1) = some path → isFile path) (n : Nat) :
    ∀ d : MachineData, Reading image himg args sp d.regs d.df d.dmem →
      Nums d.regs →
      Named args sp d.dmem d.regs.rbx.toBitVec d.regs.rbp.toNat →
      args.length ≤ d.regs.rbp.toNat + n →
      Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
        ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 6⟩, inp⟩ := by
  induction n with
  | zero =>
    intro d hR hg hN hn
    exact arg_run rest image isFile E d inp himg args sp hR hg hN hfile fun hlt => absurd hlt (by omega)
  | succ n ih =>
    intro d hR hg hN hn
    exact arg_run rest image isFile E d inp himg args sp hR hg hN hfile
      fun _ d' hR' hg' hi' hN' => ih d' hR' hg' hN' (by omega)

#guard_msgs (drop info) in
/-- 0 (`_start`), the kernel's entry: the number of arguments is read; no file, 21 GiB, 4 jobs; the argument index 1;
then the loop over the arguments (`arg_loop`). -/
theorem start_run (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64)
    (hrsp : d.regs.rsp.toBitVec = sp) (hdf : d.df = false) (hal : sp.toNat % 16 = 0)
    (hstack : ∀ x : BitVec 64, (x - (sp - 8#64)).toNat < 8 → x ∈ d.dmem)
    (hapart : ∀ x : BitVec 64, (x - (sp - 8#64)).toNat < 8 → ¬ image x.toNat)
    (htab : himg.KMatches d.dmem)
    (htoff : ∀ x : BitVec 64, (x - (sp - 8#64)).toNat < 8 → himg.phys x = none)
    (hargs : ArgsAt d.dmem sp args)
    (hfile : ∀ path : List UInt8, fileArgPar (args.drop 1) = some path → isFile path) :
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 0⟩, inp⟩ := by
  have hb := hargs.1
  have hfs := focus hargs.2.1 (by rw [Int.toBytes_length]; omega)
  have ea : BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 d.regs.rsp.toNat).toInt + BitVec.ofInt 64 0 +
      BitVec.ofInt 64 (Int64.toInt 0)) = sp := by
    rw [addr_disp d.regs.rsp 0, hrsp]
    exact BitVec.add_zero _
  rw [← ea] at hfs
  apply sys_run rest image E
  sym =>
  kstep 1
  case h_mem => tactic => exact hfs
  case h_len => tactic => exact Int.toBytes_length _ _
  kstep 4
  tactic =>
  refine .done _ (arg_loop rest image isFile E inp himg args sp hfile args.length _
    ⟨hrsp, hdf, hal, hstack, hapart, htab, htoff, hargs, size_roundtrip args.length (by omega)⟩ ?_ ?_ ?_)
  · show (1 ≤ (21#64 : BitVec 64).toNat ∧ (21#64 : BitVec 64).toNat ≤ 65536) ∧
      (1 ≤ (4#64 : BitVec 64).toNat ∧ (4#64 : BitVec 64).toNat ≤ 16)
    decide
  · rename_i vb _
    have hb0 : BitVec.setWidth 64 vb = 0#64 := by simp (config := { zetaDelta := true })
    exact Or.inl ⟨hb0, rfl⟩
  · omega

/-- **The reading of the command line**: from the kernel's entry state every run of the process ends with a
failure line and the exit status 125, or reaches `_start__parsed` in the state `Parsed`. -/
theorem args_read (E : @OsEntries (host rest)) : ArgsRead rest image isFile := by
  rintro himg args ⟨⟨d, pc⟩, inp⟩ hs hfile
  have hpc : pc = (Text.Start.code ++ rest).toExecutable.addrOf 0 := hs.pc
  subst hpc
  have hinp : inp = none := hs.input
  subst hinp
  exact start_run rest image isFile E d none himg args d.regs.rsp.toBitVec rfl hs.df hs.aligned hs.stack
    hs.stackApart hs.tablesIn hs.tablesOff hs.argv hfile

#print axioms args_read

end Doppio.Par.Fork
