module

public import Doppio.Start.Fail
public import Doppio.Start.CommandLine
import all Doppio.Start.Text
import Kraken.Tactics
import Kraken.X64.Sep
import all Kraken.ToBytes

open Kraken.X64

/-!
# The reading of the command line

THE THEOREM: `args_read`. From the kernel's entry state with the command line `args` (`StartState`) every run of
the process ends with a failure line and the exit status 125, or reaches the directive `_start__parsed` (62) in
the state `Parsed`, with no file opened, where the second half of the proof takes over (`Doppio/Start/Setup.lean`): `rbx` is
0, or it is the address of the FILE of `args` (`fileArg`, `Doppio/Start/CommandLine.lean`). It holds for every rest of the
program, every layout, every set `image`, and every set `isFile` of names that holds the FILE of `args`.

The statement:

* `ArgsAt` (`Doppio/Start/CommandLine.lean`), `CStr` (`Doppio/Start/Os.lean`): the command line in memory, as the
  kernel leaves it: the number of arguments at `rsp`, then the address of each argument; an argument is its bytes,
  none of them zero, and a zero byte. No argument's address is 0, and no byte of an argument is one of the 8
  bytes below `rsp`.
* `StartState`: the kernel's entry state: the first directive of the start code, the direction flag clear, `rsp`
  16-byte aligned, 8 bytes of mapped stack below it (apart from the binary's own image and from the text's
  image), the text's image in memory, the command line `args` at `rsp`, no file opened.
* `ArgPost`, `ArgsRead`: where the reading ends, and the statement itself.

The proof follows the first 62 directives of the start code, one lemma for each stretch. `Reading` is what holds
of the registers and of the memory all along; it is a predicate of the registers, the direction flag and the memory, so
it holds unchanged of a state whose status flags alone differ. `Named` is what the reading knows of the file's name at
the head of the loop over the arguments, with the argument index `i`: no file was named (`rbx` is 0) and the FILE of the
command line is the FILE of the arguments from `i` on; or `rbx` is the address of the FILE of the command line. Each way
through a round keeps it (`Named.file`, `Named.work`); a failure ends the run.

* `start_run` (0): the number of arguments, no file, 21 GiB, the first argument.
* `arg_loop` (5): the loop over the arguments, by induction on the arguments left; `arg_run` is one round. No
  argument left: `_start__parsed`. Else the argument's address is read.
* `cmp_b0` to `cmp_b10`: the bytes of the argument against `--work-gib`, one lemma of one shape for each of the eleven
  `cmpb`. A byte is read only after the bytes before it were found not to be zero, so every read is a byte of the
  argument or its zero byte. Each lemma hands on what the comparisons before it have found (`Pre`); after the comparison
  of the zero byte the argument is the option, byte for byte (`eq_of_pre`).
* `file_run` (55), `next_run` (59): an argument that does not begin with `-`, which is a failure when a file
  was named before it and the FILE of the command line else; the next argument.
* `work_inc_run` (31), `work_arg_run` (32): `--work-gib` and the address of the number after it;
  `digit_loop` (36): the loop over the number's bytes, by induction on the bytes left, `digit_body` one round;
  `number_run` (49): the number's end.

What the theorem does not say: that the number of GiB is the one the command line spells. `Parsed` asks of it only that
it is from 1 to 65536, which the start code's last two tests of the number give; the proof does not follow the number's
value. The tests of the start code compare it.
-/

@[expose] public section

namespace ConLecheX86.Start

open Kraken (WellFormedLayout Labels)
open ConLecheX86.Text ConLecheX86.Check
open Std Std.ExtHashMap

variable (rest : Program) [L : WellFormedLayout (Start.code ++ rest)] (image : Nat → Prop)

/-- **The kernel's entry state**, with the command line `args` (the program's name first). -/
structure StartState (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (p : Proc) : Prop where
  pc : p.m.pc = (Start.code ++ rest).toExecutable.addrOf 0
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
    (q.m.pc = (Start.code ++ rest).toExecutable.addrOf 62 ∧ q.input = inp ∧
      Parsed image isFile himg q.m.data)

/-- **The reading of the command line**: from the kernel's entry state with the command line `args`, when the FILE of
`args` counts as FILE (`isFile`), every run of the process ends (a failure line and the exit status 125) or reaches
`_start__parsed` in the state `Parsed` and with no file opened: `rbx` is 0 or the address of a name that counts as
FILE. -/
def ArgsRead : Prop :=
  ∀ (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (p : Proc), StartState rest image himg args p →
    (∀ path : List UInt8, fileArg (args.drop 1) = some path → isFile path) →
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg none) p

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

/-- The eight bytes of a number below 2^63, read back as a 64-bit word, are the number. -/
theorem size_roundtrip (n : Nat) (h : n < 2 ^ 63) :
    (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (n : Int)))).toNat = n := by
  have := BitVec.ofInt_ofBytes_toBytes 64 8 rfl (BitVec.ofNat 64 n)
  rw [toInt_small n h] at this
  rw [this, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

open X86WP.Heap in
/-- **The state while the command line is read** (from `_start__arg` on), as facts about the registers `r`,
the direction flag and the memory `m` (the status flags and the vector registers do not matter): `rsp` is the kernel's
entry stack pointer `sp`; the 8 bytes below `sp` are mapped, apart from the binary's own image and
from the text's image; the text's image is in memory; the command line `args` is at `sp`; `r14` is the number of
arguments. -/
structure Reading (himg : Heap) (args : List (List UInt8)) (sp : BitVec 64) (r : Reg64s) (df : Bool)
    (m : DataMem) : Prop where
  rsp : r.rsp.toBitVec = sp
  df : df = false
  aligned : sp.toNat % 16 = 0
  stack : ∀ x : BitVec 64, (x - (sp - 8#64)).toNat < 8 → x ∈ m
  stackApart : ∀ x : BitVec 64, (x - (sp - 8#64)).toNat < 8 → ¬ image x.toNat
  tablesIn : himg.KMatches m
  tablesOff : ∀ x : BitVec 64, (x - (sp - 8#64)).toNat < 8 → himg.phys x = none
  argv : ArgsAt m sp args
  argc : r.r14.toNat = args.length

/-- `fileArg`, as one equation. -/
theorem fileArg_cons (a : List UInt8) (as : List (List UInt8)) :
    fileArg (a :: as) =
      if a.head? = some 45 then (if a = workGib then fileArg (as.drop 1) else fileArg as) else some a := by
  cases as <;> rfl

/-- The arguments from the argument `i` on, when that argument is `s`. -/
theorem drop_of_arg {args : List (List UInt8)} {i : Nat} {s : List UInt8} (h : args[i]? = some s) :
    args.drop i = s :: args.drop (i + 1) := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact List.drop_eq_getElem_cons hi

/-- **What the reading knows of the file's name**, at the head of the loop over the arguments with the argument
index `i`: no file was named (`rbx` is 0), and the FILE of the command line is the FILE of the arguments from `i`
on; or `rbx` is the address of the FILE of the command line, a name in the memory `m` none of whose bytes, the zero
byte counted, is one of the 8 bytes below `sp`. -/
def Named (args : List (List UInt8)) (sp : BitVec 64) (m : DataMem) (rbx : BitVec 64) (i : Nat) : Prop :=
  (rbx = 0#64 ∧ fileArg (args.drop 1) = fileArg (args.drop i)) ∨
  (rbx ≠ 0#64 ∧ ∃ name : List UInt8, fileArg (args.drop 1) = some name ∧ CStr m rbx name ∧
    ∀ x : BitVec 64, (x - rbx).toNat ≤ name.length → ¬ (x - (sp - 8#64)).toNat < 8)

/-- The argument `i` is `--work-gib`: the argument `i + 1` is its number, the next argument is `i + 2`. -/
theorem Named.work {args : List (List UInt8)} {sp : BitVec 64} {m : DataMem} {rbx : BitVec 64} {i : Nat}
    (h : Named args sp m rbx i) (ha : args[i]? = some workGib) : Named args sp m rbx (i + 2) := by
  rcases h with ⟨h0, hf⟩ | h
  · refine Or.inl ⟨h0, ?_⟩
    rw [hf, drop_of_arg ha, fileArg_cons, ite_eq_left (show workGib.head? = some 45 from rfl), ite_eq_left rfl,
      List.drop_drop]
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

variable {image} in
/-- The eight bytes below `rsp` are mapped. -/
theorem Reading.cell {himg : X86WP.Heap.Heap} {args : List (List UInt8)} {sp : BitVec 64} {r : Reg64s}
    {df : Bool} {m : DataMem} (h : Reading image himg args sp r df m) : Cell m (r.rsp.toBitVec - 8#64) := by
  intro i hi
  rw [h.rsp]
  exact h.stack _ (by rw [sub_add_ofNat (by omega)]; exact hi)

variable {image isFile} in
/-- At `_start__parsed` the state is `Parsed`: `rbx` is 0, or it is the address of the FILE of the command line,
which counts as FILE. -/
theorem Reading.parsed {himg : X86WP.Heap.Heap} {args : List (List UInt8)} {sp : BitVec 64} {d : MachineData}
    {i : Nat} (h : Reading image himg args sp d.regs d.df d.dmem)
    (hg : 1 ≤ d.regs.r12.toNat ∧ d.regs.r12.toNat ≤ 65536)
    (hN : Named args sp d.dmem d.regs.rbx.toBitVec i)
    (hfile : ∀ path : List UInt8, fileArg (args.drop 1) = some path → isFile path) :
    Parsed image isFile himg d := by
  have e : d.regs.rsp.toBitVec = sp := h.rsp
  refine ⟨⟨h.df, by rw [e]; exact h.aligned, h.cell, by rw [e]; exact h.stackApart, h.tablesIn,
    by rw [e]; exact h.tablesOff⟩, hg, ?_⟩
  intro hnz
  rcases hN with ⟨h0, -⟩ | ⟨-, name, hf, hc, hoff⟩
  · exact absurd h0 hnz
  · exact ⟨name, hc, hfile name hf, by rw [e]; exact hoff⟩

/-- A run that ends is a run that ends the reading of the command line. -/
theorem die_goal {himg : X86WP.Heap.Heap} {inp : Option Input} {p : Proc}
    (h : Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile) p) :
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp) p :=
  eventually_weaken _ _ _ _ (fun _ h => Or.inl h) h

variable {image} in
/-- The state with other registers than `rsp` and `r14` changed. -/
theorem Reading.regs {himg : X86WP.Heap.Heap} {args : List (List UInt8)} {sp : BitVec 64} {r r' : Reg64s}
    {df : Bool} {m : DataMem} (h : Reading image himg args sp r df m) (hsp : r'.rsp = r.rsp)
    (h14 : r'.r14 = r.r14) : Reading image himg args sp r' df m :=
  ⟨hsp ▸ h.rsp, h.df, h.aligned, h.stack, h.stackApart, h.tablesIn, h.tablesOff, h.argv, h14 ▸ h.argc⟩

/-- A byte read from memory, as a value. -/
theorem byte_val (b : UInt8) : BitVec.ofInt 8 (Int.ofBytes [b]) = b.toBitVec := by
  have h : Int.ofBytes [b] = (b.toNat : Int) := by simp [Int.ofBytes]
  rw [h]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt]
  have := b.toBitVec.isLt
  have e : b.toNat = b.toBitVec.toNat := rfl
  omega

/-- The condition of `jne` after `cmpb c, byte`: the byte is not `c`. -/
theorem jne_cond (b : UInt8) (c : BitVec 8) :
    (!((BitVec.ofInt 8 (Int.ofBytes [b]) - c) == BitVec.zero 8)) = decide (b.toBitVec ≠ c) := by
  rw [byte_val, Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, decide_eq_true_eq]
  constructor
  · intro h he
    apply h
    rw [he]
    exact BitVec.sub_self c
  · intro h he
    apply h
    have he' : b.toBitVec - c = 0#8 := he
    bv_omega

/-- The condition of `jae` after `cmp b, a`: `a` is at least `b`, unsigned. -/
theorem jae_cond (a b : BitVec 64) :
    (!((a - b).unsigned != a.unsigned - b.unsigned)) = decide (b.toNat ≤ a.toNat) := by
  have ha := a.isLt
  have hb := b.isLt
  have hs : (a - b).toNat = (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 := BitVec.toNat_sub a b
  rw [Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', bne_eq_false_iff_eq, decide_eq_true_eq, BitVec.unsigned]
  omega

/-- The byte `k` of the bytes `s` followed by a zero byte. -/
def cbyte (s : List UInt8) (k : Nat) : UInt8 := (s ++ [0]).getD k 0

/-- A byte that is not zero is a byte of `s`. -/
theorem cbyte_lt {s : List UInt8} {k : Nat} {c : BitVec 8} (h : (cbyte s k).toBitVec = c) (hc : c ≠ 0#8) :
    k + 1 ≤ s.length := by
  apply Classical.byContradiction
  intro hn
  apply hc
  rw [← h]
  have : cbyte s k = 0 := by
    unfold cbyte
    rw [List.getD_eq_getElem?_getD]
    by_cases hk : k = s.length
    · subst hk
      simp
    · rw [List.getElem?_eq_none (by simp; omega)]
      rfl
  rw [this]
  rfl

/-- **The names `s` and `l` have the same first `k` bytes**, the zero byte after each counted: what the byte
comparisons of an argument `s` against an option `l` have found after `k` of them. -/
def Pre (s l : List UInt8) (k : Nat) : Prop := ∀ j, j < k → cbyte s j = cbyte l j

/-- No byte compared. -/
theorem Pre.zero (s l : List UInt8) : Pre s l 0 := fun _ h => absurd h (Nat.not_lt_zero _)

/-- One more byte compared. -/
theorem Pre.succ {s l : List UInt8} {k : Nat} {c : BitVec 8} (h : Pre s l k) (hs : (cbyte s k).toBitVec = c)
    (hl : (cbyte l k).toBitVec = c) : Pre s l (k + 1) := by
  intro j hj
  by_cases hjk : j < k
  · exact h j hjk
  · have e : j = k := by omega
    subst e
    exact UInt8.toBitVec_inj.mp (hs.trans hl.symm)

/-- **The comparisons through the zero byte of `l` say that the argument is `l`**: two names with the same bytes
up to the zero byte of one are equal. -/
theorem eq_of_pre {l : List UInt8} : ∀ {s : List UInt8}, (0 : UInt8) ∉ s → (0 : UInt8) ∉ l →
    Pre s l (l.length + 1) → s = l := by
  induction l with
  | nil =>
    intro s hs _ h
    cases s with
    | nil => rfl
    | cons c t =>
      have h0 : c = 0 := h 0 (by decide)
      exact absurd (h0 ▸ List.mem_cons_self) hs
  | cons a l ih =>
    intro s hs hl h
    cases s with
    | nil =>
      have h0 : (0 : UInt8) = a := h 0 (by simp)
      exact absurd (h0 ▸ List.mem_cons_self) hl
    | cons c t =>
      have h0 : c = a := h 0 (by simp)
      have ht : t = l := ih (fun hm => hs (List.mem_cons_of_mem _ hm)) (fun hm => hl (List.mem_cons_of_mem _ hm))
        (fun j hj => h (j + 1) (by simp only [List.length_cons]; omega))
      rw [h0, ht]

/-- A name whose first byte is not `-` (an empty name has none) does not begin with `-`. -/
theorem head_ne {s : List UInt8} (h : (cbyte s 0).toBitVec ≠ 45#8) : s.head? ≠ some 45 := by
  cases s with
  | nil => exact fun h' => nomatch h'
  | cons c t =>
    intro h'
    apply h
    have e : c = 45 := Option.some.inj h'
    rw [e]
    rfl

/-- The byte `k` of a string in memory. -/
theorem CStr.byte {m : DataMem} {p : BitVec 64} {s : List UInt8} (h : CStr m p s) {k : Nat}
    (hk : k ≤ s.length) : HasAt m (p + BitVec.ofNat 64 k) [cbyte s k] := by
  intro i hi
  have hi0 : i = 0 := by
    have : i < 1 := hi
    omega
  subst hi0
  have hk' : k < (s ++ [0]).length := by rw [List.length_append]; simp; omega
  have h1 := h.1 k hk'
  have e : p + BitVec.ofNat 64 k + BitVec.ofNat 64 0 = p + BitVec.ofNat 64 k := by simp
  rw [e, h1]
  simp [cbyte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']

/-- **The byte `k` of the string at a register, split off the memory at the address Kraken computes for
`k(%reg)`**: what the load rule of a `cmpb` or `movzbl` wants. -/
theorem CStr.sep {m : DataMem} {p : UInt64} {s : List UInt8} (h : CStr m p.toBitVec s) (K : Int64) {k : Nat}
    (hK : K.toBitVec = BitVec.ofNat 64 k) (hk : k ≤ s.length) :
    (Eq ([cbyte s k].At (BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 p.toNat).toInt +
        BitVec.ofInt 64 0 + BitVec.ofInt 64 K.toInt))) ⋆
      Eq (without m (BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 p.toNat).toInt +
        BitVec.ofInt 64 0 + BitVec.ofInt 64 K.toInt)) [cbyte s k].length)) m := by
  rw [addr_disp p K, hK]
  exact focus (h.byte hk) (by simp)

/-- The rest of a string in memory after its first byte. -/
theorem CStr.tail {m : DataMem} {p : BitVec 64} {c : UInt8} {t : List UInt8} (h : CStr m p (c :: t)) :
    CStr m (p + 1#64) t := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun i hi => ?_, fun h0 => h2 (List.mem_cons_of_mem _ h0), ?_⟩
  · have hi' : i + 1 < (c :: t ++ [0]).length := by simp at hi ⊢; omega
    have := h1 (i + 1) hi'
    have e : p + BitVec.ofNat 64 (i + 1) = p + 1#64 + BitVec.ofNat 64 i := by
      rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 i)]
    rw [e] at this
    rw [this]
    rfl
  · simp only [List.length_cons] at h3
    have := BitVec.toNat_add p 1#64
    have e1 : (1#64 : BitVec 64).toNat = 1 := rfl
    omega

/-- **One round of the loop over the arguments**: the state of `Reading`; the number of GiB is at most 65536;
`rbp` is the index `i` of an argument, which is `s`; `rsi` is the address of the argument's bytes, it is not 0, and
none of the bytes, the zero byte counted, is one of the 8 bytes below `sp`; and what the reading knows of the
file's name at the index `i` (`Named`). -/
structure Round (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (s : List UInt8) (r : Reg64s) (df : Bool) (m : DataMem) : Prop
    extends Reading image himg args sp r df m where
  gib : 1 ≤ r.r12.toNat ∧ r.r12.toNat ≤ 65536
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
    (1 ≤ d'.regs.r12.toNat ∧ d'.regs.r12.toNat ≤ 65536) →
    i < d'.regs.rbp.toNat → Named args sp d'.dmem d'.regs.rbx.toBitVec d'.regs.rbp.toNat →
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
      ⟨⟨d', (Start.code ++ rest).toExecutable.addrOf 5⟩, inp⟩

set_option maxRecDepth 100000 in
/-- `_start__arg` is the directive 5 of the program. -/
theorem lbl_arg : @Labels.label! (Start.code ++ rest).toExecutable.labels "_start__arg" =
    (Start.code ++ rest).toExecutable.addrOf 5 :=
  Labels.label!_of_label? (Kraken.label?_eq_some_addrOf rfl)

#guard_msgs (drop info) in
/-- 59 (`_start__next`): the next argument: `incq %rbp`, and back to the loop's head. `hN`: what the reading
knows of the file's name at the next index. -/
theorem next_run (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (hR : Reading image himg args sp d.regs d.df d.dmem)
    (hg : 1 ≤ d.regs.r12.toNat ∧ d.regs.r12.toNat ≤ 65536)
    (hi : i ≤ d.regs.rbp.toNat) (hlt : d.regs.rbp.toNat < args.length)
    (hN : Named args sp d.dmem d.regs.rbx.toBitVec (d.regs.rbp.toNat + 1))
    (hnext : Next rest image isFile himg args sp inp i) :
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 59⟩, inp⟩ := by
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
/-- `_start__next` is the directive 59 of the program. -/
theorem lbl_next : @Labels.label! (Start.code ++ rest).toExecutable.labels "_start__next" =
    (Start.code ++ rest).toExecutable.addrOf 59 :=
  Labels.label!_of_label? (Kraken.label?_eq_some_addrOf rfl)

#guard_msgs (drop info) in
/-- 55 (`_start__file`): an argument that does not begin with `-`: a failure if a file was named already. Else
it is the FILE of the command line, and `rbx` becomes its address; then the next argument. -/
theorem file_run (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat) (s : List UInt8)
    (hR : Round image himg args sp i s d.regs d.df d.dmem) (hd : s.head? ≠ some 45)
    (hnext : Next rest image isFile himg args sp inp i) :
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 55⟩, inp⟩ := by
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
/-- 49 (`_start__number`): the end of the number of GiB: 0 or above 65536 is a failure; else the next
argument. -/
theorem number_run (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (hR : Reading image himg args sp d.regs d.df d.dmem)
    (hi : i ≤ d.regs.rbp.toNat) (hlt : d.regs.rbp.toNat < args.length)
    (hN : Named args sp d.dmem d.regs.rbx.toBitVec (d.regs.rbp.toNat + 1))
    (hnext : Next rest image isFile himg args sp inp i) :
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 49⟩, inp⟩ := by
  apply sys_run rest image E
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = d.regs.r12.toBitVec := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.and_self]
  refine all_ite (fun _ => ?_) (fun hz => ?_)
  · exact .done _ (die_goal rest image isFile (die_bad_number rest image isFile E _ inp hR.cell))
  · have hpos : 1 ≤ d.regs.r12.toBitVec.toNat := by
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
    rename_i v st
    have hv : v = d.regs.r12.toBitVec - 65536#64 := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    clear_value v st
    subst hv
    rw [ja_cond]
    by_cases hgt : (65536#64 : BitVec 64).toNat < d.regs.r12.toBitVec.toNat
    · simp only [hgt, decide_true, ↓reduceIte]
      exact .done _ (die_goal rest image isFile (die_bad_number rest image isFile E _ inp hR.cell))
    · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
      sym =>
      kstep 1
      tactic =>
      try rw [lbl_next rest]
      have e : (65536#64 : BitVec 64).toNat = 65536 := rfl
      exact .done _ (next_run rest image isFile E _ inp himg args sp i (hR.regs rfl rfl)
        ⟨hpos, by show d.regs.r12.toBitVec.toNat ≤ 65536; omega⟩ hi hlt hN hnext)

set_option maxRecDepth 100000 in
/-- `_start__digit` is the directive 36 of the program. -/
theorem lbl_digit : @Labels.label! (Start.code ++ rest).toExecutable.labels "_start__digit" =
    (Start.code ++ rest).toExecutable.addrOf 36 :=
  Labels.label!_of_label? (Kraken.label?_eq_some_addrOf rfl)

#guard_msgs (drop info) in
/-- 36 (`_start__digit`), one round of the loop over the bytes of the number of GiB: a zero byte ends the number
(`number_run`); a byte that is no digit, or a number already above 65536, is a failure; else the digit is added
and the loop goes on with the next byte. -/
theorem digit_body (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat) (t : List UInt8)
    (hR : Reading image himg args sp d.regs d.df d.dmem)
    (hi : i ≤ d.regs.rbp.toNat) (hlt : d.regs.rbp.toNat < args.length)
    (hs : CStr d.dmem d.regs.rsi.toBitVec t)
    (hN : Named args sp d.dmem d.regs.rbx.toBitVec (d.regs.rbp.toNat + 1))
    (hnext : Next rest image isFile himg args sp inp i)
    (hloop : ∀ (c : UInt8) (t' : List UInt8) (d' : MachineData), t = c :: t' →
      Reading image himg args sp d'.regs d'.df d'.dmem → i ≤ d'.regs.rbp.toNat →
      d'.regs.rbp.toNat < args.length → CStr d'.dmem d'.regs.rsi.toBitVec t' →
      Named args sp d'.dmem d'.regs.rbx.toBitVec (d'.regs.rbp.toNat + 1) →
      Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
        ⟨⟨d', (Start.code ++ rest).toExecutable.addrOf 36⟩, inp⟩) :
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 36⟩, inp⟩ := by
  have hfs := hs.sep (K := 0) (k := 0) rfl (Nat.zero_le _)
  apply sys_run rest image E
  sym =>
  kstep 1
  case h_mem => tactic => exact hfs
  case h_len => tactic => rfl
  kstep 2
  tactic =>
  refine all_ite (fun hz => ?_) (fun hz => ?_)
  · exact .done _ (number_run rest image isFile E _ inp himg args sp i (hR.regs rfl rfl) hi hlt hN hnext)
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
        refine .done _ (hloop c t' _ rfl (hR.regs rfl rfl) hi hlt ?_ hN)
        simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        exact hs.tail

#guard_msgs (drop info) in
/-- 36 (`_start__digit`): the loop over the bytes of the number of GiB ends the reading of the command line, by
induction on the bytes left. -/
theorem digit_loop (E : @OsEntries (host rest)) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (hnext : Next rest image isFile himg args sp inp i) (t : List UInt8) :
    ∀ d : MachineData, Reading image himg args sp d.regs d.df d.dmem → i ≤ d.regs.rbp.toNat →
      d.regs.rbp.toNat < args.length → CStr d.dmem d.regs.rsi.toBitVec t →
      Named args sp d.dmem d.regs.rbx.toBitVec (d.regs.rbp.toNat + 1) →
      Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
        ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 36⟩, inp⟩ := by
  induction t with
  | nil =>
    intro d hR hi hlt hs hN
    exact digit_body rest image isFile E d inp himg args sp i [] hR hi hlt hs hN hnext
      (fun c t' d' he => absurd he (by simp))
  | cons c t ih =>
    intro d hR hi hlt hs hN
    refine digit_body rest image isFile E d inp himg args sp i (c :: t) hR hi hlt hs hN hnext ?_
    intro c' t' d' he hR' hi' hlt' hs' hN'
    obtain ⟨-, rfl⟩ := List.cons.inj he
    exact ih d' hR' hi' hlt' hs' hN'

/-- The address of `k(%base,%index,8)`, as Kraken computes it. -/
theorem addr_bid (x y : UInt64) (k : Int64) :
    BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 x.toNat).toInt +
      BitVec.ofInt 64 ((BitVec.ofNat 64 y.toNat).toInt * ((8 : Nat) : Int)) + BitVec.ofInt 64 k.toInt) =
      x.toBitVec + y.toBitVec * 8#64 + k.toBitVec := by
  have e1 : BitVec.ofNat 64 x.toNat = x.toBitVec := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt x.toBitVec.isLt)
  have e1' : BitVec.ofNat 64 y.toNat = y.toBitVec := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt y.toBitVec.isLt)
  have e2 : BitVec.ofInt 64 k.toInt = k.toBitVec := by
    rw [← Int64.toInt_toBitVec, BitVec.ofInt_toInt]
  rw [e1, e1', e2, BitVec.ofInt_toInt, BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.setWidth_eq]
  rfl

variable {image} in
/-- **The address of argument `j`, split off the memory at the address Kraken computes for
`8(%rsp,%rbp,8)`**, and the argument's bytes at that address, which is not 0; none of the bytes, the zero byte
counted, is one of the 8 bytes below `sp`. -/
theorem Reading.arg_sep {himg : X86WP.Heap.Heap} {args : List (List UInt8)} {sp : BitVec 64} {r : Reg64s}
    {df : Bool} {m : DataMem} (h : Reading image himg args sp r df m) {j : Nat} (hj : j < args.length)
    (hbp : r.rbp.toNat = j) :
    ∃ p : BitVec 64, CStr m p args[j] ∧ p ≠ 0#64 ∧
      (∀ x : BitVec 64, (x - p).toNat ≤ args[j].length → ¬ (x - (sp - 8#64)).toNat < 8) ∧
      (Eq ((Int.toBytes 8 p.toInt).At (BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 r.rsp.toNat).toInt +
          BitVec.ofInt 64 ((BitVec.ofNat 64 r.rbp.toNat).toInt * ((8 : Nat) : Int)) +
          BitVec.ofInt 64 (Int64.toInt 8)))) ⋆
        Eq (without m (BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 r.rsp.toNat).toInt +
          BitVec.ofInt 64 ((BitVec.ofNat 64 r.rbp.toNat).toInt * ((8 : Nat) : Int)) +
          BitVec.ofInt 64 (Int64.toInt 8))) 8)) m := by
  obtain ⟨hb, -, hall⟩ := h.argv
  obtain ⟨p, hp, hc, hnz, hoff⟩ := hall j hj
  refine ⟨p, hc, hnz, hoff, ?_⟩
  have hy : r.rbp.toBitVec = BitVec.ofNat 64 j := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hbp)
  have ea : BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 r.rsp.toNat).toInt +
      BitVec.ofInt 64 ((BitVec.ofNat 64 r.rbp.toNat).toInt * ((8 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 8)) = sp + BitVec.ofNat 64 (8 + 8 * j) := by
    rw [addr_bid r.rsp r.rbp 8, h.rsp, hy]
    have e8 : (8 : Int64).toBitVec = 8#64 := rfl
    rw [e8]
    bv_omega
  rw [ea]
  have := focus hp (by rw [Int.toBytes_length]; omega)
  rwa [Int.toBytes_length] at this

#guard_msgs (drop info) in
/-- 32: after `--work-gib`: no argument follows: a failure. Else the next argument is the number: its address
is read, the number starts at 0, and the loop over its bytes begins (`digit_loop`). -/
theorem work_arg_run (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (hR : Reading image himg args sp d.regs d.df d.dmem) (hi : i ≤ d.regs.rbp.toNat)
    (hN : Named args sp d.dmem d.regs.rbx.toBitVec (d.regs.rbp.toNat + 1))
    (hnext : Next rest image isFile himg args sp inp i) :
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 32⟩, inp⟩ := by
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
      (hR.regs rfl rfl) hi hlt ?_ hN)
    show CStr d.dmem (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 p.toInt))) _
    rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
    exact hc

#guard_msgs (drop info) in
/-- 31: `--work-gib` was read: `incq %rbp`, then `work_arg_run`. `hN`: what the reading knows of the file's
name two arguments on, after the number. -/
theorem work_inc_run (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (hR : Reading image himg args sp d.regs d.df d.dmem) (hidx : d.regs.rbp.toNat = i)
    (hlt : i < args.length) (hN : Named args sp d.dmem d.regs.rbx.toBitVec (i + 2))
    (hnext : Next rest image isFile himg args sp inp i) :
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 31⟩, inp⟩ := by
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
  refine .done _ (work_arg_run rest image isFile E _ inp himg args sp i (hR.regs rfl rfl) ?_ ?_ hnext)
  · show i ≤ vr.toNat
    omega
  · show Named args sp d.dmem d.regs.rbx.toBitVec (vr.toNat + 1)
    rw [hidx']
    exact hN

#guard_msgs (drop info) in
/-- 29: the byte 10 of the argument against the zero byte of `--work-gib`; another byte is a failure. Else the
argument is `--work-gib` (`eq_of_pre`), and the next argument after its number is two arguments on. -/
theorem cmp_b10 (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat) (s : List UInt8)
    (hR : Round image himg args sp i s d.regs d.df d.dmem) (hk : 10 ≤ s.length)
    (hp : Pre s workGib 10) (hnext : Next rest image isFile himg args sp inp i) :
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 29⟩, inp⟩ := by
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
    exact .done _ (work_inc_run rest image isFile E _ inp himg args sp i hR.toReading hR.idx hR.lt
      (hR.named.work (hs ▸ hR.arg)) hnext)

#guard_msgs (drop info) in
/-- 27: the byte 9 of the argument against 'b' of `--work-gib`; another byte is a failure. -/
theorem cmp_b9 (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat) (s : List UInt8)
    (hR : Round image himg args sp i s d.regs d.df d.dmem) (hk : 9 ≤ s.length)
    (hp : Pre s workGib 9) (hnext : Next rest image isFile himg args sp inp i) :
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 27⟩, inp⟩ := by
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
/-- 25: the byte 8 of the argument against 'i' of `--work-gib`; another byte is a failure. -/
theorem cmp_b8 (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat) (s : List UInt8)
    (hR : Round image himg args sp i s d.regs d.df d.dmem) (hk : 8 ≤ s.length)
    (hp : Pre s workGib 8) (hnext : Next rest image isFile himg args sp inp i) :
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 25⟩, inp⟩ := by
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
/-- 23: the byte 7 of the argument against 'g' of `--work-gib`; another byte is a failure. -/
theorem cmp_b7 (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat) (s : List UInt8)
    (hR : Round image himg args sp i s d.regs d.df d.dmem) (hk : 7 ≤ s.length)
    (hp : Pre s workGib 7) (hnext : Next rest image isFile himg args sp inp i) :
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 23⟩, inp⟩ := by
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
/-- 21: the byte 6 of the argument against '-' of `--work-gib`; another byte is a failure. -/
theorem cmp_b6 (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat) (s : List UInt8)
    (hR : Round image himg args sp i s d.regs d.df d.dmem) (hk : 6 ≤ s.length)
    (hp : Pre s workGib 6) (hnext : Next rest image isFile himg args sp inp i) :
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 21⟩, inp⟩ := by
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
/-- 19: the byte 5 of the argument against 'k' of `--work-gib`; another byte is a failure. -/
theorem cmp_b5 (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat) (s : List UInt8)
    (hR : Round image himg args sp i s d.regs d.df d.dmem) (hk : 5 ≤ s.length)
    (hp : Pre s workGib 5) (hnext : Next rest image isFile himg args sp inp i) :
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 19⟩, inp⟩ := by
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
/-- 17: the byte 4 of the argument against 'r' of `--work-gib`; another byte is a failure. -/
theorem cmp_b4 (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat) (s : List UInt8)
    (hR : Round image himg args sp i s d.regs d.df d.dmem) (hk : 4 ≤ s.length)
    (hp : Pre s workGib 4) (hnext : Next rest image isFile himg args sp inp i) :
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 17⟩, inp⟩ := by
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
/-- 15: the byte 3 of the argument against 'o' of `--work-gib`; another byte is a failure. -/
theorem cmp_b3 (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat) (s : List UInt8)
    (hR : Round image himg args sp i s d.regs d.df d.dmem) (hk : 3 ≤ s.length)
    (hp : Pre s workGib 3) (hnext : Next rest image isFile himg args sp inp i) :
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 15⟩, inp⟩ := by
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
/-- 13: the byte 2 of the argument against 'w'; another byte is a failure. -/
theorem cmp_b2 (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat) (s : List UInt8)
    (hR : Round image himg args sp i s d.regs d.df d.dmem) (hk : 2 ≤ s.length)
    (hp : Pre s workGib 2) (hnext : Next rest image isFile himg args sp inp i) :
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 13⟩, inp⟩ := by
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
/-- 11: the byte 1 of the argument against '-'; another byte is a failure. -/
theorem cmp_b1 (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat) (s : List UInt8)
    (hR : Round image himg args sp i s d.regs d.df d.dmem) (hk : 1 ≤ s.length)
    (hp : Pre s workGib 1) (hnext : Next rest image isFile himg args sp inp i) :
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 11⟩, inp⟩ := by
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
/-- 9: the byte 0 of the argument against '-'; another byte: the argument does not begin with `-`
(`file_run`). -/
theorem cmp_b0 (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat) (s : List UInt8)
    (hR : Round image himg args sp i s d.regs d.df d.dmem) (hk : 0 ≤ s.length)
    (hnext : Next rest image isFile himg args sp inp i) :
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 9⟩, inp⟩ := by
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
/-- 5 (`_start__arg`), one round of the loop over the arguments: no argument is left: `_start__parsed`, in the
state `Parsed`. Else the argument's address is read and its bytes are compared (`cmp_b0`). -/
theorem arg_run (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64)
    (hR : Reading image himg args sp d.regs d.df d.dmem)
    (hg : 1 ≤ d.regs.r12.toNat ∧ d.regs.r12.toNat ≤ 65536)
    (hN : Named args sp d.dmem d.regs.rbx.toBitVec d.regs.rbp.toNat)
    (hfile : ∀ path : List UInt8, fileArg (args.drop 1) = some path → isFile path)
    (hnext : d.regs.rbp.toNat < args.length → Next rest image isFile himg args sp inp d.regs.rbp.toNat) :
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 5⟩, inp⟩ := by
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
    exact .done _ (.done _ (Or.inr ⟨rfl, rfl, Reading.parsed
      (d := { regs := d.regs, zmms := d.zmms, status := st, df := d.df, dmem := d.dmem }) hR hg hN hfile⟩))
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

/-- 5 (`_start__arg`): the loop over the arguments ends the reading of the command line, by induction on the
arguments left. -/
theorem arg_loop (E : @OsEntries (host rest)) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64)
    (hfile : ∀ path : List UInt8, fileArg (args.drop 1) = some path → isFile path) (n : Nat) :
    ∀ d : MachineData, Reading image himg args sp d.regs d.df d.dmem →
      (1 ≤ d.regs.r12.toNat ∧ d.regs.r12.toNat ≤ 65536) →
      Named args sp d.dmem d.regs.rbx.toBitVec d.regs.rbp.toNat →
      args.length ≤ d.regs.rbp.toNat + n →
      Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
        ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 5⟩, inp⟩ := by
  induction n with
  | zero =>
    intro d hR hg hN hn
    exact arg_run rest image isFile E d inp himg args sp hR hg hN hfile fun hlt => absurd hlt (by omega)
  | succ n ih =>
    intro d hR hg hN hn
    exact arg_run rest image isFile E d inp himg args sp hR hg hN hfile
      fun _ d' hR' hg' hi' hN' => ih d' hR' hg' hN' (by omega)

#guard_msgs (drop info) in
/-- 0 (`_start`), the kernel's entry: the number of arguments is read; no file, 21 GiB; the argument index 1;
then the loop over the arguments (`arg_loop`). -/
theorem start_run (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64)
    (hrsp : d.regs.rsp.toBitVec = sp) (hdf : d.df = false) (hal : sp.toNat % 16 = 0)
    (hstack : ∀ x : BitVec 64, (x - (sp - 8#64)).toNat < 8 → x ∈ d.dmem)
    (hapart : ∀ x : BitVec 64, (x - (sp - 8#64)).toNat < 8 → ¬ image x.toNat)
    (htab : himg.KMatches d.dmem)
    (htoff : ∀ x : BitVec 64, (x - (sp - 8#64)).toNat < 8 → himg.phys x = none)
    (hargs : ArgsAt d.dmem sp args)
    (hfile : ∀ path : List UInt8, fileArg (args.drop 1) = some path → isFile path) :
    Eventually (@sysStep (host rest) image) (ArgPost rest image isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 0⟩, inp⟩ := by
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
  kstep 3
  tactic =>
  refine .done _ (arg_loop rest image isFile E inp himg args sp hfile args.length _
    ⟨hrsp, hdf, hal, hstack, hapart, htab, htoff, hargs, size_roundtrip args.length (by omega)⟩ ?_ ?_ ?_)
  · show 1 ≤ (21#64 : BitVec 64).toNat ∧ (21#64 : BitVec 64).toNat ≤ 65536
    decide
  · rename_i vb _
    have hb0 : BitVec.setWidth 64 vb = 0#64 := by simp (config := { zetaDelta := true })
    exact Or.inl ⟨hb0, rfl⟩
  · omega

/-- **The reading of the command line**: from the kernel's entry state every run of the process ends with a
failure line and the exit status 125, or reaches `_start__parsed` in the state `Parsed`. -/
theorem args_read (E : @OsEntries (host rest)) : ArgsRead rest image isFile := by
  rintro himg args ⟨⟨d, pc⟩, inp⟩ hs hfile
  have hpc : pc = (Start.code ++ rest).toExecutable.addrOf 0 := hs.pc
  subst hpc
  have hinp : inp = none := hs.input
  subst hinp
  exact start_run rest image isFile E d none himg args d.regs.rsp.toBitVec rfl hs.df hs.aligned hs.stack
    hs.stackApart hs.tablesIn hs.tablesOff hs.argv hfile

end ConLecheX86.Start
