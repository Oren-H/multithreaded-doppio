module

public import Leap.Binary.LeapAsm
public import Leap.Binary.ProcessRun
public import Leap.Binary.LeapAsmParts
public import Leap.Start.Whole
import all Leap.Start.Run

/-!
# The process of `leap-asm` ends, and with the status 0 only on a FILE with no proof of `False`

THE THEOREMS: `leap_asm_runs`, `leap_asm_sound`, `leap_asm_text`. From the state in which the kernel enters a
process of `checker/bin/leap-asm` with the command line `args` (`AsmEntry`), every run of the process that runs
the bytes of the binary (`procStep`, `Leap/Binary/Process.lean`) reaches a `syscall` with the number of
`exit_group` in `rax`; the status in `rdi` is one of the four answers or 125; and it is 0 only if the command line
has a FILE (`fileArg`, `Leap/Start/CommandLine.lean`) and the file system gives that name bytes that con-leche's
pure checker accepts (`leap_asm_runs`), so bytes with no proof of `False` among their records (`leap_asm_sound`),
which are not, as text, a file that declares a theorem of the type `False` (`leap_asm_text`).

The premises are the two statements of `Challenge.lean` about the checker's text (theorems of the export), that
the platform is 64-bit and, for the last two, a model of con-leche's set theory. The theorems hold for every file
system `fs`. Everything between the premises and the bytes is proved:

* `asm_chain` (`Leap/Binary/LeapAsmParts.lean`): the five parts of the binary (the start code, the six routines,
  the tables of the start code, the checker's code, the checker's tables) are parts of a placement of Kraken.
* `asm_routines`, `asm_entries`: each routine of `os.s` is, at the bytes, `movl $N, %eax; syscall; retq` at the
  address of its label (for `os_exit` the first two); the six addresses are distinct, and Kraken's step does not
  run at any of them.
* `asm_image`, `asm_codeSet`, `asm_start`: the image of the checker's text in the placement is the section
  `.hand.rodata` in memory, the checker's code bytes are bytes of the image, and the kernel's entry state is the
  state `StartState` of `Leap/Start/Whole.lean`.
* `process_run` (`Leap/Binary/ProcessRun.lean`): `start_ends` gives the run of Kraken's process, and that run is a
  run of the bytes.
* `asm_fetch_unique`: the machine fetches one instruction at an address.

Nothing in this file is trusted but the statements of the three theorems.
-/

public section

namespace Leap.Machine

open Kraken (Labels WellFormedLayout)
open Leap.Bytes
open ConLecheX86.Check ConLecheX86.Text ConLecheX86.Start
open X86WP.Heap

/-! ## The process of Kraken over the placement -/

/-- The program after the start code. -/
@[expose] def asmTail : Program := chain pStart.hi asmRest

section

variable (hC : ClosedText ConLecheX86.Text.Version5.code ConLecheX86.Text.Version5.rodata)

/-- **The placement of `leap-asm`**: the start code, then the rest. -/
@[expose, instance_reducible] def asmW : WellFormedLayout (Start.code ++ asmTail) := (asm_chain hC).wfl

/-- The placement as a host of Kraken. -/
@[expose, instance_reducible] def asmHost : Host := @host asmTail (asmW hC)

/-- A run of the placement is a run of the bytes of the two code sections. -/
theorem asm_placed : @Placed LeapAsm.labels (Start.code ++ asmTail) (asmW hC) asmCode := (asm_chain hC).placed

/-- The offset of a routine in `.text`. -/
@[expose] def osOffset : OsCall → Nat
  | .openat => 967
  | .fstat => 975
  | .mmap => 983
  | .madvise => 991
  | .write => 999
  | .exit => 1007

/-- The symbol of a routine is at its offset of `.text`. -/
theorem os_at (c : OsCall) : LeapAsm.labels.label? c.name = some (LeapAsm.startText.at (osOffset c)) := by
  cases c
  · exact LeapAsm.os_openat_at
  · exact LeapAsm.os_fstat_at
  · exact LeapAsm.os_mmap_at
  · exact LeapAsm.os_madvise_at
  · exact LeapAsm.os_write_at
  · exact LeapAsm.os_exit_at

/-- **The address of a routine in the placement is the address of its symbol.** -/
theorem asm_entry (c : OsCall) : @entry (asmHost hC) c = LeapAsm.startText.at (osOffset c) := by
  letI := asmW hC
  have hm : c.name ∈ Kraken.Program.labels (Start.code ++ asmTail) := by
    show c.name ∈ Kraken.Program.labels (chainProg pStart asmRest)
    rw [Chain.labels_eq, asm_labels]
    refine List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ ?_))
    cases c <;> decide
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (Kraken.label?_isSome_of_mem hm)
  have hsub := (asm_chain hC).sub
  have hL : LeapAsm.labels.label? c.name = some a := hsub _ _ ha
  obtain rfl : a = LeapAsm.startText.at (osOffset c) := Option.some.inj (hL.symm.trans (os_at c))
  exact Kraken.Labels.label!_of_label? ha

/-- **The six routines are, at the bytes, `movl $N, %eax`, `syscall` and `retq`.** -/
theorem asm_routines : @Routines (asmHost hC) asmCode := by
  letI := asmHost hC
  refine ⟨fun c => ?_⟩
  · have hs : LeapAsm.startText ∈ asmCode := List.mem_cons_self
    rw [asm_entry hC c]
    cases c
    · exact ⟨_, _, ⟨_, hs, 967, 5, by decide, rfl, rfl, LeapAsm.os_openat_mov⟩,
        ⟨_, hs, 972, 2, by decide, rfl, rfl, LeapAsm.os_openat_syscall⟩,
        fun _ => ⟨_, _, hs, 974, 1, by decide, rfl, rfl, LeapAsm.os_openat_ret⟩⟩
    · exact ⟨_, _, ⟨_, hs, 975, 5, by decide, rfl, rfl, LeapAsm.os_fstat_mov⟩,
        ⟨_, hs, 980, 2, by decide, rfl, rfl, LeapAsm.os_fstat_syscall⟩,
        fun _ => ⟨_, _, hs, 982, 1, by decide, rfl, rfl, LeapAsm.os_fstat_ret⟩⟩
    · exact ⟨_, _, ⟨_, hs, 983, 5, by decide, rfl, rfl, LeapAsm.os_mmap_mov⟩,
        ⟨_, hs, 988, 2, by decide, rfl, rfl, LeapAsm.os_mmap_syscall⟩,
        fun _ => ⟨_, _, hs, 990, 1, by decide, rfl, rfl, LeapAsm.os_mmap_ret⟩⟩
    · exact ⟨_, _, ⟨_, hs, 991, 5, by decide, rfl, rfl, LeapAsm.os_madvise_mov⟩,
        ⟨_, hs, 996, 2, by decide, rfl, rfl, LeapAsm.os_madvise_syscall⟩,
        fun _ => ⟨_, _, hs, 998, 1, by decide, rfl, rfl, LeapAsm.os_madvise_ret⟩⟩
    · exact ⟨_, _, ⟨_, hs, 999, 5, by decide, rfl, rfl, LeapAsm.os_write_mov⟩,
        ⟨_, hs, 1004, 2, by decide, rfl, rfl, LeapAsm.os_write_syscall⟩,
        fun _ => ⟨_, _, hs, 1006, 1, by decide, rfl, rfl, LeapAsm.os_write_ret⟩⟩
    · exact ⟨_, _, ⟨_, hs, 1007, 5, by decide, rfl, rfl, LeapAsm.os_exit_mov⟩,
        ⟨_, hs, 1012, 2, by decide, rfl, rfl, LeapAsm.os_exit_syscall⟩, fun h => absurd rfl h⟩

/-- Kraken's step does not run at the address of a label that a block of data follows. -/
theorem no_step_at {Kos : Nat}
    (hK : PartAt LeapAsm.labels (Start.code ++ asmTail) (asmW hC).toLayout pOs Kos)
    {i : Nat} {name : Kraken.Label} {arr : ByteArray} (h1 : osPart[i]? = some (.label name))
    (h2 : osPart[i + 1]? = some (.byteArray arr)) (hz : 0 < arr.size) {a : Int64}
    (hat : LeapAsm.labels.label? name = some a) (d : MachineData) (post : MachineState → Prop) :
    letI := asmW hC
    ¬ step1 (Start.code ++ asmTail).toExecutable ⟨d, a⟩ post := by
  letI := asmW hC
  have hi : i + 1 < osPart.length := (List.getElem?_eq_some_iff.mp h2).1
  have hp1 : (Start.code ++ asmTail)[Kos + i]? = some (.label name) :=
    (hK.seg.sits i (Nat.lt_of_succ_lt hi)).trans h1
  have hp2 : (Start.code ++ asmTail)[Kos + i + 1]? = some (.byteArray arr) :=
    (hK.seg.sits (i + 1) hi).trans h2
  have ha : a = (Start.code ++ asmTail).toExecutable.addrOf (Kos + i + 1) := by
    rw [addrOf_succ_label hp1]
    exact Option.some.inj (hat.symm.trans (hK.seg.label hK.addr h1))
  obtain ⟨msg, hmsg⟩ := step_data hp2 hz d
  intro h
  unfold _root_.step1 at h
  rw [ha, hmsg] at h
  exact h

/-- **The addresses of the six routines are distinct, and Kraken's step does not run at any of them.** -/
theorem asm_entries : @OsEntries (asmHost hC) := by
  letI := asmHost hC
  refine ⟨fun c c' h => ?_, fun c d post => ?_⟩
  · rw [asm_entry hC c, asm_entry hC c'] at h
    cases c <;> cases c' <;> first | rfl | exact absurd h (by decide)
  · obtain ⟨Kos, hK⟩ := (asm_chain hC).parts (p := pOs) (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [asm_entry hC c]
    cases c
    · exact no_step_at hC hK (i := 0) rfl rfl (by decide) LeapAsm.os_openat_at d post
    · exact no_step_at hC hK (i := 2) rfl rfl (by decide) LeapAsm.os_fstat_at d post
    · exact no_step_at hC hK (i := 4) rfl rfl (by decide) LeapAsm.os_mmap_at d post
    · exact no_step_at hC hK (i := 6) rfl rfl (by decide) LeapAsm.os_madvise_at d post
    · exact no_step_at hC hK (i := 8) rfl rfl (by decide) LeapAsm.os_write_at d post
    · exact no_step_at hC hK (i := 10) rfl rfl (by decide) LeapAsm.os_exit_at d post

/-! ## The memory and the entry state -/

/-- The chunks of `.hand.rodata` of `leap-asm` are numbers of `chunkBytes` bytes. -/
theorem asm_rodata_wf : LeapAsm.rodata.WF := Section.wf_of_rows _ rodata_chunks

/-- **The image of the checker's text in the placement is the section `.hand.rodata` in memory.** -/
theorem asm_image {Kc Kr : Nat}
    (hKr : PartAt LeapAsm.labels (Start.code ++ asmTail) (asmW hC).toLayout pRo Kr) :
    @textImage (asmHost hC) ConLecheX86.Text.Version5.code ConLecheX86.Text.Version5.rodata Kc Kr =
      Loaded LeapAsm.rodata := by
  letI := asmHost hC
  unfold textImage
  rw [@image_none (@instLabelsOfHost (asmHost hC)) _ ConLecheX86.Text.Version5.code 0
    (List.all_eq_true.mp code_dirs), TwoParts.emp_sepConj]
  exact hKr.seg.image hKr.addr asm_rodata_wf (by decide) (List.all_eq_true.mp table_dirs)
    (@instLabelsOfHost (asmHost hC))

/-- The bytes of the checker's code in the placement are bytes of the image. -/
theorem asm_codeSet {Kc : Nat}
    (hKc : PartAt LeapAsm.labels (Start.code ++ asmTail) (asmW hC).toLayout pCode Kc) {x : Nat}
    (h : @V2.CodeSet (asmHost hC) ConLecheX86.Text.Version5.code Kc x) : asmImage x := by
  letI := asmW hC
  have hsz : (Start.code ++ asmTail).toExecutable.sizeBefore (Kc + ConLecheX86.Text.Version5.code.length) -
      (Start.code ++ asmTail).toExecutable.sizeBefore Kc = LeapAsm.text.size - 0 := hKc.size
  have haddr : (Start.code ++ asmTail).toExecutable.addrOf Kc = LeapAsm.text.at 0 := hKc.addr
  have h' : V2.InBlock ((Start.code ++ asmTail).toExecutable.addrOf Kc).toBitVec
      ((Start.code ++ asmTail).toExecutable.sizeBefore (Kc + ConLecheX86.Text.Version5.code.length) -
        (Start.code ++ asmTail).toExecutable.sizeBefore Kc) x := h
  rw [hsz, haddr, at_toBitVec] at h'
  obtain ⟨i, hi, rfl⟩ := h'
  have hf : LeapAsm.text.addr + LeapAsm.text.size < 2 ^ 64 := by decide
  refine ⟨LeapAsm.text, by simp, ?_, ?_⟩ <;>
    · simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : LeapAsm.text.addr + 0 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      omega

/-- The heap of the section `.hand.rodata` in memory. -/
@[expose] def asmHeap : Heap := sectionHeap LeapAsm.rodata

theorem asm_fits : LeapAsm.rodata.addr + LeapAsm.rodata.size < 2 ^ 64 := by decide

/-- **The kernel's entry state of `leap-asm` is the entry state of the theorem of the start code.** -/
theorem asm_start {args : List (List UInt8)} {p : Proc} (hp : AsmEntry args p) :
    @StartState asmTail (asmW hC) asmImage asmHeap args p := by
  letI := asmW hC
  exact ⟨hp.pc.trans (Chain.addr0 (L := LeapAsm.labels) (p0 := pStart) (ps := asmRest)).symm, hp.df, hp.aligned,
    hp.stack, hp.stackApart, sectionHeap_matches LeapAsm.rodata hp.tables,
    fun x hx => sectionHeap_none LeapAsm.rodata asm_fits fun h => hp.stackApart x hx
      ⟨LeapAsm.rodata, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
        h⟩,
    hp.args⟩

end

/-- **The machine of `leap-asm` fetches one instruction at an address**: the two code sections do not overlap,
so what is fetched at `pc` is determined by `pc`. -/
theorem asm_fetch_unique {pc : Int64} {d d' : Decoded} {next next' : Int64}
    (h : Fetch asmCode pc d next) (h' : Fetch asmCode pc d' next') : d = d' ∧ next = next' := by
  refine fetch_unique (fun s hs => ?_) (fun s hs s' hs' => ?_) h h'
  · simp only [asmCode, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> decide
  · simp only [asmCode, List.mem_cons, List.not_mem_nil, or_false] at hs hs'
    rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl (by decide))
    · exact .inr (.inr (by decide))
    · exact .inl rfl

/-! ## The theorems -/

variable (fs : List UInt8 → ByteArray → Prop)

/-- **Every run of a process of `leap-asm` ends, and with the status 0 only if con-leche's pure checker accepts
the bytes of the FILE of its command line.** From the kernel's entry state, every run of the bytes reaches a
`syscall` with the number of `exit_group`; the status is one of the four answers or 125; with the status 0, the
command line has a FILE, and the file system gives that name bytes that the pure checker accepts. -/
theorem leap_asm_runs (hA : Strong.AcceptVersion5) (hT : Strong.TwoStepVersion5)
    (h64 : System.Platform.numBits = 64) {args : List (List UInt8)} {p : Proc} (hp : AsmEntry args p) :
    Eventually (procStep asmCode asmImage fs)
      (fun q => ∃ status, Exits asmCode q status ∧ (status < 4 ∨ status = 125) ∧
        (status = 0 → ∃ name b, fileArg (args.drop 1) = some name ∧ fs name b ∧ PureAcceptsOwnAnd b)) p := by
  have hC : ClosedText ConLecheX86.Text.Version5.code ConLecheX86.Text.Version5.rodata := hA.1.base
  obtain ⟨Kc, hKc⟩ := (asm_chain hC).parts (p := pCode)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  obtain ⟨Kr, hKr⟩ := (asm_chain hC).parts (p := pRo)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))))
  exact process_run asmTail asmImage fs (W := asmW hC) (asm_placed hC) (asm_routines hC) (asm_entries hC)
    hKc.isInfix hKr.isInfix (fun x hx => asm_codeSet hC hKc hx) hA hT h64 LeapAsm.rodata asm_fits
    (asm_image hC hKr) p args (asm_start hC hp) hp.file

universe w

/-- **A process of `leap-asm` exits with the status 0 only if the FILE of its command line has no proof of
`False` among its records.** -/
theorem leap_asm_sound (V : Type w) [ConLeche.SetTheory V] (hA : Strong.AcceptVersion5)
    (hT : Strong.TwoStepVersion5) (h64 : System.Platform.numBits = 64) {args : List (List UInt8)} {p : Proc}
    (hp : AsmEntry args p) :
    Eventually (procStep asmCode asmImage fs)
      (fun q => ∃ status, Exits asmCode q status ∧ (status < 4 ∨ status = 125) ∧
        (status = 0 → ∃ name b, fileArg (args.drop 1) = some name ∧ fs name b ∧ Strong.NoProofOfFalse b)) p :=
  eventually_trans _ _ _ _ (leap_asm_runs fs hA hT h64 hp) fun _ ⟨st, he, hs, hok⟩ =>
    .done _ ⟨st, he, hs, fun h0 =>
      let ⟨name, b, hn, hf, hb⟩ := hok h0
      ⟨name, b, hn, hf, Strong.noProofOfFalse_of_pureAcceptsOwnAnd V hb⟩⟩

/-- **A process of `leap-asm` exits with the status 0 only if the text of the FILE of its command line declares
no theorem of the type `False`** (con-leche's template, `ConLeche.jsonWithTheoremFalse`). -/
theorem leap_asm_text (V : Type w) [ConLeche.SetTheory V] (hA : Strong.AcceptVersion5)
    (hT : Strong.TwoStepVersion5) (h64 : System.Platform.numBits = 64) {args : List (List UInt8)} {p : Proc}
    (hp : AsmEntry args p) :
    Eventually (procStep asmCode asmImage fs)
      (fun q => ∃ status, Exits asmCode q status ∧ (status < 4 ∨ status = 125) ∧
        (status = 0 → ∃ name b, fileArg (args.drop 1) = some name ∧ fs name b ∧
          ¬ ConLeche.jsonWithTheoremFalse [b])) p :=
  eventually_trans _ _ _ _ (leap_asm_sound fs V hA hT h64 hp) fun _ ⟨st, he, hs, hok⟩ =>
    .done _ ⟨st, he, hs, fun h0 =>
      let ⟨name, b, hn, hf, hb⟩ := hok h0
      ⟨name, b, hn, hf, hb.not_json⟩⟩

end Leap.Machine
