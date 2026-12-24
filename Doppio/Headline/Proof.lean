module

public import Doppio.Headline.Parts
public import Doppio.Headline.Statement
public import Doppio.Headline.Witness
public import Doppio.Binary.ProcessRun
public import Doppio.Start.Whole
public import Doppio.Model
import all Doppio.Start.Text

open Kraken.X64

/-!
# The process of the binary, from its entry to its exit

The proof of `Soundness f digest` (`Doppio/Headline/Statement.lean`) for any program file `f` with a `Layer`, put
together from

* `entry_exists` (`Doppio/Headline/Witness.lean`): the entry state exists for every command line;
* `Layer.chain` (`Doppio/Headline/Parts.lean`): the five parts of the binary are the parts of a placement of Kraken;
* `start_ends` (`Doppio/Start/Whole.lean`), the theorem of the start code: over any placement that begins with the
  start code, every run from the entry state ends at `os_exit`, with 0 only if the input is accepted;
* `Placed.process`, `exit_run` (`Doppio/Binary/ProcessRun.lean`): a run of the placement is a run of the bytes;
* `eventually_of_procStep`, `exits_of_machine` (`Doppio/Headline/Bridge.lean`): a run of the bytes of the sections is a
  run of the file;
* `file_of_checkDeclsPure` (`Doppio/Model.lean`): what con-leche's plain checking function accepts has a model.

Nothing here is trusted.
-/

public section

namespace Doppio

open Kraken (Labels WellFormedLayout)
open Doppio.Bytes Doppio.Machine
open ConLecheX86.Check ConLecheX86.Text ConLecheX86.Start
open X86WP.Heap

/-- The bytes a label or a block of bytes takes. -/
@[expose] def dataSize : Directive → Nat
  | .byteArray arr => arr.size
  | _ => 0

/-- A part of labels and blocks of bytes ends as many bytes after its beginning as its blocks have. -/
theorem data_end {L : Labels} {s : Section} : ∀ {ds : Program} {o o' : Nat},
    (ds.all fun d => match d with | .label _ => true | .byteArray _ => true | _ => false) = true →
    Holds L s o ds o' → o' = o + (ds.map dataSize).sum
  | [], o, o', _, h => (Option.some.inj h).symm
  | d :: ds, o, o', hd, h => by
    obtain ⟨hd1, hd2⟩ := Bool.and_eq_true_iff.mp (List.all_cons ▸ hd)
    obtain ⟨o1, h1, h2⟩ := Option.bind_eq_some_iff.mp (show (@Bytes.step L s o d).bind _ = some o' from h)
    have ih := data_end hd2 h2
    rw [List.map_cons, List.sum_cons]
    cases d with
    | label l => obtain ⟨rfl, -⟩ := @step_label L s _ _ _ h1; rw [ih]; show _ = _ + (0 + _); omega
    | byteArray arr => obtain ⟨rfl, -⟩ := @step_byteArray L s _ _ _ h1; rw [ih]; show _ = _ + (arr.size + _); omega
    | instr _ => exact nomatch hd1
    | word _ _ => exact nomatch hd1
    | align _ _ => exact nomatch hd1
    | nop _ => exact nomatch hd1
    | nops _ => exact nomatch hd1

namespace Layer

variable {f : File} {code ro : Program} (Λ : Layer f code ro)
  (C : Chain Λ.labels f.sections Λ.pStart Λ.rest)

/-- The program after the start code. -/
@[expose] def tail : Program := Doppio.Bytes.chain Λ.pStart.hi Λ.rest

/-- **The placement of the binary**: the start code, then the rest. -/
@[expose, reducible] def layout : WellFormedLayout (Start.code ++ Λ.tail) := C.wfl

/-- The placement as a host of Kraken. -/
@[expose, reducible] def hostOf : Host := @host Λ.tail (Λ.layout C)

/-- The two code sections. -/
theorem sections_eq : f.sections = [Λ.start.section f, Λ.text.section f] := by
  unfold File.sections
  rw [Λ.code_eq]
  rfl

theorem start_mem : Λ.start.section f ∈ f.sections := by
  rw [Λ.sections_eq]
  exact List.mem_cons_self

/-! ## The routines -/

/-- **The address of a routine in the placement is the address of its symbol.** -/
theorem entry_eq_at (c : OsCall) :
    @ConLecheX86.Start.entry (Λ.hostOf C) c = (Λ.start.section f).at (Λ.os + osOffset c) := by
  letI := Λ.layout C
  have hm : c.name ∈ Kraken.Program.labels (Start.code ++ Λ.tail) := by
    show c.name ∈ Kraken.Program.labels (chainProg Λ.pStart Λ.rest)
    rw [Chain.labels_eq]
    refine List.mem_flatMap.mpr ⟨Λ.pOs, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
    show c.name ∈ Kraken.Program.labels osPart
    cases c <;> decide
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (Kraken.label?_isSome_of_mem hm)
  have hL : Λ.labels.label? c.name = some a := C.sub _ _ ha
  obtain rfl := Option.some.inj (hL.symm.trans (Λ.os_at c))
  exact Kraken.Labels.label!_of_label? ha

/-- The instructions of a routine lie in the first segment. -/
theorem os_size : Λ.os + 49 = Λ.start.filesz :=
  (data_end (ds := osPart) (by decide) Λ.os_holds).symm

/-- **The six routines are, at the bytes, `movl $N, %eax`, `syscall` and `retq`.** -/
theorem routines : @Routines (Λ.hostOf C) f.sections := by
  letI := Λ.hostOf C
  have hs := Λ.start_mem
  have hz : Λ.os + 49 = (Λ.start.section f).size := Λ.os_size
  refine ⟨fun c => ?_⟩
  rw [Λ.entry_eq_at C c]
  have ho : osOffset c + 9 ≤ 49 := by cases c <;> decide
  refine ⟨_, _, ⟨_, hs, Λ.os + osOffset c, 5, by omega, rfl, rfl, Λ.os_mov c⟩,
    ⟨_, hs, Λ.os + osOffset c + 5, 2, by omega, rfl, rfl, Λ.os_syscall c⟩,
    fun hc => ⟨_, _, hs, Λ.os + osOffset c + 7, 1, by omega, rfl, rfl, Λ.os_ret c hc⟩⟩

/-- Kraken's step does not run at the address of a label that a block of data follows. -/
theorem no_step_at {K : Nat} (hK : PartAt Λ.labels (Start.code ++ Λ.tail) (Λ.layout C).toLayout Λ.pOs K)
    {i : Nat} {name : Kraken.Label} {arr : ByteArray} (h1 : osPart[i]? = some (.label name))
    (h2 : osPart[i + 1]? = some (.byteArray arr)) (hz : 0 < arr.size) {a : Int64}
    (hat : Λ.labels.label? name = some a) (d : MachineData) (post : MachineState → Prop) :
    letI := Λ.layout C
    ¬ step1 (Start.code ++ Λ.tail).toExecutable ⟨d, a⟩ post := by
  letI := Λ.layout C
  have hi : i + 1 < osPart.length := (List.getElem?_eq_some_iff.mp h2).1
  have hp1 : (Start.code ++ Λ.tail)[K + i]? = some (.label name) :=
    (hK.seg.sits i (Nat.lt_of_succ_lt hi)).trans h1
  have hp2 : (Start.code ++ Λ.tail)[K + i + 1]? = some (.byteArray arr) :=
    (hK.seg.sits (i + 1) hi).trans h2
  have ha : a = (Start.code ++ Λ.tail).toExecutable.addrOf (K + i + 1) := by
    rw [addrOf_succ_label hp1]
    exact Option.some.inj (hat.symm.trans (hK.seg.label hK.addr h1))
  obtain ⟨msg, hmsg⟩ := step_data hp2 hz d
  intro h
  unfold _root_.Kraken.X64.step1 at h
  rw [ha, hmsg] at h
  exact h

/-- **The addresses of the six routines are distinct, and Kraken's step does not run at any of them.** -/
theorem osEntries : @OsEntries (Λ.hostOf C) := by
  letI := Λ.hostOf C
  have hz : Λ.os + 49 = (Λ.start.section f).size := Λ.os_size
  have ho := Λ.order
  refine ⟨fun c c' h => ?_, fun c d post => ?_⟩
  · rw [Λ.entry_eq_at C c, Λ.entry_eq_at C c'] at h
    have e := congrArg (fun x : Int64 => x.toBitVec.toNat) h
    have hb : ∀ c : OsCall, osOffset c ≤ 40 := by intro c; cases c <;> decide
    have h1 := hb c
    have h2 := hb c'
    have hsz : (Λ.start.section f).size = Λ.start.filesz := rfl
    have had : (Λ.start.section f).addr = Λ.start.addr := rfl
    rw [at_toNat (by omega), at_toNat (by omega)] at e
    have e' : osOffset c = osOffset c' := by omega
    cases c <;> cases c' <;> first | rfl | exact absurd e' (by decide)
  · obtain ⟨K, hK⟩ := C.parts (p := Λ.pOs) (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [Λ.entry_eq_at C c]
    have hat := Λ.os_at c
    cases c
    · exact Λ.no_step_at C hK (i := 0) rfl rfl (by decide) hat d post
    · exact Λ.no_step_at C hK (i := 2) rfl rfl (by decide) hat d post
    · exact Λ.no_step_at C hK (i := 4) rfl rfl (by decide) hat d post
    · exact Λ.no_step_at C hK (i := 6) rfl rfl (by decide) hat d post
    · exact Λ.no_step_at C hK (i := 8) rfl rfl (by decide) hat d post
    · exact Λ.no_step_at C hK (i := 10) rfl rfl (by decide) hat d post

/-! ## The memory and the entry state -/

theorem textRo_fits : (Λ.textRo.section f).addr + (Λ.textRo.section f).size < 2 ^ 64 := by
  have h := Λ.order.2.2.2
  show Λ.textRo.addr + Λ.textRo.filesz < 2 ^ 64
  omega

theorem emp_sepConj (P : SepProp) : (emp ∗ P : SepProp) = P := by
  apply SepProp.ext
  funext h
  apply propext
  constructor
  · rintro ⟨h₁, h₂, -, rfl, e1, e2⟩
    have e1' : h₁ = Heap.empty := e1
    subst e1'
    exact e2
  · intro e
    exact ⟨Heap.empty, h, ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩, rfl, rfl, e⟩

/-- **The image of the checker's text in the placement is the section of its tables in memory.** -/
theorem image_eq {Kc Kr : Nat}
    (hKr : PartAt Λ.labels (Start.code ++ Λ.tail) (Λ.layout C).toLayout Λ.pTextRo Kr) :
    @textImage (Λ.hostOf C) code ro Kc Kr = Loaded (Λ.textRo.section f) := by
  letI := Λ.hostOf C
  unfold textImage
  rw [@image_none (@instLabelsOfHost (Λ.hostOf C)) _ code 0 (List.all_eq_true.mp Λ.code_dirs), emp_sepConj]
  exact hKr.seg.image hKr.addr Λ.textRo_fits (List.all_eq_true.mp Λ.ro_dirs) (@instLabelsOfHost (Λ.hostOf C))

/-- A loaded segment's bytes are bytes of the image. -/
theorem image_of {g : Segment} (hg : g ∈ [Λ.start, Λ.startRo, Λ.text, Λ.textRo]) {x : Nat} (h1 : g.addr ≤ x)
    (h2 : x < g.addr + g.filesz) : f.image x :=
  ⟨g, by rw [Λ.loaded_eq]; exact hg, h1, by rw [Λ.memsz_eq g hg]; exact h2⟩

/-- The bytes of the checker's code in the placement are bytes of the image. -/
theorem codeSet_image {Kc : Nat}
    (hKc : PartAt Λ.labels (Start.code ++ Λ.tail) (Λ.layout C).toLayout Λ.pText Kc) {x : Nat}
    (h : @V2.CodeSet (Λ.hostOf C) code Kc x) : f.image x := by
  letI := Λ.layout C
  have hsz : (Start.code ++ Λ.tail).toExecutable.sizeBefore (Kc + code.length) -
      (Start.code ++ Λ.tail).toExecutable.sizeBefore Kc = Λ.text.filesz - 0 := hKc.size
  have haddr : (Start.code ++ Λ.tail).toExecutable.addrOf Kc = (Λ.text.section f).at 0 := hKc.addr
  have h' : V2.InBlock ((Start.code ++ Λ.tail).toExecutable.addrOf Kc).toBitVec
      ((Start.code ++ Λ.tail).toExecutable.sizeBefore (Kc + code.length) -
        (Start.code ++ Λ.tail).toExecutable.sizeBefore Kc) x := h
  rw [hsz, haddr] at h'
  obtain ⟨i, hi, rfl⟩ := h'
  have ho := Λ.order
  have e : ((Λ.text.section f).at 0).toBitVec.toNat = Λ.text.addr :=
    at_toNat (s := Λ.text.section f) (o := 0) (by show Λ.text.addr + 0 < _; omega)
  rw [e, Nat.mod_eq_of_lt (by omega)]
  exact Λ.image_of (g := Λ.text) (by simp) (by omega) (by omega)

/-- **The entry state of the statement is the entry state of the theorem of the start code.** -/
theorem startState {args : List (List UInt8)} {p : Proc} (hp : Entry f args p) :
    @StartState Λ.tail (Λ.layout C) f.image (sectionHeap (Λ.textRo.section f)) args p := by
  letI := Λ.layout C
  have hmem : Λ.textRo ∈ [Λ.start, Λ.startRo, Λ.text, Λ.textRo] := by simp
  refine ⟨?_, hp.df, hp.aligned, fun x hx => (hp.stack x hx).1, fun x hx => (hp.stack x hx).2, ?_,
    fun x hx => sectionHeap_none _ Λ.textRo_fits fun h => (hp.stack x hx).2 (Λ.image_of hmem h.1 h.2),
    hp.args, hp.input⟩
  · rw [hp.pc, Λ.entry_eq]
    exact (Chain.addr0 (L := Λ.labels) (p0 := Λ.pStart) (ps := Λ.rest)).symm
  · refine sectionHeap_matches _ fun i hi => ?_
    have hi' : i < Λ.textRo.filesz := hi
    have h := hp.loaded Λ.textRo (by rw [Λ.loaded_eq]; exact hmem) i (by rw [Λ.memsz_eq _ hmem]; exact hi')
    rw [ite_eq_left hi'] at h
    exact h

end Layer

/-! ## The join -/

namespace Layer

variable {f : File} {code ro : Program} (Λ : Layer f code ro)
  (C : Chain Λ.labels f.sections Λ.pStart Λ.rest)
include C

/-- **Every run of the process of the file comes to its exit, with the status 0 only if the input is accepted**, for any
meaning `good` of an ACCEPT. -/
theorem runs {good : ByteArray → Prop} (h64 : System.Platform.numBits = 64)
    (h : Strong.TwoStepG (fun a c => c = ACCEPT → good a.b) code ro) {args : List (List UInt8)} {p : Proc}
    (hp : Entry f args p) :
    Eventually (Doppio.step f)
      (fun q => ∃ status, Doppio.Exits f q status ∧
        (status = 0 → ∃ name fd b, fileArg (args.drop 1) = some name ∧ q.input = some ⟨name, fd, b, true⟩ ∧ good b)) p := by
  obtain ⟨Kc, hKc⟩ := C.parts (p := Λ.pText) (by simp [rest])
  obtain ⟨Kr, hKr⟩ := C.parts (p := Λ.pTextRo) (by simp [rest])
  have ho := Λ.order
  have hp2 : f.code.Pairwise fun g h => g.addr + g.filesz ≤ h.addr := by
    rw [Λ.code_eq]
    refine List.pairwise_cons.mpr ⟨fun g hg => ?_, List.pairwise_singleton _ _⟩
    rw [List.mem_singleton.mp hg]
    omega
  have hfit : ∀ g ∈ f.code, g.addr + g.filesz < 2 ^ 64 := by
    rw [Λ.code_eq]
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> omega
  have h1 := @start_ends_of Λ.tail (Λ.layout C) f.image good (Λ.osEntries C) code ro Kc Kr hKc.isInfix hKr.isInfix
    (fun x hx => Λ.codeSet_image C hKc hx) h h64 (sectionHeap (Λ.textRo.section f))
    (by rw [Λ.image_eq C hKr]; exact sectionHeap_holds _ Λ.textRo_fits) p args (Λ.startState C hp)
  have h2 := Placed.process (W := Λ.layout C) C.placed (Λ.routines C) h1
  refine eventually_of_procStep hp2 hfit (eventually_trans _ _ _ _ h2 fun q hq => ?_)
  obtain ⟨hex, hst, hok⟩ := hq
  refine eventually_trans _ _ _ _ (exit_run (H := Λ.hostOf C) (Λ.routines C) hex) fun q' hq' => .done _ ?_
  obtain ⟨he, hin⟩ := hq'
  refine ⟨_, exits_of_machine hp2 hfit he, fun h0 => ?_⟩
  obtain ⟨⟨name, fd, b, ended⟩, he, hended, hname, hgood⟩ := hok (by omega)
  obtain rfl : ended = true := hended
  exact ⟨name, fd, b, hname, hin.trans he, hgood⟩

end Layer

/-- **The theorem about a program file, from its bytes and what the two calls of its checker's text do**: the file `f`
holds the start code and a checker's text (`Layer`), the text is closed and has the two entries, its two calls return and
an ACCEPT means `good` of the input (`Strong.TwoStepG`), `good` of the input means what the statement says of it
(`hgood`: con-leche's plain checking function accepts it), and the SHA-256 of `f` is `digest`. -/
theorem Layer.soundness_of.{w} {f : File} {code ro : Program} (Λ : Layer f code ro) {digest : Nat}
    (hsha : f.sha256 = digest) (h64 : System.Platform.numBits = 64) (hC : ClosedText code ro)
    (hparse : V2.PARSE_ENTRY ∈ Kraken.Program.labels code) (hfold : V2.FOLD_ENTRY ∈ Kraken.Program.labels code)
    {good : ByteArray → Prop} (h : Strong.TwoStepG (fun a c => c = ACCEPT → good a.b) code ro)
    (hgood : ∀ b, good b → PureAcceptsOwn b) : Soundness.{w} f digest := by
  refine ⟨hsha, Λ.entry_exists, fun args p hp => ?_⟩
  refine eventually_trans _ _ _ _ (Λ.runs (Λ.chain hC hparse hfold) h64 h hp) fun q hq => .done _ ?_
  obtain ⟨status, he, hok⟩ := hq
  refine ⟨status, he, fun h0 => ?_⟩
  obtain ⟨name, fd, b, hname, hin, hb⟩ := hok h0
  obtain ⟨pre, hpre, r, env, hr, hc⟩ := hgood b hb
  obtain ⟨r', hr', hV⟩ := Model.file_of_checkDeclsPure hr hc
  obtain rfl : r = r' := Except.ok.inj (hr.symm.trans hr')
  exact ⟨name, fd, b, hname, hin, r, hr, ⟨pre, env, hpre, hc⟩, hV⟩

end Doppio
