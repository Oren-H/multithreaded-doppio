import DoppioParLink.Steps
import DoppioParStart.Whole
import Doppio.Headline.Parts
import Doppio.Headline.Witness

/-!
# The process of a file that holds `doppio-par`, from its entry to its exit

As the release does it for its own binary (`Doppio/Headline/Layer.lean`, `Parts.lean`, `Proof.lean`), for a program file `f` with the start code of
`checker/par/start`, its nine routines, and the worker's routines behind the checker's text (`LayerPar`):

* `LayerPar.chain`: the parts of the file are the parts of a placement of Kraken;
* `LayerPar.fileRuns`: a run of the program there is a run of the file's bytes, the three new calls included (`FileRuns`);
* `LayerPar.runs`: every run of the parent comes to its exit, with 0 only for an accepted input, when the checker's text and the worker's
  routine do what `RoutinesDo` says. `Headline.lean` makes `SoundnessPar` of it.

**Nothing here says that `doppio-par` is such a file.** The release generates its `Layer` from the binary, and Lean's kernel checks every byte of it;
for `doppio-par` this is not done.

Most of the first two sections is the release's text with nine routines for six.
-/

open Kraken.X64

namespace Doppio.Par.Link

open Kraken (Labels WellFormedLayout)
open Doppio.Bytes Doppio.Machine
open ConLecheX86.Check ConLecheX86.Text ConLecheX86.Start
open X86WP.Heap
open Doppio.Machine (movEax retq)
open Doppio.Par.Fork (NewCall entryNew WORKER_ENTRY WorkerStepAt AllMean StartState Stops)

/-- **The nine routines of `checker/par/start/os.s` as directives of Kraken**: those of the release (`Doppio.osPart`), then the three new ones. -/
def osPart : Program := Doppio.osPart ++ [
  .label "os_clone", .byteArray ⟨#[0xb8, 0x38, 0x00, 0x00, 0x00, 0x0f, 0x05, 0xc3]⟩,
  .label "os_wait4", .byteArray ⟨#[0xb8, 0x3d, 0x00, 0x00, 0x00, 0x0f, 0x05, 0xc3]⟩,
  .label "os_prctl", .byteArray ⟨#[0xb8, 0x9d, 0x00, 0x00, 0x00, 0x0f, 0x05, 0xc3]⟩]

/-- The place of a new routine behind the start code: the six of the release take 49 bytes. -/
def newOffset : NewCall → Nat
  | .clone => 49
  | .wait4 => 57
  | .prctl => 65

/-- **The program file `f` holds the start code, the nine routines and the text of the checker with the worker's routines behind it** (`code` its `.text`, `ro` its
`.rodata`), each where its program headers say. -/
structure LayerPar (f : File) (code ro : Program) where
  /-- The address of every label: the symbols of the binary. -/
  labels : Kraken.Labels
  /-- The four loaded segments. -/
  start : Segment
  startRo : Segment
  text : Segment
  textRo : Segment
  /-- Where the routines begin in the first segment, and the start code ends. -/
  os : Nat
  /-- The program headers. -/
  loaded_eq : f.loaded = [start, startRo, text, textRo]
  code_eq : f.code = [start, text]
  entry_eq : f.entry = start.addr
  /-- No segment takes more bytes in memory than in the file. -/
  memsz_eq : ∀ g ∈ [start, startRo, text, textRo], g.memsz = g.filesz
  /-- The segments lie one after the other, with a byte or more between two of them, and end below 4 GiB. -/
  order : start.addr + start.filesz < startRo.addr ∧ startRo.addr + startRo.filesz < text.addr ∧
    text.addr + text.filesz < textRo.addr ∧ textRo.addr + textRo.filesz < 2 ^ 32
  /-- The start code. -/
  start_holds : Holds labels (start.section f) 0 Text.Start.code os
  startRo_holds : Holds labels (startRo.section f) 0 Text.Start.rodata startRo.filesz
  /-- The routines. -/
  os_holds : Holds labels (start.section f) os osPart start.filesz
  os_at : ∀ c : OsCall, labels.label? c.name = some ((start.section f).at (os + osOffset c))
  os_mov : ∀ c : OsCall, decode ((start.section f).bytes (os + osOffset c) 15) =
    some (movEax (Int64.ofNat (sysNumber c)), 5)
  os_syscall : ∀ c : OsCall, decode ((start.section f).bytes (os + osOffset c + 5) 15) = some (.syscall, 2)
  os_ret : ∀ c : OsCall, c ≠ .exit → decode ((start.section f).bytes (os + osOffset c + 7) 15) = some (retq, 1)
  new_at : ∀ c : NewCall, labels.label? c.name = some ((start.section f).at (os + newOffset c))
  new_mov : ∀ c : NewCall, decode ((start.section f).bytes (os + newOffset c) 15) = some (movEax (Int64.ofNat (newNumber c)), 5)
  new_syscall : ∀ c : NewCall, decode ((start.section f).bytes (os + newOffset c + 5) 15) = some (.syscall, 2)
  new_ret : ∀ c : NewCall, decode ((start.section f).bytes (os + newOffset c + 7) 15) = some (retq, 1)
  /-- The checker's text. -/
  text_holds : Holds labels (text.section f) 0 code text.filesz
  textRo_holds : Holds labels (textRo.section f) 0 ro textRo.filesz
  /-- Its `.text` holds instructions and labels only; its `.rodata` labels, numbers and blocks of bytes only. -/
  code_dirs : code.all isCodeDir = true
  ro_dirs : ro.all isTableDir = true

/-! ## The parts -/

namespace LayerPar

variable {f : File} {code ro : Program} (Λ : LayerPar f code ro)

/-- The start code. -/
def pStart : Part := ⟨Λ.start.section f, 0, Text.Start.code, Λ.os⟩
/-- The six routines. -/
def pOs : Part := ⟨Λ.start.section f, Λ.os, osPart, Λ.start.filesz⟩
/-- The tables of the start code. -/
def pStartRo : Part := ⟨Λ.startRo.section f, 0, Text.Start.rodata, Λ.startRo.filesz⟩
/-- The checker's code. -/
def pText : Part := ⟨Λ.text.section f, 0, code, Λ.text.filesz⟩
/-- The checker's tables. -/
def pTextRo : Part := ⟨Λ.textRo.section f, 0, ro, Λ.textRo.filesz⟩

/-- The parts after the start code. -/
def rest : List Part := [Λ.pOs, Λ.pStartRo, Λ.pText, Λ.pTextRo]

end LayerPar

/-- The labels of the start code, of the routines and of the tables of the start code. -/
def startLabels : List Kraken.Label :=
  Kraken.Program.labels Text.Start.code ++ (Kraken.Program.labels osPart ++ Kraken.Program.labels Text.Start.rodata)

/-! ## The facts Lean's kernel checks by evaluation: about the start code only, none about the binary -/

/-- No label of the start code, the routines and the tables of the start code is defined twice. -/
theorem start_nodup : startLabels.Nodup := by decide +kernel

set_option maxRecDepth 1000000 in
/-- The instructions of the start code name its own labels, the routines, its tables and the checker's two entries. -/
theorem start_closed :
    (Text.Start.code.all fun d => match d with
      | .instr i => i.usedLabels.all fun l => (startLabels ++ [V2.PARSE_ENTRY, V2.FOLD_ENTRY, WORKER_ENTRY]).contains l
      | _ => true) = true := by
  decide +kernel

/-- The tables of the start code hold no instruction. -/
theorem start_ro_data : (Text.Start.rodata.all fun d => !isInstrDir d) = true := by decide +kernel

/-- The routines, as directives, hold no instruction. -/
theorem os_data : (osPart.all fun d => !isInstrDir d) = true := by decide

namespace LayerPar

variable {f : File} {code ro : Program} (Λ : LayerPar f code ro)

theorem mem_parts {p : Part} (hp : p ∈ Λ.pStart :: Λ.rest) :
    p = Λ.pStart ∨ p = Λ.pOs ∨ p = Λ.pStartRo ∨ p = Λ.pText ∨ p = Λ.pTextRo := by
  simpa [rest] using hp

/-- The start code ends inside its segment. -/
theorem os_le : Λ.os ≤ Λ.start.filesz := @walk_le Λ.labels (Λ.start.section f) _ _ _ Λ.os_holds

include Λ in
/-- None of the labels of the start code is a label of the checker's text: the binary's table of labels has the
first in the first two segments and the second in the last two, and those lie apart. -/
theorem start_apart {a b : Kraken.Label} (ha : a ∈ startLabels) (hb : b ∈ Kraken.Program.labels (code ++ ro)) :
    a ≠ b := by
  obtain ⟨h1, h2, h3, h4⟩ := Λ.order
  have h5 := Λ.os_le
  have e1 : (Λ.start.section f).addr = Λ.start.addr := rfl
  have e2 : (Λ.startRo.section f).addr = Λ.startRo.addr := rfl
  have e3 : (Λ.text.section f).addr = Λ.text.addr := rfl
  have e4 : (Λ.textRo.section f).addr = Λ.textRo.addr := rfl
  rcases mem_labels_append.mp hb with hb | hb <;> rcases List.mem_append.mp ha with ha | ha
  · exact labels_apart Λ.start_holds Λ.text_holds (by omega) (by omega) (.inl (by omega)) ha hb
  · rcases List.mem_append.mp ha with ha | ha
    · exact labels_apart Λ.os_holds Λ.text_holds (by omega) (by omega) (.inl (by omega)) ha hb
    · exact labels_apart Λ.startRo_holds Λ.text_holds (by omega) (by omega) (.inl (by omega)) ha hb
  · exact labels_apart Λ.start_holds Λ.textRo_holds (by omega) (by omega) (.inl (by omega)) ha hb
  · rcases List.mem_append.mp ha with ha | ha
    · exact labels_apart Λ.os_holds Λ.textRo_holds (by omega) (by omega) (.inl (by omega)) ha hb
    · exact labels_apart Λ.startRo_holds Λ.textRo_holds (by omega) (by omega) (.inl (by omega)) ha hb

/-! ## The placement -/

theorem labels_eq : partLabels (Λ.pStart :: Λ.rest) = startLabels ++ Kraken.Program.labels (code ++ ro) := by
  simp [partLabels, rest, startLabels, pStart, pOs, pStartRo, pText, pTextRo, Kraken.Program.labels,
    List.filterMap_append]

/-- **The five parts of the binary are the parts of a placement.** -/
theorem chain (hC : ClosedText code ro) (hparse : V2.PARSE_ENTRY ∈ Kraken.Program.labels code)
    (hfold : V2.FOLD_ENTRY ∈ Kraken.Program.labels code)
    (hworker : WORKER_ENTRY ∈ Kraken.Program.labels code) : Chain Λ.labels f.sections Λ.pStart Λ.rest where
  holds := fun p hp => by
    rcases Λ.mem_parts hp with rfl | rfl | rfl | rfl | rfl
    · exact Λ.start_holds
    · exact Λ.os_holds
    · exact Λ.startRo_holds
    · exact Λ.text_holds
    · exact Λ.textRo_holds
  order := by
    obtain ⟨h1, h2, h3, h4⟩ := Λ.order
    refine ⟨Nat.le_refl _, ?_, ?_, ?_, trivial⟩
    · show Λ.start.addr + Λ.start.filesz ≤ Λ.startRo.addr + 0
      omega
    · show Λ.startRo.addr + Λ.startRo.filesz ≤ Λ.text.addr + 0
      omega
    · show Λ.text.addr + Λ.text.filesz ≤ Λ.textRo.addr + 0
      omega
  fits := by
    obtain ⟨h1, h2, h3, h4⟩ := Λ.order
    show Λ.textRo.addr + Λ.textRo.filesz < 2 ^ 64
    omega
  nodup := by
    rw [labels_eq, List.nodup_append]
    exact ⟨start_nodup, hC.labelsNodup, fun a ha b hb => Λ.start_apart ha hb⟩
  closed := fun p hp inst hin l hl => by
    rw [labels_eq]
    rcases Λ.mem_parts hp with rfl | rfl | rfl | rfl | rfl
    · have h1 : (inst.usedLabels.all fun l =>
          (startLabels ++ [V2.PARSE_ENTRY, V2.FOLD_ENTRY, WORKER_ENTRY]).contains l) = true :=
        List.all_eq_true.mp start_closed _ hin
      rcases List.mem_append.mp (List.contains_iff_mem.mp (List.all_eq_true.mp h1 l hl)) with h3 | h3
      · exact List.mem_append_left _ h3
      · refine List.mem_append_right _ (mem_labels_append.mpr (.inl ?_))
        rcases List.mem_cons.mp h3 with rfl | h3
        · exact hparse
        · rcases List.mem_cons.mp h3 with rfl | h3
          · exact hfold
          · rw [List.mem_singleton.mp h3]
            exact hworker
    · exact nomatch no_instr os_data _ hin
    · exact nomatch no_instr start_ro_data _ hin
    · exact List.mem_append_right _
        (hC.labelsClosed l (List.mem_flatMap.mpr ⟨.instr inst, List.mem_append_left _ hin, hl⟩))
    · exact nomatch hC.roData _ hin
  code := fun p hp => by
    have hs : f.sections = [Λ.start.section f, Λ.text.section f] := by rw [File.sections, Λ.code_eq]; rfl
    rcases Λ.mem_parts hp with rfl | rfl | rfl | rfl | rfl
    · exact .inr ⟨by rw [hs]; exact List.mem_cons_self, Λ.os_le⟩
    · exact .inl (no_instr os_data)
    · exact .inl (no_instr start_ro_data)
    · exact .inr ⟨by rw [hs]; exact List.mem_cons_of_mem _ List.mem_cons_self, Nat.le_refl _⟩
    · exact .inl hC.roData

end LayerPar

/-! ## The placement as a host -/

/-- The bytes a label or a block of bytes takes. -/
def dataSize : Directive → Nat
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

namespace LayerPar

variable {f : File} {code ro : Program} (Λ : LayerPar f code ro)
  (C : Chain Λ.labels f.sections Λ.pStart Λ.rest)

/-- The program after the start code. -/
def tail : Program := Doppio.Bytes.chain Λ.pStart.hi Λ.rest

/-- **The placement of the binary**: the start code, then the rest. -/
@[reducible] def layout : WellFormedLayout (Text.Start.code ++ Λ.tail) := C.wfl

/-- The placement as a host of Kraken. -/
@[reducible] def hostOf : Host := @Doppio.Par.Fork.host Λ.tail (Λ.layout C)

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
  have hm : c.name ∈ Kraken.Program.labels (Text.Start.code ++ Λ.tail) := by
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
theorem os_size : Λ.os + 73 = Λ.start.filesz :=
  (data_end (ds := osPart) (by decide) Λ.os_holds).symm

/-- **The six routines are, at the bytes, `movl $N, %eax`, `syscall` and `retq`.** -/
theorem routines : @Routines (Λ.hostOf C) f.sections := by
  letI := Λ.hostOf C
  have hs := Λ.start_mem
  have hz : Λ.os + 73 = (Λ.start.section f).size := Λ.os_size
  refine ⟨fun c => ?_⟩
  rw [Λ.entry_eq_at C c]
  have ho : osOffset c + 9 ≤ 73 := by cases c <;> decide
  refine ⟨_, _, ⟨_, hs, Λ.os + osOffset c, 5, by omega, rfl, rfl, Λ.os_mov c⟩,
    ⟨_, hs, Λ.os + osOffset c + 5, 2, by omega, rfl, rfl, Λ.os_syscall c⟩,
    fun hc => ⟨_, _, hs, Λ.os + osOffset c + 7, 1, by omega, rfl, rfl, Λ.os_ret c hc⟩⟩

/-- Kraken's step does not run at the address of a label that a block of data follows. -/
theorem no_step_at {K : Nat} (hK : PartAt Λ.labels (Text.Start.code ++ Λ.tail) (Λ.layout C).toLayout Λ.pOs K)
    {i : Nat} {name : Kraken.Label} {arr : ByteArray} (h1 : osPart[i]? = some (.label name))
    (h2 : osPart[i + 1]? = some (.byteArray arr)) (hz : 0 < arr.size) {a : Int64}
    (hat : Λ.labels.label? name = some a) (d : MachineData) (post : MachineState → Prop) :
    letI := Λ.layout C
    ¬ step1 (Text.Start.code ++ Λ.tail).toExecutable ⟨d, a⟩ post := by
  letI := Λ.layout C
  have hi : i + 1 < osPart.length := (List.getElem?_eq_some_iff.mp h2).1
  have hp1 : (Text.Start.code ++ Λ.tail)[K + i]? = some (.label name) :=
    (hK.seg.sits i (Nat.lt_of_succ_lt hi)).trans h1
  have hp2 : (Text.Start.code ++ Λ.tail)[K + i + 1]? = some (.byteArray arr) :=
    (hK.seg.sits (i + 1) hi).trans h2
  have ha : a = (Text.Start.code ++ Λ.tail).toExecutable.addrOf (K + i + 1) := by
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
  have hz : Λ.os + 73 = (Λ.start.section f).size := Λ.os_size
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
theorem image_eq {code0 : Program} (h0 : code0.all isCodeDir = true) {Kc Kr : Nat}
    (hKr : PartAt Λ.labels (Text.Start.code ++ Λ.tail) (Λ.layout C).toLayout Λ.pTextRo Kr) :
    @textImage (Λ.hostOf C) code0 ro Kc Kr = Loaded (Λ.textRo.section f) := by
  letI := Λ.hostOf C
  unfold textImage
  rw [@image_none (@instLabelsOfHost (Λ.hostOf C)) _ code0 0 (List.all_eq_true.mp h0), emp_sepConj]
  exact hKr.seg.image hKr.addr Λ.textRo_fits (List.all_eq_true.mp Λ.ro_dirs) (@instLabelsOfHost (Λ.hostOf C))

/-- A loaded segment's bytes are bytes of the image. -/
theorem image_of {g : Segment} (hg : g ∈ [Λ.start, Λ.startRo, Λ.text, Λ.textRo]) {x : Nat} (h1 : g.addr ≤ x)
    (h2 : x < g.addr + g.filesz) : f.image x :=
  ⟨g, by rw [Λ.loaded_eq]; exact hg, h1, by rw [Λ.memsz_eq g hg]; exact h2⟩

/-- The bytes of the checker's code in the placement are bytes of the image. -/
theorem codeSet_image {Kc : Nat}
    (hKc : PartAt Λ.labels (Text.Start.code ++ Λ.tail) (Λ.layout C).toLayout Λ.pText Kc) {x : Nat}
    (h : @V2.CodeSet (Λ.hostOf C) code Kc x) : f.image x := by
  letI := Λ.layout C
  have hsz : (Text.Start.code ++ Λ.tail).toExecutable.sizeBefore (Kc + code.length) -
      (Text.Start.code ++ Λ.tail).toExecutable.sizeBefore Kc = Λ.text.filesz - 0 := hKc.size
  have haddr : (Text.Start.code ++ Λ.tail).toExecutable.addrOf Kc = (Λ.text.section f).at 0 := hKc.addr
  have h' : V2.InBlock ((Text.Start.code ++ Λ.tail).toExecutable.addrOf Kc).toBitVec
      ((Text.Start.code ++ Λ.tail).toExecutable.sizeBefore (Kc + code.length) -
        (Text.Start.code ++ Λ.tail).toExecutable.sizeBefore Kc) x := h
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

end LayerPar


/-- **The same for a program file with a `LayerPar`**: its segments lie one after the other and end below `2 ^ 32`. -/
theorem LayerPar.entry_exists {f : File} {code ro : Program} (Λ : LayerPar f code ro)
    (args : List (List UInt8)) (h0 : ∀ a ∈ args, 0 ∉ a) (hn : args.length < 2 ^ 32)
    (hl : (args.map List.length).sum < 2 ^ 32) : ∃ p, Entry f args p := by
  obtain ⟨h1, h2, h3, h4⟩ := Λ.order
  have hm := Λ.memsz_eq
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hm
  obtain ⟨m1, m2, m3, m4⟩ := hm
  refine Doppio.entry_exists f ?_ ?_ args h0 hn hl
  · rw [Λ.loaded_eq]
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.Pairwise.nil, and_true, false_implies, implies_true]
    omega
  · rw [Λ.loaded_eq]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    omega

/-! ## The join -/

/-- **What the routines that the start code calls have to do**, in every program that holds the text `code ++ extra` (the release's, then the
worker's) and the tables `ro`: with some memory `P` that `cl_parse` leaves and some `claim` about a range,

* `cl_parse` returns, and leaves `P` when it answers 4;
* `cl_fold`, called with `P`, returns, with 0 only if `good` holds of the input;
* `rg_cl_fold`, called with `P` and a range, returns, with 0 only if `claim` holds of it;
* the claims of ranges that follow each other from 0 to 2^64-1 give `good`, for an input of at most 2^63 bytes. -/
def RoutinesDo (code extra ro : Program) (good : ByteArray → Prop) : Prop :=
  ∀ [Host] (k0 k1 : Nat), Code (code ++ extra) k0 → Code ro k1 →
    ∃ (P : Strong.CallArgs → List (BitVec 8) → Prop) (claim : ByteArray → Nat → Nat → Prop),
      Strong.ParseStepAt (Strong.ParseConcl P code ro) code ro k0 k1 ∧
      Strong.FoldStepAt P (Strong.FoldConcl (fun a c => c = ACCEPT → good a.b) code ro) code ro k0 k1 ∧
      WorkerStepAt P claim code ro k0 k1 ∧
      ∀ b, b.size ≤ 2 ^ 63 → AllMean claim good b

/-- The bytes of the first part of a text are bytes of the text. -/
theorem codeSet_append [Host] {code extra : Program} {k x : Nat} (h : V2.CodeSet code k x) : V2.CodeSet (code ++ extra) k x := by
  obtain ⟨i, hi, e⟩ := h
  refine ⟨i, Nat.lt_of_lt_of_le hi (Nat.sub_le_sub_right ?_ _), e⟩
  exact Kraken.Executable.sizeBefore_mono _ (by rw [List.length_append]; omega)

namespace LayerPar

variable {f : File} {code extra ro : Program} (Λ : LayerPar f (code ++ extra) ro)
  (C : Chain Λ.labels f.sections Λ.pStart Λ.rest)
include C

/-- **The address of a new routine in the placement is the address of its symbol.** -/
theorem new_eq_at (c : NewCall) :
    @entryNew (Λ.hostOf C) c = (Λ.start.section f).at (Λ.os + newOffset c) := by
  letI := Λ.layout C
  have hm : c.name ∈ Kraken.Program.labels (Text.Start.code ++ Λ.tail) := by
    show c.name ∈ Kraken.Program.labels (chainProg Λ.pStart Λ.rest)
    rw [Chain.labels_eq]
    refine List.mem_flatMap.mpr ⟨Λ.pOs, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
    show c.name ∈ Kraken.Program.labels osPart
    cases c <;> decide
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (Kraken.label?_isSome_of_mem hm)
  have hL : Λ.labels.label? c.name = some a := C.sub _ _ ha
  obtain rfl := Option.some.inj (hL.symm.trans (Λ.new_at c))
  exact Kraken.Labels.label!_of_label? ha

/-- **A run of the program is a run of the file's bytes.** -/
theorem fileRuns : @FileRuns (Λ.hostOf C) f := by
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
  refine @FileRuns.mk (Λ.hostOf C) f ?_ ?_ ?_
  · exact fun h => eventually_of_procStep hp2 hfit (Placed.process (W := Λ.layout C) C.placed (Λ.routines C) h)
  · intro p hex
    refine eventually_of_procStep hp2 hfit (eventually_weaken _ _ _ _ ?_ (exit_run (H := Λ.hostOf C) (image := f.image) (Λ.routines C) hex))
    exact fun q hq => ⟨exits_of_machine hp2 hfit hq.1, hq.2⟩
  · intro c
    have hs := Λ.start_mem
    have hz : Λ.os + 73 = (Λ.start.section f).size := Λ.os_size
    have hc : newOffset c + 8 ≤ 73 := by cases c <;> decide
    rw [Λ.new_eq_at C c]
    exact ⟨_, _, _, fetch_of_machine hp2 hfit ⟨_, hs, Λ.os + newOffset c, 5, by omega, rfl, rfl, Λ.new_mov c⟩,
      fetch_of_machine hp2 hfit ⟨_, hs, Λ.os + newOffset c + 5, 2, by omega, rfl, rfl, Λ.new_syscall c⟩,
      fetch_of_machine hp2 hfit ⟨_, hs, Λ.os + newOffset c + 7, 1, by omega, rfl, rfl, Λ.new_ret c⟩⟩

/-- **Every run of the process of the file comes to its exit, with the status 0 only if `good` holds of the input**, whatever the system calls
answer and however the children end. -/
theorem runs {good : ByteArray → Prop} (h : RoutinesDo code extra ro good) {args : List (List UInt8)} {p : Proc} (hp : Entry f args p) :
    Eventually (parStep f)
      (fun q => ∃ status, Exits f q.p status ∧
        (status = 0 → ∃ name fd b, fileArgPar (args.drop 1) = some name ∧ q.p.input = some ⟨name, fd, b, true⟩ ∧ good b)) ⟨p, []⟩ := by
  obtain ⟨Kc, hKc⟩ := C.parts (p := Λ.pText) (by simp [rest])
  obtain ⟨Kr, hKr⟩ := C.parts (p := Λ.pTextRo) (by simp [rest])
  have R := Λ.fileRuns C
  have hdirs : code.all isCodeDir = true := (Bool.and_eq_true_iff.mp (List.all_append ▸ Λ.code_dirs)).1
  obtain ⟨P, claim, hparse, hfold, hworker, hall⟩ := @h (Λ.hostOf C) Kc Kr hKc.isInfix hKr.isInfix
  have A : @Doppio.Par.Fork.Assumed Λ.tail (Λ.layout C) f.image code ro Kc Kr (sectionHeap (Λ.textRo.section f)) P claim good :=
    @Doppio.Par.Fork.Assumed.mk Λ.tail (Λ.layout C) f.image code ro Kc Kr _ P claim good
      (@Doppio.Par.Fork.Given.mk Λ.tail (Λ.layout C) f.image code ro Kc Kr _ P claim (Λ.osEntries C)
        (fun x hx => Λ.codeSet_image C hKc (@codeSet_append (Λ.hostOf C) code extra Kc x hx))
        (by rw [Λ.image_eq C hdirs hKr]; exact sectionHeap_holds _ Λ.textRo_fits) hworker)
      hparse hfold hall
  have h1 := @Doppio.Par.Fork.start_ends Λ.tail (Λ.layout C) f.image code ro Kc Kr _ P claim good A p args (Λ.startState C hp)
  refine eventually_trans _ _ _ _ (@parent_run_file f (Λ.hostOf C) R _ _ h1 [] .nil) ?_
  rintro ⟨q', kids'⟩ ⟨⟨q, kids⟩, ⟨hex, hst, hok⟩, e, -⟩
  dsimp only at e hex hst hok
  subst e
  refine eventually_weaken _ _ _ _ ?_ (parent_of_step (kids := kids') (@FileRuns.exit (Λ.hostOf C) f R _ hex))
  rintro ⟨q', _⟩ ⟨⟨he, hin⟩, rfl⟩
  refine ⟨_, he, fun h0 => ?_⟩
  obtain ⟨⟨name, fd, b, ended⟩, he, hended, hname, hgood⟩ := hok (by omega)
  obtain rfl : ended = true := hended
  exact ⟨name, fd, b, hname, hin.trans he, hgood⟩

end LayerPar

end Doppio.Par.Link

#print axioms Doppio.Par.Link.LayerPar.fileRuns
#print axioms Doppio.Par.Link.LayerPar.runs
