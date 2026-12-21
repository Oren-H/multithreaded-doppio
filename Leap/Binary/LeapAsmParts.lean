module

public import Leap.Binary.Leap
public import Leap.Binary.LeapAsm
public import Leap.Bytes.PlaceChain
public import Leap.Bytes.LeapAsm.Theorems
public import Leap.Start.Text
import all Leap.Asm
import all Leap.AsmPinData
import all Leap.Start.Text

/-!
# The five parts of `leap-asm` are the parts of a placement

`checker/bin/leap-asm` holds five parts in its four loaded sections: the start code and the six routines of the
system calls (`.text`), the tables of the start code (`.rodata`), the checker's code (`.hand.text`) and the
checker's tables (`.hand.rodata`). `asm_chain` says that they are the parts of a placement of Kraken
(`Chain`, `Leap/Bytes/PlaceChain.lean`): each is what its section holds (the theorems of `Leap/Bytes/LeapAsm/`;
for the routines `os_holds`, with their bytes as blocks of data), they lie one after the other, no label is
defined twice, the instructions name labels of the binary only, and the parts with instructions lie in the two
code sections. Lean's kernel checks the facts about the labels of the start code by evaluation; those about the
checker's text are parts of `ClosedText`, which the statements of `Challenge.lean` carry. That no label of the
start code is a label of the checker's text needs no evaluation: `Holds` has each label at an address of its
part, and the parts lie in sections apart (`start_apart`).

Nothing here is trusted.
-/

public section

namespace Leap.Machine

open Kraken (Labels WellFormedLayout)
open Leap.Bytes
open ConLecheX86.Check ConLecheX86.Text ConLecheX86.Start
open X86WP.Heap

/-! ## The parts -/

/-- **The six routines of `checker/start/os.s` as directives of Kraken**: for each its label, and its bytes as a
block of data (`syscall` is not in Kraken's syntax). -/
@[expose] def osPart : Program := [
  .label "os_openat", .byteArray ⟨#[0xb8, 0x01, 0x01, 0x00, 0x00, 0x0f, 0x05, 0xc3]⟩,
  .label "os_fstat", .byteArray ⟨#[0xb8, 0x05, 0x00, 0x00, 0x00, 0x0f, 0x05, 0xc3]⟩,
  .label "os_mmap", .byteArray ⟨#[0xb8, 0x09, 0x00, 0x00, 0x00, 0x0f, 0x05, 0xc3]⟩,
  .label "os_madvise", .byteArray ⟨#[0xb8, 0x1c, 0x00, 0x00, 0x00, 0x0f, 0x05, 0xc3]⟩,
  .label "os_write", .byteArray ⟨#[0xb8, 0x01, 0x00, 0x00, 0x00, 0x0f, 0x05, 0xc3]⟩,
  .label "os_exit", .byteArray ⟨#[0xb8, 0xe7, 0x00, 0x00, 0x00, 0x0f, 0x05, 0xeb, 0xf7]⟩]

/-- The section `.text` holds the six routines from the end of the start code to its last byte. -/
theorem os_holds : Holds LeapAsm.labels LeapAsm.startText LeapAsm.oOs osPart LeapAsm.startText.size := by
  decide +kernel

/-- The start code, in `.text`. -/
@[expose] def pStart : Part := ⟨LeapAsm.startText, 0, Start.code, LeapAsm.oOs⟩
/-- The six routines, in `.text`. -/
@[expose] def pOs : Part := ⟨LeapAsm.startText, LeapAsm.oOs, osPart, LeapAsm.startText.size⟩
/-- The tables of the start code, `.rodata`. -/
@[expose] def pStartRo : Part := ⟨LeapAsm.startRodata, 0, Start.rodata, LeapAsm.startRodata.size⟩
/-- The checker's code, `.hand.text`. -/
@[expose] def pCode : Part := ⟨LeapAsm.text, 0, ConLecheX86.Text.Version5.code, LeapAsm.text.size⟩
/-- The checker's tables, `.hand.rodata`. -/
@[expose] def pRo : Part := ⟨LeapAsm.rodata, 0, ConLecheX86.Text.Version5.rodata, LeapAsm.rodata.size⟩

/-- The parts after the start code. -/
@[expose] def asmRest : List Part := [pOs, pStartRo, pCode, pRo]

/-- The labels of the start code, of the routines and of the tables of the start code. -/
@[expose] def startLabels : List Kraken.Label :=
  Kraken.Program.labels Start.code ++ (Kraken.Program.labels osPart ++ Kraken.Program.labels Start.rodata)

/-! ## The facts Lean's kernel checks by evaluation -/

/-- No label of the start code, the routines and the tables of the start code is defined twice. -/
theorem start_nodup : startLabels.Nodup := by decide +kernel

set_option maxRecDepth 1000000 in
/-- The instructions of the start code name its own labels, the routines, its tables and the checker's three
entries. -/
theorem start_closed :
    (Start.code.all fun d => match d with
      | .instr i => i.usedLabels.all fun l => (startLabels ++ ["cl_check", "cl_parse", "cl_fold"]).contains l
      | _ => true) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
/-- The checker's three entries are labels of its code. -/
theorem entries_in :
    (["cl_check", "cl_parse", "cl_fold"].all fun l => (Kraken.Program.labels ConLecheX86.Text.Version5.code).contains l) = true := by
  decide +kernel

/-- The tables of the start code hold no instruction. -/
theorem start_ro_data : (Start.rodata.all fun d => !isInstrDir d) = true := by decide +kernel

/-- The routines, as directives, hold no instruction. -/
theorem os_data : (osPart.all fun d => !isInstrDir d) = true := by decide

/-! ## The labels of the start code are not labels of the checker's text -/

/-- **Labels of two parts that sections hold at addresses apart are different labels**: `Holds` has each label
of a part at an address of the part, in the one table of labels. -/
theorem labels_apart {L : Labels} {s t : Section} {o o' p p' : Nat} {ds es : Program}
    (h₁ : Holds L s o ds o') (h₂ : Holds L t p es p') (hs : s.addr + o' < 2 ^ 64) (ht : t.addr + p' < 2 ^ 64)
    (hd : s.addr + o' < t.addr + p ∨ t.addr + p' < s.addr + o)
    {a b : Kraken.Label} (ha : a ∈ Kraken.Program.labels ds) (hb : b ∈ Kraken.Program.labels es) : a ≠ b := by
  rintro rfl
  obtain ⟨x, hx1, hx2, hx⟩ := @walk_label L s _ _ _ h₁ _ ha
  obtain ⟨y, hy1, hy2, hy⟩ := @walk_label L t _ _ _ h₂ _ hb
  have e : s.at x = t.at y := Option.some.inj (hx.symm.trans hy)
  have e2 := congrArg (fun v : Int64 => v.toBitVec.toNat) e
  simp only [at_toBitVec, BitVec.toNat_ofNat] at e2
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e2
  omega

/-- None of the labels of the start code is a label of the checker's text: the binary's table of symbols has the
first in `.text` and `.rodata` and the second in `.hand.text` and `.hand.rodata`, and those sections lie apart. -/
theorem start_apart {a b : Kraken.Label} (ha : a ∈ startLabels)
    (hb : b ∈ Kraken.Program.labels (ConLecheX86.Text.Version5.code ++ ConLecheX86.Text.Version5.rodata)) :
    a ≠ b := by
  rw [Kraken.Program.labels, List.filterMap_append] at hb
  rcases List.mem_append.mp ha with ha | ha
  · rcases List.mem_append.mp hb with hb | hb
    · exact labels_apart LeapAsm.start_is_code LeapAsm.text_is_code (by decide) (by decide) (by decide) ha hb
    · exact labels_apart LeapAsm.start_is_code LeapAsm.rodata_is_image (by decide) (by decide) (by decide) ha hb
  · rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_append.mp hb with hb | hb
      · exact labels_apart os_holds LeapAsm.text_is_code (by decide) (by decide) (by decide) ha hb
      · exact labels_apart os_holds LeapAsm.rodata_is_image (by decide) (by decide) (by decide) ha hb
    · rcases List.mem_append.mp hb with hb | hb
      · exact labels_apart LeapAsm.start_rodata_is_image LeapAsm.text_is_code (by decide) (by decide) (by decide)
          ha hb
      · exact labels_apart LeapAsm.start_rodata_is_image LeapAsm.rodata_is_image (by decide) (by decide)
          (by decide) ha hb

/-! ## The placement -/

theorem mem_parts {p : Part} (hp : p ∈ pStart :: asmRest) :
    p = pStart ∨ p = pOs ∨ p = pStartRo ∨ p = pCode ∨ p = pRo := by
  simpa [asmRest] using hp

theorem asm_labels :
    partLabels (pStart :: asmRest) =
      startLabels ++ Kraken.Program.labels (ConLecheX86.Text.Version5.code ++ ConLecheX86.Text.Version5.rodata) := by
  simp [partLabels, asmRest, startLabels, pStart, pOs, pStartRo, pCode, pRo, Kraken.Program.labels,
    List.filterMap_append]

/-- **The five parts of `leap-asm` are the parts of a placement.** -/
theorem asm_chain (hC : ClosedText ConLecheX86.Text.Version5.code ConLecheX86.Text.Version5.rodata) :
    Chain LeapAsm.labels asmCode pStart asmRest where
  holds := fun p hp => by
    rcases mem_parts hp with rfl | rfl | rfl | rfl | rfl
    · exact LeapAsm.start_is_code
    · exact os_holds
    · exact LeapAsm.start_rodata_is_image
    · exact LeapAsm.text_is_code
    · exact LeapAsm.rodata_is_image
  order := ⟨by decide, by decide, by decide, by decide, trivial⟩
  fits := by decide
  nodup := by
    rw [asm_labels, List.nodup_append]
    refine ⟨start_nodup, hC.labelsNodup, fun a ha b hb => ?_⟩
    exact start_apart ha hb
  closed := fun p hp inst hin l hl => by
    rw [asm_labels]
    rcases mem_parts hp with rfl | rfl | rfl | rfl | rfl
    · have h1 : (inst.usedLabels.all fun l =>
          (startLabels ++ ["cl_check", "cl_parse", "cl_fold"]).contains l) = true :=
        List.all_eq_true.mp start_closed _ hin
      have h2 : l ∈ startLabels ++ ["cl_check", "cl_parse", "cl_fold"] :=
        List.contains_iff_mem.mp (List.all_eq_true.mp h1 l hl)
      rcases List.mem_append.mp h2 with h3 | h3
      · exact List.mem_append_left _ h3
      · have h4 : (Kraken.Program.labels ConLecheX86.Text.Version5.code).contains l = true :=
          List.all_eq_true.mp entries_in l h3
        refine List.mem_append_right _ ?_
        have h5 : l ∈ Kraken.Program.labels ConLecheX86.Text.Version5.code := List.contains_iff_mem.mp h4
        simp only [Kraken.Program.labels, List.filterMap_append] at h5 ⊢
        exact List.mem_append_left _ h5
    · have := List.all_eq_true.mp os_data _ hin
      exact nomatch this
    · have := List.all_eq_true.mp start_ro_data _ hin
      exact nomatch this
    · exact List.mem_append_right _
        (hC.labelsClosed l (List.mem_flatMap.mpr ⟨.instr inst, List.mem_append_left _ hin, hl⟩))
    · exact nomatch hC.roData _ hin
  code := fun p hp => by
    rcases mem_parts hp with rfl | rfl | rfl | rfl | rfl
    · exact .inr ⟨List.mem_cons_self, by decide⟩
    · exact .inl fun d hd => by simpa using List.all_eq_true.mp os_data d hd
    · exact .inl fun d hd => by simpa using List.all_eq_true.mp start_ro_data d hd
    · exact .inr ⟨List.mem_cons_of_mem _ List.mem_cons_self, Nat.le_refl _⟩
    · exact .inl hC.roData

end Leap.Machine
