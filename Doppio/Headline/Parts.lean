module

public import Doppio.Headline.Layer
public import Doppio.Headline.Bridge
public import Doppio.Bytes.PlaceChain
public import Doppio.Statement.TwoCalls
import all Doppio.Start.Text

open Kraken.X64

/-!
# The five parts of the binary are the parts of a placement

A program file with a `Layer` holds five parts in its four loaded segments: the start code and the six routines of the
system calls, the tables of the start code, the checker's code, the checker's tables. `Layer.chain` says that they are
the parts of a placement of Kraken (`Chain`, `Doppio/Bytes/PlaceChain.lean`): each is what its section holds, they lie one
after the other, no label is defined twice, the instructions name labels of the parts only, and the parts with
instructions lie in the two code sections. Lean's kernel checks the facts about the labels of the start code by
evaluation; those about the checker's text are parts of `ClosedText`, which the premise on the checker's text carries.
That no label of the start code is a label of the checker's text needs no evaluation: `Holds` has each label at an
address of its part, and the parts lie in sections apart (`labels_apart`).

Nothing here is trusted.
-/

public section

namespace Doppio

open Doppio.Bytes
open ConLecheX86.Check ConLecheX86.Text

namespace Layer

variable {f : File} {code ro : Program} (Λ : Layer f code ro)

/-- The start code. -/
@[expose] def pStart : Part := ⟨Λ.start.section f, 0, Start.code, Λ.os⟩
/-- The six routines. -/
@[expose] def pOs : Part := ⟨Λ.start.section f, Λ.os, osPart, Λ.start.filesz⟩
/-- The tables of the start code. -/
@[expose] def pStartRo : Part := ⟨Λ.startRo.section f, 0, Start.rodata, Λ.startRo.filesz⟩
/-- The checker's code. -/
@[expose] def pText : Part := ⟨Λ.text.section f, 0, code, Λ.text.filesz⟩
/-- The checker's tables. -/
@[expose] def pTextRo : Part := ⟨Λ.textRo.section f, 0, ro, Λ.textRo.filesz⟩

/-- The parts after the start code. -/
@[expose] def rest : List Part := [Λ.pOs, Λ.pStartRo, Λ.pText, Λ.pTextRo]

end Layer

/-- The labels of the start code, of the routines and of the tables of the start code. -/
@[expose] def startLabels : List Kraken.Label :=
  Kraken.Program.labels Start.code ++ (Kraken.Program.labels osPart ++ Kraken.Program.labels Start.rodata)

/-! ## The facts Lean's kernel checks by evaluation: about the start code only, none about the binary -/

/-- No label of the start code, the routines and the tables of the start code is defined twice. -/
theorem start_nodup : startLabels.Nodup := by decide +kernel

set_option maxRecDepth 1000000 in
/-- The instructions of the start code name its own labels, the routines, its tables and the checker's two entries. -/
theorem start_closed :
    (Start.code.all fun d => match d with
      | .instr i => i.usedLabels.all fun l => (startLabels ++ [V2.PARSE_ENTRY, V2.FOLD_ENTRY]).contains l
      | _ => true) = true := by
  decide +kernel

/-- The tables of the start code hold no instruction. -/
theorem start_ro_data : (Start.rodata.all fun d => !isInstrDir d) = true := by decide +kernel

/-- The routines, as directives, hold no instruction. -/
theorem os_data : (osPart.all fun d => !isInstrDir d) = true := by decide

/-- A part whose directives are no instructions. -/
theorem no_instr {ds : Program} (h : (ds.all fun d => !isInstrDir d) = true) : ∀ d ∈ ds, isInstrDir d = false :=
  fun d hd => by simpa using List.all_eq_true.mp h d hd

/-! ## The labels of the start code are not labels of the checker's text -/

/-- **Labels of two parts that sections hold at addresses apart are different labels**: `Holds` has each label
of a part at an address of the part, in the one table of labels. -/
theorem labels_apart {L : Kraken.Labels} {s t : Section} {o o' p p' : Nat} {ds es : Program}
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

theorem mem_labels_append {l : Kraken.Label} {ds es : Program} :
    l ∈ Kraken.Program.labels (ds ++ es) ↔ l ∈ Kraken.Program.labels ds ∨ l ∈ Kraken.Program.labels es := by
  rw [Kraken.Program.labels, List.filterMap_append, List.mem_append]
  rfl

namespace Layer

variable {f : File} {code ro : Program} (Λ : Layer f code ro)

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
    (hfold : V2.FOLD_ENTRY ∈ Kraken.Program.labels code) : Chain Λ.labels f.sections Λ.pStart Λ.rest where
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
          (startLabels ++ [V2.PARSE_ENTRY, V2.FOLD_ENTRY]).contains l) = true :=
        List.all_eq_true.mp start_closed _ hin
      rcases List.mem_append.mp (List.contains_iff_mem.mp (List.all_eq_true.mp h1 l hl)) with h3 | h3
      · exact List.mem_append_left _ h3
      · refine List.mem_append_right _ (mem_labels_append.mpr (.inl ?_))
        rcases List.mem_cons.mp h3 with rfl | h3
        · exact hparse
        · rw [List.mem_singleton.mp h3]
          exact hfold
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

end Layer

end Doppio
