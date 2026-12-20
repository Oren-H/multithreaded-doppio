module

public import Leap.Binary.CallProof
public import Leap.Bytes.Theorems
public import Leap.Statement.AtAsm
public import Leap.Sound
import all Leap.Asm
import all Leap.AsmPinData

/-!
# The binary of record meets the statements of a call

THE THEOREMS OF THIS FILE are about the bytes of `checker/bin/leap`: its code section `.hand.text` and its table
section `.hand.rodata`, at the addresses `0x20000000` and `0x30000000` where the loader puts them
(`Leap.Machine.leap`). They say that these bytes meet the statements of `Leap/Binary/Call.lean`:

* `leap_accept`: a call of the entry at the offset 0 (`cl_check`), from `AcceptVersion5`;
* `leap_two_step`: the two calls of the entries at the offsets 189 (`cl_parse`) and 386 (`cl_fold`), from
  `TwoStepVersion5`;
* `leap_accept_sound`, `leap_two_step_sound`, `leap_accept_text`, `leap_two_step_text`: the same with the claims
  of `Leap/Sound.lean`: an ACCEPT means no proof of `False` among the records of the file, and that the text of
  the file is not one that declares a theorem of the type `False`.

`AcceptVersion5` and `TwoStepVersion5` are the statements of `Challenge.lean`, which the export of the proofs
proves; they are premises here, and everything else is proved in this repository, as Lean source. A reader of
these theorems reads `Leap/Binary/Call.lean` and `Leap/Binary/Machine.lean` with the decoder, and no longer the
statements about a Kraken program, its placement, its closure, its labels or the processor features of its
instructions: those are steps of the proof.

Five facts about the text and the data are checked here by evaluation in Lean's kernel: the code holds
instructions and labels only, the tables hold labels and numbers of at most 1024 bytes only, each chunk of the
table section is a number of 1024 bytes, and the three entries are at their offsets in the symbol table.
-/

public section

namespace Leap.Machine

open Leap.Bytes
open ConLecheX86.Check ConLecheX86.Text

/-- **The checker of the binary of record, as bytes.** -/
@[expose] def leap : Image := ⟨Binary.text, Binary.rodata⟩

set_option maxRecDepth 1000000 in
/-- The code of version 5 holds instructions and labels only. -/
theorem code_dirs : Version5.code.all isCodeDir = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- The tables of version 5 hold labels and numbers of at most 1024 bytes only. -/
theorem table_dirs : Version5.rodata.all isTableDir = true := by decide +kernel

/-- Each chunk of the table section is a number of 1024 bytes. -/
theorem rodata_chunks :
    (Binary.rodata.rows.all fun row => row.all fun c => decide (c < 2 ^ (8 * chunkBytes))) = true := by
  decide +kernel

/-- `cl_check` is the first byte of the code section. -/
theorem check_at : Binary.labels.label? ENTRY = some (Binary.text.at 0) := by decide +kernel

/-- `cl_parse` is at the offset 189 of the code section. -/
theorem parse_at : Binary.labels.label? V2.PARSE_ENTRY = some (Binary.text.at 189) := by decide +kernel

/-- `cl_fold` is at the offset 386 of the code section. -/
theorem fold_at : Binary.labels.label? V2.FOLD_ENTRY = some (Binary.text.at 386) := by decide +kernel

/-- **What is known of the two sections of the binary of record**, for a closed text. -/
theorem leap_parts (hC : ConLecheX86.Check.ClosedText Version5.code Version5.rodata) :
    TwoParts Binary.labels Binary.text Binary.rodata Version5.code Version5.rodata where
  text := text_is_code
  tables := rodata_is_image
  closed := hC
  codeDirs := List.all_eq_true.mp code_dirs
  tableDirs := List.all_eq_true.mp table_dirs
  wf := Section.wf_of_rows _ rodata_chunks
  order := by decide
  fits := by decide

/-- **One call, at the bytes of the binary of record.** -/
theorem leap_accept (h : Strong.AcceptVersion5) : leap.AcceptStatement Strong.ClaimAcc 0 :=
  (leap_parts h.1.base).accept check_at h

/-- **Two calls, at the bytes of the binary of record.** -/
theorem leap_two_step (h : Strong.TwoStepVersion5) : leap.TwoStepStatement Strong.ClaimAcc 189 386 :=
  (leap_parts h.1.base).twoStep parse_at fold_at h

universe w

/-- **One call, at the bytes: an ACCEPT means no proof of `False` among the records of the file.** -/
theorem leap_accept_sound (V : Type w) [ConLeche.SetTheory V] (h : Strong.AcceptVersion5) :
    leap.AcceptStatement Strong.ClaimSound 0 :=
  (leap_parts h.1.base).accept check_at (Strong.version5_accept_sound V h)

/-- **Two calls, at the bytes: an ACCEPT means no proof of `False` among the records of the file.** -/
theorem leap_two_step_sound (V : Type w) [ConLeche.SetTheory V] (h : Strong.TwoStepVersion5) :
    leap.TwoStepStatement Strong.ClaimSound 189 386 :=
  (leap_parts h.1.base).twoStep parse_at fold_at (Strong.version5_two_step_sound V h)

/-- **One call, at the bytes: an ACCEPT means that the text of the file declares no theorem of the type
`False`** (con-leche's template). -/
theorem leap_accept_text (V : Type w) [ConLeche.SetTheory V] (h : Strong.AcceptVersion5) :
    leap.AcceptStatement Strong.ClaimText 0 :=
  (leap_parts h.1.base).accept check_at (Strong.version5_accept_text V h)

/-- **Two calls, at the bytes: an ACCEPT means that the text of the file declares no theorem of the type
`False`.** -/
theorem leap_two_step_text (V : Type w) [ConLeche.SetTheory V] (h : Strong.TwoStepVersion5) :
    leap.TwoStepStatement Strong.ClaimText 189 386 :=
  (leap_parts h.1.base).twoStep parse_at fold_at (Strong.version5_two_step_text V h)

end Leap.Machine
