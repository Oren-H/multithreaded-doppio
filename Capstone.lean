import Challenge
import Leap.Binary.Leap
import Leap.Binary.LeapAsmProof

/-!
# The theorems at the bytes, from the six theorems

`Leap/Binary/` proves the theorems at the bytes of the two binaries from two premises, the statements of
`version5_accept` and `version5_two_step`. This file applies them to those two theorems, so that each of the nine
theorems below has no premise about the checker left: the whole run of `leap-asm` (`leap_asm_runs`, `leap_asm_sound`,
`leap_asm_text`) and a call of the checker in the binary of record (`leap_accept`, `leap_two_step` and their four forms
with the other meanings of an ACCEPT).

In this repository the two theorems are holes of `Challenge.lean`, so these nine rest on those holes. Their
proofs without a hole are in a second export, which `proof/closed.sh` makes: the export of the proofs
(`proof.ndjson`) joined with the export of these nine theorems and of everything their proofs use, the six
theorems taken from the first. `lake comparator` then checks that export against this file as it checks
`proof.ndjson` against `Challenge.lean`: each of the nine names has there a theorem of the type stated here, over
the same definitions, from `propext`, `Quot.sound` and `Classical.choice` alone, and the Lean kernel accepts
every declaration (`VERIFY.md`).
-/

namespace Leap.Closed

open Leap.Machine
open ConLecheX86.Check

universe w

/-- **Every run of a process of `leap-asm` ends, and with the status 0 only if con-leche's pure checker accepts
the FILE of its command line.** -/
theorem leap_asm_runs (h64 : System.Platform.numBits = 64) : AsmRuns PureAcceptsOwnAnd :=
  Leap.Machine.leap_asm_runs Final.version5_accept Final.version5_two_step h64

/-- **... only if the FILE has no proof of `False` among its records.** -/
theorem leap_asm_sound (V : Type w) [ConLeche.SetTheory V] (h64 : System.Platform.numBits = 64) :
    AsmRuns Strong.NoProofOfFalse :=
  Leap.Machine.leap_asm_sound V Final.version5_accept Final.version5_two_step h64

/-- **... only if the text of the FILE declares no theorem of the type `False`.** -/
theorem leap_asm_text (V : Type w) [ConLeche.SetTheory V] (h64 : System.Platform.numBits = 64) :
    AsmRuns fun b => ¬ ConLeche.jsonWithTheoremFalse [b] :=
  Leap.Machine.leap_asm_text V Final.version5_accept Final.version5_two_step h64

/-- **One call, at the bytes of the binary of record**: an ACCEPT means that con-leche accepts. -/
theorem leap_accept : leap.AcceptStatement Strong.ClaimAcc 0 :=
  Leap.Machine.leap_accept Final.version5_accept

/-- **Two calls, at the bytes of the binary of record.** -/
theorem leap_two_step : leap.TwoStepStatement Strong.ClaimAcc 189 386 :=
  Leap.Machine.leap_two_step Final.version5_two_step

/-- One call: an ACCEPT means no proof of `False` among the records of the file. -/
theorem leap_accept_sound (V : Type w) [ConLeche.SetTheory V] : leap.AcceptStatement Strong.ClaimSound 0 :=
  Leap.Machine.leap_accept_sound V Final.version5_accept

/-- Two calls: an ACCEPT means no proof of `False` among the records of the file. -/
theorem leap_two_step_sound (V : Type w) [ConLeche.SetTheory V] :
    leap.TwoStepStatement Strong.ClaimSound 189 386 :=
  Leap.Machine.leap_two_step_sound V Final.version5_two_step

/-- One call: an ACCEPT means that the text of the file declares no theorem of the type `False`. -/
theorem leap_accept_text (V : Type w) [ConLeche.SetTheory V] : leap.AcceptStatement Strong.ClaimText 0 :=
  Leap.Machine.leap_accept_text V Final.version5_accept

/-- Two calls: an ACCEPT means that the text of the file declares no theorem of the type `False`. -/
theorem leap_two_step_text (V : Type w) [ConLeche.SetTheory V] :
    leap.TwoStepStatement Strong.ClaimText 189 386 :=
  Leap.Machine.leap_two_step_text V Final.version5_two_step

end Leap.Closed
