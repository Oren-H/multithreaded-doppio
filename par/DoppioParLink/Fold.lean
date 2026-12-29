import DoppioParStart.Whole
import DoppioParAsm.EntrySecond
import DoppioParAsm.MoreCode
import DoppioParLink.Count
import DoppioParModel.Worker
import ConLecheX86.F2.Entries.FoldLink
import ConLecheX86.Hand.Own.TopStrong

/-!
# The hypotheses of the start code's theorem, from the theorems about the routines

`start_ends` (`DoppioParStart/Whole.lean`) takes what the start code's three calls do as hypotheses. Here they are made from the statements in which
they are proved elsewhere:

* `workerStep_of`: `WorkerStepAt`, from the statement of step 5 about `rg_cl_fold` (`FoldClaim`, word for word the conclusion of
  `Release.cl_fold_claim_closed`);
* `parseStep_of`, `foldStep_of`: the release's two calls, `cl_parse` (`Release.parse_leaves`) and `cl_fold`;
* `all_of`: the claims of all ranges together are con-leche's yes, from `accOwnB_of_ranges` and `list_count`.

The statements to start from are taken as arguments here, so that this file does not import the release's composition (`Release/`, `Closed/`).

Two forms meet: step 5 and the release's proofs speak of a call with a pin buffer (`CallArgs` with `pins` and `pb`), the start code of
one without (`Strong.CallArgs`). As in the release's `TopStrong`, `toOld` puts in the text's own pin bytes.
-/

open Kraken.X64

namespace Doppio.Par.Link

open X86WP X86WP.Heap X86WP.Heap.SepProp
open ConLecheX86.Check
open ConLecheX86.Hand.Own.Claim ConLecheX86.Hand.Own.Weak ConLecheX86.Hand.Own.PinCells ConLecheX86.Hand.Own.PinConst ConLecheX86.Hand.Own.TopStrong
open Doppio.Par.EntryR (GivenAt Ended Returned)
open Doppio.Par.Fork (WorkerStepAt WorkerBack AllMean)
open ConLecheX86.Start (Cell)

/-- An effect tree whose requests pass a host's checks makes Kraken's plain step. -/
theorem all_of_allC (h : XHost) {post : MachineState → Prop} : ∀ e : Effects, @Kraken.Effects.AllC h post e → Kraken.Effects.All post e
  | .done _, H => H
  | .unimplemented _, H => H.elim
  | .gp_unaligned .., H => H.elim
  | .divide_error, H => H.elim
  | .unaligned_sp .., H => H.elim
  | .nonmem_load .., H => H.elim
  | .nonmem_store .., H => H.elim
  | .nonmem_rmw .., H => H.elim
  | @Kraken.Effects.undefined _ _ _ cont, H => fun v => all_of_allC h (cont v) (H v)
  | .require_read_access _ cont, H => all_of_allC h (cont ()) H.2
  | .require_write_access _ cont, H => all_of_allC h (cont ()) H.2
  | .require_exec_access _ cont, H => all_of_allC h (cont ()) H.2

/-- A run of the library's checked step is a run of Kraken's plain step. -/
theorem eventually_step1_of_step1C (h : XHost) {e : Executable} {post : MachineState → Prop} {s : MachineState}
    (H : Eventually (@step1C h e) post s) : Eventually (step1 e) post s := by
  induction H with
  | done s hs => exact .done s hs
  | step s m hs _ ih => exact .step s m (all_of_allC h _ hs.2) ih

end Doppio.Par.Link
