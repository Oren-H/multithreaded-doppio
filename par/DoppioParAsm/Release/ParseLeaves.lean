import DoppioParAsm.Release.ClFold

/-!
# `cl_parse` leaves what `rg_cl_fold` wants

`cl_fold_claim_with` asks for a call with the memory `Between`. This is what the release's `cl_parse` leaves when it returns 4: `parse_leaves` is
the release's step for its first call (`parseStep_of_conclS`) at the parts by which `Between` is defined. The release's own statement about
its two calls says only that some such invariant exists. With this the hypothesis of the worker's theorem is not empty, and the start code
has a theorem to go by.
-/

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Check (CallArgs Code)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose.Supply

namespace Doppio.Par.Release

/-- **The release's `cl_parse` leaves the invariant of `cl_fold_claim_with`**: a call that keeps its rules returns, and when it answers
`PARSED`, the work region's bytes satisfy `Between`. -/
theorem parse_leaves (r : Rest) [Host] {k0 k1 : Nat} (hc : Code C k0) (hr : Code R k1) :
    ConLecheX86.Hand.Own.Weak.ParseStepAtW @ConLecheX86.Hand.Own.PinCells.CallInE
      (ConLecheX86.Hand.Own.Weak.ParseConclIn (Between r k0 k1) C R) C R k0 k1 :=
  ConLecheX86.F2.Compose.C.parseStep_of_conclS _
    (ConLecheX86.F2.Compose.C.sketchS _ ConLecheX86.F2.Walk.Parse.parseWalkF2
      (ConLecheX86.F2.Compose.TopB.retry_DFA df dfa ConLecheX86.F2.Prove.F0.EntryLayoutX.entry_layout_x_join_meets (drvFold_at r) r.side r.keeps)
      (ConLecheX86.F2.Compose.FrPost.AreasSupply.hT_areas _ _ (fun _ _ _ _ _ _ _ => rfl)))
    k0 k1 hc hr

end Doppio.Par.Release

#print axioms Doppio.Par.Release.parse_leaves
