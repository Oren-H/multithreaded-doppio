import ConLecheX86.Hand.F2.Prove.Kept.NamesLater.PassHead
import ConLecheX86.Hand.F2.Prove.Kept.NamesLater.PassEnds

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

namespace ConLecheX86.Hand.F2.Prove.Kept.NamesLater

variable [XHost]

/-- **`names_pass` meets its contract.** -/
theorem names_pass_meets_code {k : Nat} (hk : XInfixAt passCode k) (hrep : replayC.Meets 0 (Kraken.Labels.label! "names_replay")) : passLaterC.Meets 0 (Kraken.Labels.label! "names_pass") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  rw [memRegion_zero, emp_sepConj] at hmem
  obtain ⟨h14, h15, hok, ⟨hdx, hcx, h8⟩, hroom⟩ := hargs
  exact (pcuts x R ra t).runs_label (fun i => match i with
    | .entry => pn_entry hk x R ra t
    | .bit q => pn_bit hk x R ra t q
    | .v q m => pn_v hk x R ra t q m
    | .put q m => pn_put hk x R ra t q m
    | .full q => pn_full hk hrep x R ra t q
    | .zero v q => pn_zero hk x R ra t v q) .entry rfl ⟨rfl, hdf, ⟨h14, h15, hok, hdx, hcx, h8, hroom, hacc, hal⟩⟩ hmem

end ConLecheX86.Hand.F2.Prove.Kept.NamesLater
