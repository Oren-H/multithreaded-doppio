import ConLecheX86.F2.Prove.Walk.GoC

open Kraken.X64

open X86WP X86WP.Mech ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Walk

variable [XHost]

/-- If the walk meets its contract at `dd` whenever it meets it at every smaller reservation, it meets it at every reservation. -/
theorem go_induct {V : Tables2} {dm : Nat}
    (hM : ∀ dd, GoBelow V dm dd → (goMC V dm true dd).Meets dd (Kraken.Labels.label! "inst_rev_go_m")) :
    ∀ dd, (goMC V dm true dd).Meets dd (Kraken.Labels.label! "inst_rev_go_m") := by
  intro dd
  induction dd using Nat.strongRecOn with
  | _ dd ih => exact hM dd ih

end ConLecheX86.F2.Prove.Walk
