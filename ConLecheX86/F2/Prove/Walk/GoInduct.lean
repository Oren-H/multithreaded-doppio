import ConLecheX86.F2.Prove.Walk.GoC

open Kraken.X64

open X86WP X86WP.Mech ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Walk

variable [XHost]

/-- If each walk meets its contract at `dd` whenever both meet theirs at every smaller reservation, both meet
theirs at every reservation. -/
theorem go_induct {V : Tables2} {dm : Nat}
    (hM : ∀ dd, GoBelow V dm dd → (goMC V dm true dd).Meets dd (Kraken.Labels.label! "inst_rev_go_m"))
    (hP : ∀ dd, GoBelow V dm dd → (goMC V dm false dd).Meets dd (Kraken.Labels.label! "inst_rev_go_p")) :
    ∀ dd, (goMC V dm true dd).Meets dd (Kraken.Labels.label! "inst_rev_go_m") ∧
      (goMC V dm false dd).Meets dd (Kraken.Labels.label! "inst_rev_go_p") := by
  intro dd
  induction dd using Nat.strongRecOn with
  | _ dd ih =>
    have hb : GoBelow V dm dd := fun dd' h => ih dd' h
    exact ⟨hM dd hb, hP dd hb⟩

end ConLecheX86.F2.Prove.Walk
