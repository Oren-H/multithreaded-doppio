import ConLecheX86.F2.Prove.Kept.ResWalkDefs

open Kraken.X64

open X86WP X86WP.Mech
open ConLecheX86.Prove.Exit (GiveUpAt)

namespace ConLecheX86.F2.Prove.Kept.Fresh

variable [XHost]

/-- **`res_walk`'s contract, X form**: `resWalkCB n` with the give-up at `cl_exhausted`. -/
def resWalkXB (n : Nat) : Contract RArgs :=
  { resWalkCB n with ends := fun _ t a s => GiveUpAt t a s ∧ a = Kraken.Labels.label! "cl_exhausted" }

/-- `res_walk`'s contract, X form, at every entry. -/
abbrev resWalkX : Contract RArgs := resWalkXB (2 ^ 64)

end ConLecheX86.F2.Prove.Kept.Fresh
