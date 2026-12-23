import ConLecheX86.Prove.F9.ArmX193
import ConLecheX86.Prove.F9.DeclKind

open Kraken.X64

namespace ConLecheX86.Prove.F9.Decl.Kind

open X86WP (XHost)
open ConLecheX86.Prove.F9.ArmX (kindXC withTbl_meets_of)

variable [XHost] (I : Iface)

/-- **The six arms' contracts with the read-only table in their pre**: `Arms`, at `kindXC` instead of `kindC`.
Same six labels, same reservation, same order. -/
structure ArmsX (d : Nat) : Prop where
  thm : (kindXC I (some 3)).Meets d (Kraken.Labels.label! "check_thm_val")
  defn : (kindXC I (some 2)).Meets d (Kraken.Labels.label! "check_defn_val")
  ind : (kindXC I (some 6)).Meets d (Kraken.Labels.label! "ib_check_ind_decl")
  ax : (kindXC I (some 1)).Meets d (Kraken.Labels.label! "check_axiom")
  opq : (kindXC I (some 4)).Meets d (Kraken.Labels.label! "check_opaque_val")
  quot : (kindXC I (some 5)).Meets d (Kraken.Labels.label! "check_quot")

end ConLecheX86.Prove.F9.Decl.Kind
