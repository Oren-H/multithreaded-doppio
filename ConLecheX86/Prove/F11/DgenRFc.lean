import ConLecheX86Text.F11Class1
import ConLecheX86.Prove.F11.DgenSpec
import ConLecheX86.Prove.F11.G4.P2Spec
import ConLecheX86.Prove.F11.G4T.FSpec
import ConLecheX86.Prove.F11.LeafForm
import ConLecheX86.Prove.F11.G4Callees
import ConLecheX86.Prove.F7.KArm
import ConLecheX86.M3b.Runs
import ConLecheX86.Prove.F11.TierLend

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Dgen.RFc

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dgen

variable (T : TierI)

/-! ## The model's two edges of the region -/

variable [XHost]

syntax "xdropF " term : tactic
macro_rules
  | `(tactic| xdropF $h) => `(tactic| first
      | exact ConLecheX86.Prove.F7.any_frame $h
      | (apply ConLecheX86.Prove.F7.any_absorb; xdropF $h))

end ConLecheX86.Prove.F11.Dgen.RFc
