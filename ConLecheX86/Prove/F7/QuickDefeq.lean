import ConLecheX86.Prove.F7.DefeqArms
import X86WP.Heap.Store
import Kraken.X64.Parser
import ConLecheX86.M1.LinkHC
import ConLecheX86.Prove.Lvl.EquivC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLeche

namespace ConLecheX86.Prove.F7.QuickDefeq

open ConLecheX86.Prove.F7.Arm

/-! ## The code (the text's blocks, in order) -/

/-! ## The model's answers, case by case (run equations) -/

section Model

open ConLecheX86.Link

theorem tagOf_lt (v : Node) : tagOf v < 32 := by
  rcases v with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _ | _) | _ | (_ | _ | _) | _ <;>
    exact Nat.le_of_ble_eq_true rfl

end Model

/-! ## The contracts -/

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-! ## The region proof -/

end ConLecheX86.Prove.F7.QuickDefeq
