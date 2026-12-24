import ConLecheX86.Prove.F7.KArm
import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86.Prove.F7.OffCycle
import ConLecheX86.M3c.Defeq
import ConLecheX86.Prove.F7.DefeqArms
import ConLecheX86.Prove.F7.LitK
import ConLecheX86.Prove.Store.Acc
import ConLecheX86.M3a.RedBase
import X86WP.Heap.Store
import X86WP.Mech.Contract
import ConLecheX86.Prove.Lvl.EquivC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F7.DefeqStuck

section Place

variable [XHost]

end Place

/-! ## The model's `defeqStuckH` at this arm -/

section Model

variable {eager : Bool} {kn : KnotH} {fe : EnvV} {d : Nat} {a b : Handle} {σ σ' : RState}

end Model

/-! ## The tag byte of `b` in `ecx`, and the answer code in `eax` -/

/-- The give-up memory: every part but the caller's frame goes into `anyHeap`. -/
syntax "xanyR " term : tactic
macro_rules
  | `(tactic| xanyR $h) =>
    `(tactic| (have hxany := any_frame $h; (repeat replace hxany := any_absorb hxany); exact hxany))

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

end ConLecheX86.Prove.F7.DefeqStuck
