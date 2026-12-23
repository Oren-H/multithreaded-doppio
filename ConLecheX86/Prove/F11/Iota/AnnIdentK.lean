import ConLecheX86.Prove.F11.Iota.Contracts
import ConLecheX86.Prove.F7.KEnv
import ConLecheX86.Prove.F7.KArm
import ConLecheX86.Prove.F11.KCallees

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Iota.Parts

/-! ## The view -/

/-- Every definition the view `fe` finds has a live value. -/
def DefLive (st : Store) (fe : EnvV) : Prop :=
  ∀ n cv v h, fe.findV st n = some (.defnInfo cv v h) → LiveE st v

section
variable [XHost] (W : KView)

end

end ConLecheX86.Prove.F11.Iota.Parts
