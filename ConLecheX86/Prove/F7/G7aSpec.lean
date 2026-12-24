import ConLecheX86.Prove.F7.KArm
import ConLecheX86.Prove.F7.KCallX
import ConLecheX86.Prove.F7.KWalk
import ConLecheX86.Prove.F7.OffCycle
import ConLecheX86.Prove.F7.EnvKView
import ConLecheX86.Prove.Env.Contracts
import ConLecheX86.M3a.Shared
import ConLecheX86.M3a.Iota
import ConLecheX86.M3c.Defeq
import ConLecheX86.M3c.DefeqRead
import ConLecheX86.M3c.PropPW

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env

namespace ConLecheX86.Prove.F7

/-! ## Arguments and results -/

/-- `prop_pw(rdi e)`: one expression handle. -/
structure HE where
  e : Handle

/-! ## The caller's facts about the image (`rmCX`'s `xi`) -/

section Facts

variable [XHost] (W : KView)

end Facts

/-! ## The contracts -/

section Contracts

variable [XHost] (V : KView) (W : KView) (K : EnvV → Nat → Bool → KnotH)

end Contracts

end ConLecheX86.Prove.F7
