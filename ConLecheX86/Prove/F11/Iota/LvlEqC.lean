import ConLecheX86.Prove.F11.Iota.Model
import ConLecheX86.Prove.F11.Iota.Contracts
import ConLecheX86.Prove.F7.KArm
import ConLecheX86.Prove.F7.DefeqIface
import ConLecheX86.Prove.Lvl.EquivC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F7.Arm

namespace ConLecheX86.Prove.F11.Iota

variable [XHost] (V : KView)

variable [I : IndCtx RState]

/-- The signature below a fuel bound `N` (the induction of the proof). -/
abbrev sigLEB (N : Nat) : KSig LE Bool := { regs := fun σ x t => LE.regs σ x t ∧ x.F < N, res := resB }

end ConLecheX86.Prove.F11.Iota
