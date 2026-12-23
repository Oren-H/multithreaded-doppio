import ConLecheX86.Prove.F11.G4T.ClassesCtorsLemmas
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4T.ClassesCtors

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G4T.MinorSlot (RdRO)

/-! ## The model after `classFieldsAgree` -/

section Model

variable (T : TierI)

end Model

/-! ## The point -/

variable [XHost] (T : TierI)
variable (L : Leaf.EnvLink T.V)

abbrev joinBAddr (k : Nat) : Int64 := Host.addrOf (k + 115)

end ConLecheX86.Prove.F11.G4T.ClassesCtors
