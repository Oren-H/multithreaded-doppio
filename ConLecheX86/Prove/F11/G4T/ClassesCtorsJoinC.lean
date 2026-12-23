import ConLecheX86.Prove.F11.G4T.ClassesCtorsJoinB
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4T.ClassesCtors

open ConLecheX86.Prove.F11

variable [XHost] (T : TierI)
variable (L : Leaf.EnvLink T.V)

abbrev joinCAddr (k : Nat) : Int64 := Host.addrOf (k + 118)

end ConLecheX86.Prove.F11.G4T.ClassesCtors
