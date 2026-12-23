import ConLecheX86.Prove.F11.G4T.MSpec
import ConLecheX86.Prove.F11.FamForm
import ConLecheX86.Prove.F11.Nest.EForm

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4.P4

open ConLecheX86.Prove.F11

variable [XHost] (T : TierI) (L : Leaf.EnvLink T.V)

/-- `ib_target_major_of`'s room bytes with the bound that the TMAJ's 8 words lie in the room. -/
def outE (a : G4T.IbTargetMajorOf.Args) (v : TargetMajor) (s : MachineData) (rt rt' : BitVec 64) : SepProp :=
  ⌜rt.toNat + 64 ≤ rt'.toNat⌝ ∗ G4T.IbTargetMajorOf.out a v s rt rt'

/-- `IbTargetMajorOf.sig nd` with `outE`. -/
def sigE (nd : Nat) : ISig G4T.IbTargetMajorOf.Args TargetMajor :=
  { G4T.IbTargetMajorOf.sig nd with out := outE }

end ConLecheX86.Prove.F11.G4.P4
