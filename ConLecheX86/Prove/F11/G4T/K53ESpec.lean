import ConLecheX86.Prove.F11.G4T.KSpec
import ConLecheX86.Prove.F11.Nest.EForm

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4T.K53Erase

open ConLecheX86.Prove.F11

variable [XHost]

end ConLecheX86.Prove.F11.G4T.K53Erase

namespace ConLecheX86.Prove.F11.G4T.K53

open ConLecheX86.Prove.F11

variable [XHost]

def k53EC (T : TierI) (nd : Nat) : Contract (IArgs T Args) :=
  ibEC T (sig nd) (model T) (fun _ => True) (fun a _ _ x' => x'.env = a.x.env)

end ConLecheX86.Prove.F11.G4T.K53
