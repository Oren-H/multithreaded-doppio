import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4T.K53ESpec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.K53Erase
open_if_ns ConLecheX86.Prove.F11.G4T.K53Erase
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.K53Erase

open_if_ns ConLecheX86.F2.Prove.F11

variable [XHost]

/-- **`ib_target_k53_erase` keeping the environment's image**: `eraseC T nd` in the `ibEC` form. -/
noncomputable def eraseEC (T : TierI) (nd : Nat) : Contract (IArgs T Args) :=
  ibEC T (sig nd) (model T) (fun _ => True) (fun a _ _ x' => x'.env = a.x.env)

end ConLecheX86.F2.Prove.F11.G4T.K53Erase

namespace ConLecheX86.F2.Prove.F11.G4T.K53
open_if_ns ConLecheX86.Prove.F11.G4T.K53
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.K53

open_if_ns ConLecheX86.F2.Prove.F11

variable [XHost]

noncomputable def k53EC (T : TierI) (nd : Nat) : Contract (IArgs T Args) :=
  ibEC T (sig nd) (model T) (fun _ => True) (fun a _ _ x' => x'.env = a.x.env)

end ConLecheX86.F2.Prove.F11.G4T.K53
