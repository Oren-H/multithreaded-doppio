import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4.P1TmajAt
import ConLecheX86.Prove.F11.Nest.EForm

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P1
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P1
open_if_ns ConLecheX86.F2.Prove.F11

variable [XHost] (T : TierI)

/-- **The env-keeping contract of `ib_tmaj_at`**: `tmajAtC T nm` with the exit fact that the environment's
image is the entry's. -/
def tmajAtEC (nm : Nat) : Contract (IArgs T TmA) :=
  ibEC T (tmajAtSig nm) (fun x _ => @targetMajorAtF2 RState T.I x.ms x.c) (fun _ => True)
    (fun a _ _ x2 => x2.env = a.x.env)

end ConLecheX86.F2.Prove.F11.G4.P1
