import ConLecheX86.Prove.F11.G4T.NCallees
import ConLecheX86.M4b.RecCheck
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4T.KSpec

open Kraken.X64

noncomputable section

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T
open_if_ns ConLecheX86.Prove.F11.G4T
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T

open_if_ns ConLecheX86.F2.Prove.F11

namespace K53Erase

open_if_ns ConLecheX86.Prove.F11.G4T.K53Erase
variable [XHost]

/-- The model: M4b's `src.mapM eraseFVarTys` at `T.I`. -/
def model (T : TierI) (a : ConLecheX86.Prove.F11.G4T.K53Erase.Args) (_ : EnvV) : RM (List Handle) :=
  a.hs.mapM (fun b => @eraseFVarTysF2 RState T.I b)

def eraseC (T : TierI) (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.G4T.K53Erase.Args) := ibC T (ConLecheX86.Prove.F11.G4T.K53Erase.sig nd) (model T)

end K53Erase

namespace K53

open_if_ns ConLecheX86.Prove.F11.G4T.K53
variable [XHost]

/-- The model: M4b's `targetK53` at `T.I`. -/
def model (T : TierI) (a : ConLecheX86.Prove.F11.G4T.K53.Args) (fe : EnvV) : RM Bool :=
  @targetK53F2 RState T.I a.mode fe a.p a.fts a.Mc a.tele a.majDom a.f

def k53C (T : TierI) (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.G4T.K53.Args) := ibC T (ConLecheX86.Prove.F11.G4T.K53.sig nd) (model T)

end K53

end ConLecheX86.F2.Prove.F11.G4T
