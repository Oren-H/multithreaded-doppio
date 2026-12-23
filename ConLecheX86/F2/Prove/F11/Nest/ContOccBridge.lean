import ConLecheX86.F2.Prove.F11.Nest.ContCuts
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.PosFileCode
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

namespace ConLecheX86.F2.Prove.F11.Nest.Cont
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.Cont

open_if_ns ConLecheX86.Prove.F7
open X86WP.Heap
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11.Nest

variable [XHost] (T : TierI)

def NoccA.toNOA (x : NoccA) : NestN.NOA := ⟨x.L, x.names, x.lo, x.hi, x.e⟩

/-- A whole knot call's ghost, likewise. -/
def noccArgs (a : KArgs T.V NoccA) : KArgs T.V NestN.NOA :=
  { a with a := a.a.toNOA }

theorem nestOccKn_of_KR {entry : Int64} {d nd : Nat}
    (h : (ConLecheX86.F2.Prove.F11.NestN.nestOccKR T nd).Meets d entry) : (nestOccKn T nd).Meets d entry := by
  intro a R ra t hcall hargs hacc hstk
  exact h (noccArgs T a) R ra t hcall hargs hacc hstk

end ConLecheX86.F2.Prove.F11.Nest.Cont
