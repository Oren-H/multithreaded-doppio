import ConLecheX86.Prove.F11.G4.Calls
import ConLecheX86.Prove.F11.G4.P2Spec
import ConLecheX86.Prove.F11.G4.P0bCode
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86Text.F2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4.P0bSpec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P0b
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P0b
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4

variable [XHost] (T : TierI)

/-- **The contract of `ib_close_lams`**: M4b's `closeLams bs i body` at `T.I`. -/
def closeLamsC (nd : Nat) : Contract (IArgs T ClA) :=
  ibC T (closeLamsSig nd) (fun x _ => @closeLamsF2 RState T.I x.bs x.i x.body)

/-- **The contract of `ib_class_gen_rule`**: M4b's `classGenRule g recCls cvGs rlvls c x` at `T.I`, `recCls` the
G's RD's. -/
def genRuleC (nd : Nat) : Contract (IArgs T GrA) :=
  ibC T (genRuleSig nd) (fun a _ => @classGenRuleF2 RState T.I a.g a.q.rd.recCls a.cvGs a.rlvls a.c a.x)

end ConLecheX86.F2.Prove.F11.G4.P0b
