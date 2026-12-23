import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.Prove.F11.GenView
import ConLecheX86.F2.Prove.F11.StreamRecs
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.M4b.GenRec
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4.P5Spec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.G4.P5
open_if_ns ConLecheX86.Prove.F11.G4.P5
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P5

/-! ## `ib_class_gen_rec_ty` -/

variable [XHost]

variable (T : TierI)

/-- **The contract of `ib_class_gen_rec_ty`**: M4b's `classGenRecTy g c` at the tier's context. -/
def grtC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.G4.P5.GrtA) :=
  ibC T (ConLecheX86.Prove.F11.G4.P5.grtSig nd) (fun x _ => @classGenRecTyF2 RState T.I x.g x.c)

/-! ## `ib_class_rec_tys_ok` -/

/-- **The contract of `ib_class_rec_tys_ok`**: M4b's `classRecTysOk mode fe g p.k p.recs cvRis rd.recCls` at the
tier's context, `cvRis` the stream's checked constants. -/
def rtoC (mode : ConLeche.CheckMode) (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.G4.P5.RtoA) :=
  ibC T (ConLecheX86.Prove.F11.G4.P5.rtoSig nd) (fun x fe =>
    @classRecTysOkF2 RState T.I mode fe x.g x.p.k x.p.recs (x.p.recs.map (·.cvR)) x.q.rd.recCls)

end ConLecheX86.F2.Prove.F11.G4.P5
