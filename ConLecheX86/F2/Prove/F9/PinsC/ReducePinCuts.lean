import ConLecheX86.F2.Prove.F9.PinsC.ReducePinIface
import ConLecheX86.F2.Prove.F9.PinsC.Bridge
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F9.PinsC.CrGlue
import ConLecheX86.F2.Prove.F9.PinsC.ReducePinModel
import ConLecheX86.Prove.F9.PinsC.ReducePinCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.F9.Pin
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc RecAt LpsAt CVAt)

namespace ConLecheX86.F2.Prove.F9.PinsC.ReducePin
open_if_ns ConLecheX86.Prove.F9.PinsC.ReducePin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.ReducePin

/-! ## The ghost values and the cuts -/

structure KG (T : Tables2) where
  b : Bool
  cv : CValH
  v : Handle
  x0 : QX T
  F0 : SepProp

variable [XHost] (A : ArmsI)

/-- What the checks established, up to and including the element's pin (`checkReducePinH_of`'s (1), (2)). -/
def ChkEl {T : Tables2} (q : KG T) (cN : CInfoH) : Prop :=
  pinMatchesM q.x0.hs (pOp q.b) q.cv.name q.cv.type q.cv.lps = true ∧
    q.x0.V.findV q.x0.st (hslot q.x0.hs (sEl q.b)) = some cN ∧ ckOf cN = 4 ∧
    pinMatchesM q.x0.hs (pEl q.b) cN.cv.name cN.cv.type cN.cv.lps = true

/-! ## The hypotheses of every region (the theorem's, `reduce_pin_meets`) -/

structure RPH (T : Tables2) : Prop where
  hT : TablesKeep2 T
  hP : PinsCI A T
  hfv : AtDecl A
  hK : ∀ wk V ci v, A.K.reducePinH wk V ci v = NatPins.checkReducePinHF2 A.C V ci ci.cv.name v
  hL : CoreLaws A.C
  hQM : MkQ T
  hR : RecFacts A
  hPM : pinMatchesOC.Meets 0 (Kraken.Labels.label! "pin_matches")
  hEF : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find")
  hTG : (termGuardC T).Meets 0 (Kraken.Labels.label! "pin_term_guard")
  hD : (defeqDC A).Meets 0 (Kraken.Labels.label! "defeq")
  hM : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app")
  hname : ConLecheX86.F2.Prove.F9.PinsC.NameHitF2
  hexpr : ConLecheX86.F2.Prove.F9.PinsC.ReducePin.ExprHitF2

section Regions

variable {A} {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F9.PinsC.ReducePin.code k) {T : Tables2} (H : RPH A T)
  (x : AArgs A RecK) (R : SepProp) (ra : Int64) (t : MachineData)
include hk H

end Regions

end ConLecheX86.F2.Prove.F9.PinsC.ReducePin
