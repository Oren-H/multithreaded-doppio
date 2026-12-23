import ConLecheX86.Prove.F9.FlushInstCapM
import ConLecheX86.Prove.F9.ClCheckCapAcceptT

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Model
open ConLecheX86.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws)
open ConLecheX86.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Compose.OuterCap (theOuterCM)

namespace ConLecheX86.Prove.F9.FlushInst

section
variable [XHost] (M : LMap) (F11 Front : Outer) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLaws rd room cap preB)

def FlTheCM (σ : St) (g : DG (theOuterCM F11 Front M Lw)) (σ' : St) (g' : DG (theOuterCM F11 Front M Lw)) :
    Prop :=
  FlStoreW (capViewCM F11 Front M Lw) σ g σ' g' ∧ ConLecheX86.Prove.F9.ClCheckCap.FlSemW σ σ'

def theFlushCM :
    ConLecheX86.Prove.F9.Flush.FlushI
      (ConLecheX86.Prove.F9.IfaceWholeM.ifaceWhole M (theOuterCM F11 Front M Lw) L) :=
  flushWCM M F11 Front Lw L (FlTheCM M F11 Front Lw) (fun _ _ _ _ h => h.1)

end

end ConLecheX86.Prove.F9.FlushInst
