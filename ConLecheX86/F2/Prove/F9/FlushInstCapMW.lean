import ConLecheX86.F2.Prove.F9.FlushInstCapM
import ConLecheX86.F2.Prove.F9.FlushInstWF
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeMR
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws IfaceWholeLawsR)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)

namespace ConLecheX86.F2.Prove.F9.FlushInst

section
variable [X86WP.XHost] (M : LMap) {L2 : ConLecheX86.Model.Lim2} (F11 Front : Outer L2) (Lw : Nat)
  {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray}
  (L : IfaceWholeLawsR L2 rd room cap preB)

def flushWCM (DF : DeclFacts2 L2)
    (Fl : St L2 → DG (theOuterCM F11 Front M Lw) → St L2 → DG (theOuterCM F11 Front M Lw) → Prop)
    (hFl : ∀ σ g σ' g', Fl σ g σ' g' → FlStoreW (capViewCM F11 Front M Lw) σ g σ' g') :
    ConLecheX86.Prove.F9.Flush.FlushI
      (F2.Prove.F9.IfaceWholeM.ifaceWholeR M (theOuterCM F11 Front M Lw) L) :=
  flushW M (theOuterCM F11 Front M Lw) L DF (capViewCM F11 Front M Lw)
    (bndSplitW M (theOuterCM F11 Front M Lw) L (capCellsCM F11 Front M Lw)) Fl hFl

end

end ConLecheX86.F2.Prove.F9.FlushInst
