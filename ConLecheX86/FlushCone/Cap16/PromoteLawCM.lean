import ConLecheX86.FlushCone.Cap16.PromoteStepCM

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Model
open ConLecheX86.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws)
open ConLecheX86.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Compose.OuterCap (theOuterCM)
open ConLecheX86.Prove.F9.FlushInst (KeepW TiledW TiledW4 capViewCM theFlushCM D5Env)
open ConLecheX86.Prove.Cap16 (RehashView)
open ConLecheX86.Cap16.BvarSweep (BvarView BvarOKBelow sweepScr)
open ConLecheX86.Prove.Cap16.Part119 (PromoData M2Pure ghost PostPure)
open ConLecheX86.Model.Cap16 (promoteRoots)
open ConLecheX86.Prove.Store (StoreImg GenImg StoreTImg)

namespace ConLecheX86.Prove.Cap16.PartStep

section
variable [XHost] (M : LMap) (F11 Front : Outer) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLaws rd room cap preB)

/-- The declaration interface at the per-map whole view with the tied cap outer part. -/
abbrev ICM := ConLecheX86.Prove.F9.IfaceWholeM.ifaceWhole M (theOuterCM F11 Front M Lw) L

/-- **The promotion's step relation at `theFlushCM`** (`partsThe`'s `hpr`). -/
def promoteCM (s : St) (g : DG (theOuterCM F11 Front M Lw)) (s' : St) (g' : DG (theOuterCM F11 Front M Lw)) :
    Prop :=
  KeepW (capViewCM F11 Front M Lw) s g s' g' ∧ TiledW4 (capViewCM F11 Front M Lw) s' g'

end

end ConLecheX86.Prove.Cap16.PartStep
