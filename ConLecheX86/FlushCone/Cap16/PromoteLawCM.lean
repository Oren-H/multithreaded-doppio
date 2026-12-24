import ConLecheX86.FlushCone.Cap16.PromoteInst
import ConLecheX86.Prove.F9.FlushPromoteC

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Model
open ConLecheX86.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws)
open ConLecheX86.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Compose.OuterCap (theOuterCM)
open ConLecheX86.Prove.F9.FlushInst (KeepW TiledW capViewCM theFlushCM D5Env)
open ConLecheX86.Prove.Cap16 (RehashView)
open ConLecheX86.Cap16.BvarSweep (BvarView BvarOKBelow sweepScr)
open ConLecheX86.Prove.Cap16.Part119 (PromoData)
open ConLecheX86.Model.Cap16 (promoteRoots)
open ConLecheX86.Prove.Store (StoreImg GenImg StoreTImg)

namespace ConLecheX86.Prove.Cap16.PartStep

section
variable [XHost] (M : LMap) (F11 Front : Outer) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLaws rd room cap preB)

/-- The declaration interface at the per-map whole view with the tied cap outer part. -/
abbrev ICM := ConLecheX86.Prove.F9.IfaceWholeM.ifaceWhole M (theOuterCM F11 Front M Lw) L

end

end ConLecheX86.Prove.Cap16.PartStep
