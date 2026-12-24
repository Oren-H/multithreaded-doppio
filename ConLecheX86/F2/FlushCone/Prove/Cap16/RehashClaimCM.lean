import ConLecheX86.F2.FlushCone.Prove.Cap16.PartRehashLawsCM
import ConLecheX86.F2.FlushCone.Prove.Cap16.RehashViewCM
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR
import ConLecheX86.F2.Flush.Rehash.Hash2
import ConLecheX86.F2.Flush.Rehash.Bin2
import ConLecheX86.F2.Flush.Rehash.Let2
import ConLecheX86.F2.Flush.Rehash.GenProbe2
import ConLecheX86.F2.Flush.Rehash.GenFar2
import ConLecheX86.F2.Flush.Rehash.GenFold2
import ConLecheX86.F2.Flush.Rehash.GenPlace2
import ConLecheX86.Check.Final
import ConLecheX86.Hand.Flush.ZeroSidePWCode
import ConLecheX86.F2.Flush.Rehash.NatLit2
import ConLecheX86.F2.Flush.Rehash.Stage2

open Kraken.X64

open X86WP (XHost)
open X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws IfaceWholeLawsR)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)
open ConLecheX86.F2.Prove.F9.FlushInst (TiledW capViewCM theFlushCM DeclFacts2)
open ConLecheX86.F2.Prove.Cap16.PartStep (ICM)
open ConLecheX86.F2.Prove.Cap16.BvarCM (bvarViewCM)
open ConLecheX86.F2.Flush.Rehash (CapRehashClaim2)
open ConLecheX86.Prove.Cap16 (PromoTopCell)

namespace ConLecheX86.F2.Prove.Cap16

section
variable [XHost] (M : LMap) {L2 : Lim2} (F11 Front : Outer L2) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)
  (DF : DeclFacts2 L2)

/-- **`rvCM`'s `hpt` at this instance**: under the flush's tiling fact the promotion top is at most the store's
top, through the scratch base (`TiledW.pt_sb`, `TiledW.sb_top`). -/
theorem hpt_CM : ∀ (s : St L2) (g : DG (theOuterCM F11 Front M Lw)), (theFlushCM M F11 Front Lw L DF).Tiled s g →
    (ICM M F11 Front Lw L).Inv s g → g.o.2.promoTop.toNat ≤ s.core.store.top := by
  intro s g hT _
  have hT' : TiledW (capViewCM F11 Front M Lw) s g := hT
  exact Nat.le_trans hT'.pt_sb hT'.sb_top

end

end ConLecheX86.F2.Prove.Cap16
