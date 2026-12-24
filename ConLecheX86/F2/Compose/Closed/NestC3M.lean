import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.TierF11
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.Bridge.PartMakerLeafM
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.Hand.F2.Compose.TierF11R
import ConLecheX86.F2.Prove.Lvl.LeqFn
import ConLecheX86.F2.Prove.Lvl.LeqTop
import ConLecheX86.F2.Prove.Lvl.LeqRest1A
import ConLecheX86.F2.Prove.Lvl.LeqRest1B
import ConLecheX86.F2.Prove.Lvl.LeqRest2
import ConLecheX86.F2.Prove.Lvl.LeqImax2
import ConLecheX86.F2.Prove.Lvl.LeqImax3
import ConLecheX86.F2.Prove.Lvl.Split
import ConLecheX86.F2.Prove.Lvl.FlatMeets
import ConLecheX86.F2.Prove.Lvl.Nf.Top
import ConLecheX86.Check.Final
import ConLecheX86.Compose.Placed3.Base
import ConLecheX86.F2.Prove.Store.MkPiBehind
import ConLecheX86.F2.Prove.Store.MkPiTags
import ConLecheX86.F2.Prove.Store.MkPiNew
import ConLecheX86.F2.Prove.Store.MkPiTable
import ConLecheX86.F2.Prove.Store.GenFixCuts2
import ConLecheX86.F2.Prove.Store.MkFVarFix2
import ConLecheX86.F2.Prove.Store.MkConstFix2
import ConLecheX86.F2.Prove.Store.GenMkLit2
import ConLecheX86.F2.Prove.Store.MkLSucc2
import ConLecheX86.F2.Prove.Store.MkLMax2
import ConLecheX86.F2.Prove.Store.MkLIMax2
import ConLecheX86.F2.Prove.Store.MkLParam2
import ConLecheX86.F2.Prove.Store.MkNStr2
import ConLecheX86.F2.Prove.Store.MkNNum2
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Prove.Store.MkLam
import ConLecheX86.F2.Prove.Store.MkLetBehind2
import ConLecheX86.F2.Prove.Store.MkLetTable2
import ConLecheX86.F2.Prove.Store.MkLetNode2
import ConLecheX86.F2.Prove.Store.MkProj2

open Kraken.X64

namespace ConLecheX86.F2.Compose.Closed.NestC3M

open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.View (WholeLaws)
open ConLecheX86.F2.Prove.F11 (TierI)

theorem mkPiK_G4M [XHost] {L2 : ConLecheX86.Model.Lim2} (M : LMap) (L : WholeLaws L2) (T : TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {entry : Int64}
    (h : ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 entry) (nd : Nat) :
    (ConLecheX86.F2.Prove.F11.G4.mkPiK T nd).Meets 0 entry :=
  ConLecheX86.F2.Compose.Bridge.LeafMakersA.MLM.leafMkPiK_of_mkPiCM M L T hV h nd

end ConLecheX86.F2.Compose.Closed.NestC3M
