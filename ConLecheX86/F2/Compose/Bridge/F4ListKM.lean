import ConLecheX86.Hand.Prove.Lvl.LlqT
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.Lvl.EquivC
import ConLecheX86.F2.Prove.Lvl.EquivN
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Compose.Bridge.MakerKM
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Compose.Bridge.LvlM
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.Hand.F2.Compose.TierF11MR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.View (WholeLaws wholeKView)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full)
open ConLecheX86.F2.Prove.Lvl.EquivN (equivListNC)
open ConLecheX86.F2.Prove.Lvl.Equiv (equivListK)
open ConLecheX86.Prove.F7 (fuelTop)

namespace ConLecheX86.F2.Compose.Bridge.F4ListKM

variable [XHost]

theorem lvlEqListK_of_nativeM
    (hbr : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) {nd d : Nat} {e : Int64}, 96 ≤ nd →
      (equivListK T.V fuelTop).Meets d e → (ConLecheX86.F2.Prove.F11.lvlEqListK T nd).Meets d e)
    (M : LMap) {L2 : Lim2} (L : WholeLaws L2)
    (hnp : ∀ vi0 : StoreTImg, (equivListNC (ConLecheX86.Hand.Prove.Lvl.LlqT.llqT (ConLecheX86.F2.Compose.Bridge.wTg vi0))).Meets 0
      (Kraken.Labels.label! "lvl_equiv_list"))
    (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {nd : Nat} (hnd : 96 ≤ nd) :
    (ConLecheX86.F2.Prove.F11.lvlEqListK T nd).Meets 0 (Kraken.Labels.label! "lvl_equiv_list") :=
  hbr T hnd (by rw [hV]; exact ConLecheX86.F2.Compose.Bridge.LvlM.lvl_equiv_list_meetsK_closedM M L hnp fuelTop)

end ConLecheX86.F2.Compose.Bridge.F4ListKM
