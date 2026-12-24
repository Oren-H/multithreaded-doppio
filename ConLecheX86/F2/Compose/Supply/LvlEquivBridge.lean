import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Bridge.KnotArmsPcM
import ConLecheX86.F2.Compose.Bridge.LvlEquivK
import ConLecheX86.F2.Compose.Bridge.LvlM
import ConLecheX86.F2.Compose.Values.F9PinsGeoMClosed
import ConLecheX86.F2.Compose.Supply.ArmsAtMap
import ConLecheX86.F2.Compose.Supply.RestIMcB
import ConLecheX86.F2.Compose.Closed.HkindIMc
import ConLecheX86.Hand.F2.Compose.ViewsR
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq

open Kraken.X64

set_option autoImplicit false

open X86WP (XHost)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose.ValueM (MapAt viewsAt)
open ConLecheX86.F2.Compose.Supply.ArmsAtMap (armsAt)
open ConLecheX86.F2.Compose.Closed.HkindIMc (RO)

namespace ConLecheX86.F2.Compose.Supply.LvlEquivBridge

theorem lvlEquiv_bridge_at_map :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code RO], ∀ (P : MapAt) (n : Nat),
      (∀ vi0 : ConLecheX86.Prove.Store.StoreTImg,
        (ConLecheX86.F2.Prove.Lvl.EquivN.equivNC (ConLecheX86.Hand.Prove.Lvl.LlqT.llqT (ConLecheX86.F2.Compose.Bridge.wTg vi0))).Meets 0
          (Kraken.Labels.label! "lvl_equiv")) →
      (ConLecheX86.F2.Prove.F9.Arms.lvlEquivCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "lvl_equiv") := by
  intro _ _ P n hnp
  have hO : ConLecheX86.F2.Compose.Bridge.KnotArms.OuterKeepCore (viewsAt P.M P.Lw P.is n).O :=
    ConLecheX86.F2.Compose.Values.F9PinsGeoMClosed.keep_viewsAt P.M P.is n
  have hA : (ConLecheX86.F2.Prove.F7.lvlEquivC
      (ConLecheX86.F2.Prove.View.WholeM.wholeKView P.M (viewsAt P.M P.Lw P.is n).WL)
      ConLecheX86.Prove.F7.fuelTop).Meets 0 (Kraken.Labels.label! "lvl_equiv") :=
    ConLecheX86.F2.Compose.Bridge.LvlM.lvl_equiv_meetsK_closedM P.M (viewsAt P.M P.Lw P.is n).WL hnp
      ConLecheX86.Prove.F7.fuelTop
  have hK : (ConLecheX86.F2.Prove.Lvl.Equiv.equivK
      (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV P.M (viewsAt P.M P.Lw P.is n).WL)
      ConLecheX86.Prove.F7.fuelTop).Meets 0 (Kraken.Labels.label! "lvl_equiv") := by
    have e := ConLecheX86.F2.Compose.Bridge.equivK_of_lvlEquivC hA
    exact e
  exact ConLecheX86.F2.Compose.Bridge.KnotArmsPcM.lvlEquiv_bridge_at P.M (viewsAt P.M P.Lw P.is n).O
    (viewsAt P.M P.Lw P.is n).LR (viewsAt P.M P.Lw P.is n).WL hO hK

end ConLecheX86.F2.Compose.Supply.LvlEquivBridge
