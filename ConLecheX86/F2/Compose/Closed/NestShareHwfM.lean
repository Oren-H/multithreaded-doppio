import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Bridge.WalkFuelKM
import ConLecheX86.F2.Compose.Supply.OldWalks
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Prove.F11.WalkFuelCode
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Compose.Views
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Prove.F11.WalkFuelCodeText
import ConLecheX86.F2.Compose.Supply.ZeroWords
import ConLecheX86.F2.Compose.Supply.ZeroWordsText
import ConLecheX86.F2.Compose.Supply.BlockWalks

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Model (Lim2)

namespace ConLecheX86.F2.Compose.Closed.NestShareHwfM

theorem walkFuelCode_infix :
    ConLecheX86.F2.Prove.F11.WalkFuelCode.codeAll <:+: ConLecheX86.Text.Version37.code :=
  ConLecheX86.F2.Prove.F11.WalkFuelCode.code_eq_text ▸ ConLecheX86.F2.Compose.Placed3.inf3_ib_walk_fuel

theorem walkFuelK_c3M {ro : Program} [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (nd : Nat) (hnd : 96 ≤ nd) :
    (ConLecheX86.F2.Prove.F11.walkFuelK T nd).Meets 0 (Kraken.Labels.label! "ib_walk_fuel") := by
  obtain ⟨_, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) walkFuelCode_infix
  obtain ⟨_, hkw⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap
  haveI : ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK := ConLecheX86.F2.Compose.Supply.ZeroWords.zeroOK_of ro
  exact ConLecheX86.F2.Compose.Bridge.WalkFuelKM.ib_walk_fuel_meetsK_wholeM M L T hV hnd hk
    ConLecheX86.F2.Compose.Supply.ZeroWords.look_ok ConLecheX86.F2.Compose.Supply.ZeroWords.bw_ok
    (ConLecheX86.F2.Compose.Supply.ZeroWords.depthB_ok (ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_f2 hkw))

theorem walkFuelK_tierOfM {ro : Program} [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) :
    (ConLecheX86.F2.Prove.F11.walkFuelK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 1024).Meets 0
      (Kraken.Labels.label! "ib_walk_fuel") :=
  walkFuelK_c3M (ro := ro) M V.WL (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
    (ConLecheX86.F2.Compose.TierM.theTierM_V_wholeR M V.WL) 1024 (by lia)

end ConLecheX86.F2.Compose.Closed.NestShareHwfM
