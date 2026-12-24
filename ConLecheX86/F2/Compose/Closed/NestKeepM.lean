import ConLecheX86Text.Version30
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.Closed.PartC3
import ConLecheX86.F2.Compose.Bridge.DeclHDM
import ConLecheX86.F2.Compose.Bridge.FreshT
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Compose.Bridge.NestOccKM
import ConLecheX86.F2.Compose.Bridge.LvlEquivK
import ConLecheX86.F2.Compose.BridgeF4
import ConLecheX86.F2.Compose.Supply.StepWalk
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.EquivC
import ConLecheX86.F2.Prove.Walk.Inst1M
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.NestOccC
import ConLecheX86.F2.Prove.F11.InstPisWithEnv
import ConLecheX86.F2.Prove.F11.G0.Strip
import ConLecheX86.F2.Prove.F11.G0.PiBinders
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.GrowGroupKC
import ConLecheX86.F2.Prove.F11.Nest.InstTypeK
import ConLecheX86.F2.Prove.F11.Nest.Code.IbNestInstType
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Prove.F11.InstPisWithEnvText
import ConLecheX86.F2.Prove.F11.G0.PiBindersText
import ConLecheX86.F2.Prove.F11.Nest.Code.IbNestInstTypeText
import ConLecheX86.F2.Prove.F11.G0.StripText
import ConLecheX86.F2.Compose.Supply.PartWalkText
import ConLecheX86.F2.Compose.Supply.ZeroWordsText
import ConLecheX86.F2.Prove.Env.EnvFindText

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Prove.Store
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Closed.NestKeepM

theorem lvlEquivK_c3_tierM [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (Lw : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw) {nd : Nat} (hnd : 48 ≤ nd)
    (hLE : (ConLecheX86.F2.Prove.F7.lvlEquivC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw)
      ConLecheX86.Prove.F7.fuelTop).Meets 0 (Kraken.Labels.label! "lvl_equiv")) :
    (ConLecheX86.F2.Prove.F11.lvlEquivK T nd).Meets 0 (Kraken.Labels.label! "lvl_equiv") := by
  have he : (ConLecheX86.F2.Prove.Lvl.Equiv.equivK T.V ConLecheX86.Prove.F7.fuelTop).Meets 0
      (Kraken.Labels.label! "lvl_equiv") := by
    rw [hV]
    exact ConLecheX86.F2.Compose.Bridge.equivK_of_lvlEquivC hLE
  exact ConLecheX86.F2.Compose.Bridge.lvlEquivK_of_equivK T hnd he

end ConLecheX86.F2.Compose.Closed.NestKeepM
