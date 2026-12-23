import ConLecheX86.F2.Prove.F11.MentionsAny
import ConLecheX86.F2.Prove.F11.MentionsAnyCode
import ConLecheX86.F2.Prove.F11.MentionsGo
import ConLecheX86.Prove.F9.LpsHas
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.Compose.Views
import ConLecheX86.Prove.F9.ArmsIface
import ConLecheX86.Compose.TierF11
import ConLecheX86.Prove.F11.Iota.FlagsAtForms
import ConLecheX86.Prove.F11.Iota.ParamsOkIForm
import AsmRead
import ConLecheX86.Prove.F11.NestOccForms
import ConLecheX86.Prove.F11.RfvC
import Kraken.X64.Parser
import X86WP.Core
import X86WP.Loop.Tactic
import X86WP.Mech.Conseq
import ConLecheX86.Prove.F11.RfvGoCuts
import ConLecheX86.Prove.Walk.LiftModel
import ConLecheX86.Prove.F11.RfvGoArm
import ConLecheX86.Prove.F11.RfvGoArm2
import ConLecheX86.Prove.F11.HoleM
import ConLecheX86.Prove.F11.RappC
import ConLecheX86.Prove.F11.RappsCode
import ConLecheX86.Prove.F11.RappGoREntry
import ConLecheX86.Prove.F11.PhCsM
import ConLecheX86.Prove.F11.DepthC
import ConLecheX86Text.F11Nest1
import ConLecheX86Text.F11G0_1
import ConLecheX86.Compose.Bridge.RfvK
import ConLecheX86.Prove.F11.Iota.ParamsOkCode
import ConLecheX86.Prove.F11.Iota.Contracts
import ConLecheX86.Prove.F11.Iota.Model
import ConLecheX86.Prove.F11.Iota.Code
import ConLecheX86Text.F11IotaRead1
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F11.MentionsAny
import ConLecheX86.Prove.F11.NestN.Uniform
import ConLecheX86.Prove.F11.NestN.UniformK
import ConLecheX86.Prove.F11.NestN.Forms
import ConLecheX86.Prove.F11.Nest.EForm
import ConLecheX86.Prove.F11.Drv.CheckBlockPassR4
import ConLecheX86.Prove.F11.Drv.CheckBlockPassR5
import ConLecheX86.Prove.F11.Drv.CheckBlockPassR6
import ConLecheX86.Prove.F11.Drv.CheckBlockPassR7
import ConLecheX86.Prove.F11.Drv.CheckBlockPass
import ConLecheX86.Prove.F11.Drv.CheckBlockPassR10
import ConLecheX86.Prove.F11.NestN.Seeds
import ConLecheX86.Prove.F11.Nest.FrameSortsLoop

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Supply.PartF11

theorem mentions_any_field [XHost] {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_mentions_any k)
    (hlh : ConLecheX86.Prove.F9.LpsHas.lpsHasC.Meets 0 (Kraken.Labels.label! "lps_has"))
    (hwrap : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    (ConLecheX86.F2.Prove.F11.MentionsGo.mentAnyC).Meets 0
      (Kraken.Labels.label! "ib_mentions_any") :=
  ConLecheX86.F2.Prove.F11.MentionsAny.mentAny_meets
    (ConLecheX86.F2.Prove.F11.MentionsAnyCode.code_eq_text ▸ hk) hlh hwrap

end ConLecheX86.F2.Compose.Supply.PartF11
