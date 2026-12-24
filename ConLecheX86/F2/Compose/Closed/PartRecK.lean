import ConLecheX86Text.Version29
import ConLecheX86.Compose.Supply.FlagsTie
import ConLecheX86.Prove.F11.RecKExp
import ConLecheX86.Prove.F11.Iota.LeavesC
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.CutTieC3
import ConLecheX86.F2.Compose.CutTieC3C2
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.Drv.BlockFlagsSpec
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.RecKExpText

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Model

namespace ConLecheX86.F2.Compose.Closed.PartRecK
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Closed

open ConLecheX86.Compose (HostOf)

variable [XHost]

theorem ib_rec_k_expected_closed_c3 {ro : Program}
    [HostOf ConLecheX86.Text.Version29.code ro] :
    (ConLecheX86.Prove.F11.RecK.rkC ConLecheX86.Prove.F11.shapeV).Meets 0
      (Kraken.Labels.label! "ib_rec_k_expected") := by
  obtain ⟨kf, hkf⟩ := HostOf.placed (ro := ro)
    (F2.Compose.Placed3.inf3t_F11G2_1_ib_flags_at)
  obtain ⟨k, hk⟩ := HostOf.placed (ro := ro)
    (F2.Compose.Placed3.inf3t_F11G4_1_ib_rec_k_expected)
  exact ConLecheX86.Prove.F11.RecK.ib_rec_k_expected_meets hk ConLecheX86.Prove.F11.shapeV
    (ConLecheX86.Compose.Supply.Part229.flags_at_kc_of_field hkf)

end ConLecheX86.F2.Compose.Closed.PartRecK
