import ConLecheX86Text.Version14
import ConLecheX86.Prove.F11.G0.Alloc
import ConLecheX86.Prove.F11.Iota.Contracts
import ConLecheX86.Prove.F11.Iota.Model
import ConLecheX86.Prove.F11.Iota.Code
import ConLecheX86Text.F11IotaRead1
import X86WP.Loop.Tactic
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.Prove.F7.KFacts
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
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Code
import ConLecheX86.F2.Prove.F11.Iota.Code
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.FixMakers2
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MkProjC2
import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Model

namespace ConLecheX86.F2.Compose.Closed.PartCallees
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Closed

open ConLecheX86.Compose (HostOf)

variable [XHost]

theorem ib_alloc_closed_c3 {ro : Program}
    [HostOf ConLecheX86.Text.Version14.code ro] :
    ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc") := by
  obtain ⟨k, hk⟩ := HostOf.placed (ro := ro)
    F2.Compose.Placed3.inf3t_F11G0_1_ib_alloc
  exact ConLecheX86.Prove.F11.G0.Alloc.ib_alloc_meets hk

theorem ib_pi_tele_closed_c3 {ro : Program}
    [HostOf ConLecheX86.Text.Version14.code ro] (T : F2.Prove.F11.TierI)
    (ib_pi_tele_meets : ∀ (T : F2.Prove.F11.TierI) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_iota_rec_of k →
      (F2.Prove.F11.Iota.piTeleC T).Meets 0 (Kraken.Labels.label! "ib_pi_tele")) :
    (F2.Prove.F11.Iota.piTeleC T).Meets 0 (Kraken.Labels.label! "ib_pi_tele") := by
  obtain ⟨k, hk⟩ := HostOf.placed (ro := ro)
    F2.Compose.Placed3.inf3t_F11IotaRead1_ib_iota_rec_of
  exact ib_pi_tele_meets T hk

end ConLecheX86.F2.Compose.Closed.PartCallees
