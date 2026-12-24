import ConLecheX86Text.Version37
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Compose.Bridge.RfvEraseK
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.NestOccC
import ConLecheX86.F2.Prove.F11.RfvC
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.DepthTop
import ConLecheX86.F2.Prove.F11.NestOccTop
import ConLecheX86.F2.Prove.F11.G0.FvarRange
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Compose.Closed.StepRfv
import ConLecheX86.F2.Compose.Supply.StepEdges
import ConLecheX86.F2.Compose.Closed.walk_wrap
import ConLecheX86.F2.Prove.F9.LpsHas
import ConLecheX86.F2.Prove.F11.NestOccGo
import ConLecheX86.F2.Compose.Supply.ZeroWords
import ConLecheX86.F2.Compose.Supply.ZeroWordsText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Closed.G4TPremsC3

theorem nativeNestOcc_c3 {ro : Program}
    (ib_nest_occ_closed : ∀ [XHost] {code ro : Program} [HostOf code ro] [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK],
      ConLecheX86.Text.F2.fn.lps_has <:+: code → ConLecheX86.Text.F2.fn.walk_wrap <:+: code →
      ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.ib_nest_occ k →
        ConLecheX86.F2.Prove.F11.nestOccK.Meets 0 (Kraken.Labels.label! "ib_nest_occ")) :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro],
      ConLecheX86.F2.Prove.F11.nestOccK.Meets 0 (Kraken.Labels.label! "ib_nest_occ") := by
  intro _ _
  obtain ⟨_, h_no⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_nest_occ
  haveI : ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK := ConLecheX86.F2.Compose.Supply.ZeroWords.zeroOK_of ro
  exact ib_nest_occ_closed (code := ConLecheX86.Text.Version37.code) (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3_lps_has ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap h_no

end ConLecheX86.F2.Compose.Closed.G4TPremsC3
