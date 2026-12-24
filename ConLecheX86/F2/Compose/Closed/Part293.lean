import ConLecheX86.F2.Compose.Supply.OldWalks
import ConLecheX86.F2.Compose.Supply.BlockWalks
import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.F9.LpsHas
import ConLecheX86.F2.Prove.F11.NestOccGo
import ConLecheX86.F2.Prove.F11.NestOccTop
import ConLecheX86.F2.Prove.F11.NestOccTopText
import ConLecheX86.F2.Prove.F11.NestOccGoText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed.Part293

theorem ib_nest_occ_closed [XHost] {code ro : Program} [ConLecheX86.Compose.HostOf code ro] [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK]
    (P_lps_has : ConLecheX86.Text.F2.fn.lps_has <:+: code)
    (P_walk_wrap : ConLecheX86.Text.F2.fn.walk_wrap <:+: code) :
    ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.ib_nest_occ k →
      ConLecheX86.F2.Prove.F11.nestOccK.Meets 0 (Kraken.Labels.label! "ib_nest_occ") := by
  obtain ⟨_, h_lps_has⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_lps_has
  obtain ⟨_, h_walk_wrap⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_walk_wrap
  exact fun hk => ConLecheX86.F2.Prove.F11.ib_nest_occ_meets hk ConLecheX86.F2.Compose.Supply.ZeroWords.look_ok.2
    (ConLecheX86.F2.Prove.F11.ib_nest_occ_go_met hk
      (ConLecheX86.F2.Prove.F9.LpsHas.lps_has_meets_f2 h_lps_has) ConLecheX86.F2.Compose.Supply.ZeroWords.look_ok (2 ^ 32))
    ConLecheX86.F2.Compose.Supply.ZeroWords.bw_ok (ConLecheX86.F2.Compose.Supply.ZeroWords.nestOccB_ok (ConLecheX86.F2.Prove.F9.LpsHas.lps_has_meets_f2 h_lps_has) (ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_f2 h_walk_wrap))

end ConLecheX86.F2.Compose.Closed.Part293
