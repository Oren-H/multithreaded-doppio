import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Bridge.CrDoor
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.Supply.BlockWalksText
import ConLecheX86.F2.Compose.Supply.LitFlagsAt
import ConLecheX86.F2.Prove.F9.CrBothText
import ConLecheX86.F2.Prove.Walk.WalksBCode
import ConLecheX86.F2.Prove.Walk.Wrap

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Supply

theorem crDoor_at (ro : Program) [XHost] [HostOf ConLecheX86.Text.Version37.code ro] : ConLecheX86.F2.Compose.Bridge.CrDoor := by
  haveI : ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK := ConLecheX86.F2.Compose.Supply.ZeroWords.zeroOK_of ro
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_G9c1_consts_resolve
  obtain ⟨_, hke⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_G6a1_env_find
  obtain ⟨_, hw⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_walk_wrap
  obtain ⟨_, hb⟩ := ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK.walksB
  obtain ⟨_, _, _, _, _, _, _, _, _, _, p⟩ := ConLecheX86.F2.Prove.Walk.WalksBCode.placed hb
  obtain ⟨h1, h2, h3⟩ := ConLecheX86.F2.Prove.F9.Cr.consts_resolve_ways hk hke p.cr (ConLecheX86.F2.Compose.Supply.LitFlagsAt.lit_stored_at (ro := ro))
    (ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_fn hw) (ConLecheX86.F2.Compose.Supply.ZeroWords.look_at ro) (ConLecheX86.F2.Compose.Supply.ZeroWords.clear_at ro)
    ConLecheX86.F2.Compose.Supply.ZeroWords.leaf_ok
  exact ⟨⟨_, h1⟩, h2, h3⟩

end ConLecheX86.F2.Compose.Supply
