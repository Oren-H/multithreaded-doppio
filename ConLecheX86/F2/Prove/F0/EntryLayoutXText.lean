import ConLecheX86.F2.Prove.F0.EntryLayoutJoinText
import ConLecheX86.F2.Prove.F0.LayoutJoinMText

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.F0.EntryLayoutX

theorem entry_layout_x_join_meets [XHost] : ConLecheX86.F2.Prove.F0.LayoutJoinM.EntryLayoutJoinMeets := fun hk hk2 hk3 =>
  ConLecheX86.F2.Prove.F0.WkEntry.wk_entry_meets hk3 (entry_layout_x_meets hk2 (ConLecheX86.F2.Prove.F0.LayoutJoin.entry_layout_join_meets hk))

end ConLecheX86.F2.Prove.F0.EntryLayoutX
