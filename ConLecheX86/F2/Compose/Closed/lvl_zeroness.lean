import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.Lvl.ZeronessMeets
import ConLecheX86.F2.Prove.Lvl.ZeronessMeetsText

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed

theorem lvl_zeroness_closed [XHost] {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.lvl_zeroness k) :
    ConLecheX86.F2.Prove.Lvl.Zeroness.zC.Meets 0 (Kraken.Labels.label! "lvl_zeroness") :=
  ConLecheX86.F2.Prove.Lvl.Zeroness.lvl_zeroness_meets hk

end ConLecheX86.F2.Compose.Closed
