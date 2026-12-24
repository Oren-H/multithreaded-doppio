import ConLecheX86Text.Version30
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Closed.NestC3PlacedM
import ConLecheX86.F2.Compose.Closed.Part261
import ConLecheX86.F2.Prove.F11.NestState.AcceptKeep
import ConLecheX86.F2.Prove.F11.NestState.AcceptKeepText

open Kraken.X64

set_option autoImplicit false

open X86WP (XHost XInfixAt)
open Kraken.X64.Parser

namespace ConLecheX86.F2.Compose.Closed.NestC3PlacedMClosed

theorem callees_closed : ConLecheX86.F2.Compose.Closed.NestC3PlacedM.Callees where
  structUsedLater := fun {ro} _ _ σ _ =>
    ConLecheX86.F2.Compose.Closed.Part261.ib_struct_used_later_closed_c3 (ro := ro) σ
  acceptKeep := fun T _k hk hki hia =>
    ConLecheX86.F2.Prove.F11.NestSt.Accept.ib_nest_accept_group_meets_keep T hk hki hia

end ConLecheX86.F2.Compose.Closed.NestC3PlacedMClosed
