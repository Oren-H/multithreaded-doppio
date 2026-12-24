import ConLecheX86.F2.Compose.Closed.NestCrestK
import ConLecheX86.F2.Compose.Closed.PartSeeds

open Kraken.X64

open X86WP
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Supply.RappCycleClosed

/-- **`h_rapp` paid**: `StmtRappCycleCallees`, closed (no hypothesis). -/
theorem h_rapp_closed : ConLecheX86.F2.Compose.Closed.NestCrestK.StmtRappCycleCallees := by
  unfold ConLecheX86.F2.Compose.Closed.NestCrestK.StmtRappCycleCallees
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ p_app p_lam p_pi p_let p_proj p_sort p_fvar p_lzero p_wrap p_gf i0 st0 _ hdm
  exact ConLecheX86.F2.Compose.Closed.PartSeeds.rapp_cycle_callees p_app p_lam p_pi p_let p_proj p_sort p_fvar
    p_lzero p_wrap p_gf i0 st0 hdm

end ConLecheX86.F2.Compose.Supply.RappCycleClosed
