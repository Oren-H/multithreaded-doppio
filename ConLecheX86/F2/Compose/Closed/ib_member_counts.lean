import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F11.Blk.MemberCounts
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsText

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed

variable [XHost]

theorem ib_member_counts_closed (σ : Type) [ConLecheX86.Model.Ind.IndCtx σ] {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_member_counts k) :
    (ConLecheX86.F2.Prove.F11.Blk.memberCountsC σ).Meets 0 (Kraken.Labels.label! "ib_member_counts") := by
  exact ConLecheX86.F2.Prove.F11.Blk.ib_member_counts_meets (σ := σ) hk

end ConLecheX86.F2.Compose.Closed
