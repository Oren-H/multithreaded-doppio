import ConLecheX86Text.Version26
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Closed.ib_alloc
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.DreadCallees
import ConLecheX86.F2.Prove.F11.DreadSpec

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed

theorem ib_class_read_minor_closed [XHost] {code ro : Program} [ConLecheX86.Compose.HostOf code ro]
    (minor_meets : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) [XHost] {k : Nat},
      XInfixAt ConLecheX86.Text.Version26.fn.ib_class_read_minor k → ∀ {no nd : Nat}, no + 96 ≤ nd →
      (ConLecheX86.F2.Prove.F11.Dread.openPisC T no).Meets 0 (Kraken.Labels.label! "ib_open_pis") →
      ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc") →
      (ConLecheX86.F2.Prove.F11.Dread.minorC T nd).Meets 0 (Kraken.Labels.label! "ib_class_read_minor"))
    (P_ib_alloc : ConLecheX86.Text.F2.fn.ib_alloc <:+: code)
    (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version26.fn.ib_class_read_minor k) {no nd : Nat}
    (hnd : no + 96 ≤ nd)
    (hop : (ConLecheX86.F2.Prove.F11.Dread.openPisC T no).Meets 0
      (Kraken.Labels.label! "ib_open_pis")) :
    (ConLecheX86.F2.Prove.F11.Dread.minorC T nd).Meets 0
      (Kraken.Labels.label! "ib_class_read_minor") := by
  obtain ⟨_, h_ib_alloc⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_ib_alloc
  exact minor_meets T hk hnd hop (ib_alloc_closed h_ib_alloc)

end ConLecheX86.F2.Compose.Closed
