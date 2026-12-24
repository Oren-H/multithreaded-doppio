import ConLecheX86Text.Version26
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Closed.ib_alloc
import ConLecheX86.F2.Prove.F11.Leaf.WhnfTele
import ConLecheX86.F2.Prove.F11.Leaf.WhnfTeleText

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser

namespace ConLecheX86.F2.Compose.Closed

theorem ib_whnf_tele_closed [XHost] {code ro : Program} [ConLecheX86.Compose.HostOf code ro]
    (P_ib_alloc : ConLecheX86.Text.F2.fn.ib_alloc <:+: code) (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version26.fn.ib_whnf_tele k) (c nd : Nat) (hnd : 48 + c ≤ nd)
    (hwh : (ConLecheX86.F2.Prove.F7.whnfC T.V T.K ConLecheX86.Model.knotFuel).Meets 0
      (Kraken.Labels.label! "whnf"))
    (hfv : (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK T c).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hi1 : (ConLecheX86.F2.Prove.F11.Leaf.inst1IK T c).Meets 0 (Kraken.Labels.label! "inst1_m")) :
    (ConLecheX86.F2.Prove.F11.Leaf.whnfTeleK T nd).Meets 0 (Kraken.Labels.label! "ib_whnf_tele") := by
  obtain ⟨_, h_al⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_ib_alloc
  exact ConLecheX86.F2.Prove.F11.Leaf.WhnfTele.ib_whnf_tele_meets T hk c nd hnd
    (ConLecheX86.F2.Compose.Closed.ib_alloc_closed h_al) hwh hfv hi1

end ConLecheX86.F2.Compose.Closed
