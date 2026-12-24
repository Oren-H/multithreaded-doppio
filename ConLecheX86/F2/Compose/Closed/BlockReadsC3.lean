import ConLecheX86Text.Version26
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed.BlockReadsC3

open ConLecheX86.Compose (HostOf)

theorem ib_block_reads_c3_gen [XHost]
    {ro : _root_.Kraken.X64.Program} [HostOf ConLecheX86.Text.Version26.code ro]
    (T : ConLecheX86.F2.Prove.F11.TierI)
    (hbr : ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_block_reads k → ∀ (nd nd1 nd2 : Nat),
      80 + nd1 ≤ nd → 80 + nd2 ≤ nd →
      ConLecheX86.F2.Prove.F11.Iota.OvlRead T (ConLecheX86.F2.Prove.F11.Iota.crecV T L) →
      (ConLecheX86.F2.Prove.F11.Iota.iotaRecOfC T L nd1).Meets 0 (Kraken.Labels.label! "ib_iota_rec_of") →
      (ConLecheX86.F2.Prove.F11.Iota.ruleReadsC T L nd2).Meets 0 (Kraken.Labels.label! "ib_rule_reads") →
      (ConLecheX86.F2.Prove.F11.Iota.blockReadsC T (ConLecheX86.F2.Prove.F11.Iota.crecV T L) nd).Meets 0
        (Kraken.Labels.label! "ib_block_reads"))
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) (hnd : 144 ≤ nd)
    (hov : ConLecheX86.F2.Prove.F11.Iota.OvlRead T (ConLecheX86.F2.Prove.F11.Iota.crecV T L))
    (hio : (ConLecheX86.F2.Prove.F11.Iota.iotaRecOfC T L 64).Meets 0 (Kraken.Labels.label! "ib_iota_rec_of"))
    (hrr : (ConLecheX86.F2.Prove.F11.Iota.ruleReadsC T L 304).Meets 0 (Kraken.Labels.label! "ib_rule_reads")) :
    (ConLecheX86.F2.Prove.F11.Iota.blockReadsC T (ConLecheX86.F2.Prove.F11.Iota.crecV T L) (240 + nd)).Meets 0
      (Kraken.Labels.label! "ib_block_reads") := by
  obtain ⟨k, hk⟩ := HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3_ib_block_reads
  exact hbr L hk (240 + nd) 64 304 (by omega) (by omega) hov hio hrr

end ConLecheX86.F2.Compose.Closed.BlockReadsC3
