import ConLecheX86Text.Version26
import ConLecheX86.F2.Compose.Closed.BlockReadsC3
import ConLecheX86.F2.Prove.F11.Iota.BlockReads
import ConLecheX86.F2.Prove.F11.Iota.BlockReadsText

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed.BlockReadsC3

theorem ib_block_reads_c3_closed [XHost]
    {ro : _root_.Kraken.X64.Program} [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ro]
    (T : ConLecheX86.F2.Prove.F11.TierI)
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) (hnd : 144 ≤ nd)
    (hov : ConLecheX86.F2.Prove.F11.Iota.OvlRead T (ConLecheX86.F2.Prove.F11.Iota.crecV T L))
    (hio : (ConLecheX86.F2.Prove.F11.Iota.iotaRecOfC T L 64).Meets 0 (Kraken.Labels.label! "ib_iota_rec_of"))
    (hrr : (ConLecheX86.F2.Prove.F11.Iota.ruleReadsC T L 304).Meets 0 (Kraken.Labels.label! "ib_rule_reads")) :
    (ConLecheX86.F2.Prove.F11.Iota.blockReadsC T (ConLecheX86.F2.Prove.F11.Iota.crecV T L) (240 + nd)).Meets 0
      (Kraken.Labels.label! "ib_block_reads") :=
  ib_block_reads_c3_gen (ro := ro) T
    (ConLecheX86.F2.Prove.F11.Iota.BlockReads.ib_block_reads_meets T) L nd hnd hov hio hrr

end ConLecheX86.F2.Compose.Closed.BlockReadsC3
