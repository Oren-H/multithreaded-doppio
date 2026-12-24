import ConLecheX86.Prove.F11.OutAll
import ConLecheX86.Prove.F11.RecKExp
import ConLecheX86.Compose.CutTieC3
import ConLecheX86.F2.Tie
import ConLecheX86.Prove.F11.OutAllText
import ConLecheX86.Prove.F11.RecKExpText

open Kraken.X64

namespace ConLecheX86.F2.Prove.F11.Carried12

open X86WP X86WP.Mech

variable [XHost]

theorem ib_rule_out_all_meets_f2 (V : ConLecheX86.Prove.F11.OutAll.OutV) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_rule_out_all k)
    (ha : ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")) :
    (ConLecheX86.Prove.F11.OutAll.roC V).Meets 0 (Kraken.Labels.label! "ib_rule_out_all") := by
  rw [ConLecheX86.F2.Tie.Checker5_ib_rule_out_all_f2,
    ConLecheX86.Compose.CutTieC3.F11G4_1_ib_rule_out_all_c3] at hk
  exact ConLecheX86.Prove.F11.OutAll.ib_rule_out_all_meets V hk ha

theorem ib_block_nested_bit_meets_f2 {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_rec_k_expected k) :
    ConLecheX86.Prove.F11.RecK.nbC.Meets 0 (Kraken.Labels.label! "ib_block_nested_bit") := by
  rw [ConLecheX86.F2.Tie.Checker5_ib_rec_k_expected_f2,
    ConLecheX86.Compose.CutTieC3.F11G4_1_ib_rec_k_expected_c3] at hk
  exact ConLecheX86.Prove.F11.RecK.ib_block_nested_bit_meets hk

end ConLecheX86.F2.Prove.F11.Carried12
