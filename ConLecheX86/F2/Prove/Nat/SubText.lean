import ConLecheX86.F2.Prove.Nat.Sub
import ConLecheX86Text.Version29

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)
open ConLecheX86 ConLecheX86.Limbs ConLecheX86.F2.Pilot
open ConLecheX86.Prove.Nat.Sub (Args Acc natSubC SubResult NOFIT sbb_cf ult_ofNat_ofNat out_take out_drop new_take new_getD new_drop result_nofit result_zero result_strip words_split_top ns_ret)

namespace ConLecheX86.F2.Prove.Nat.Sub

set_option maxRecDepth 1000000 in
/-- The blocks are the text of the file. -/
theorem code_eq_text : code = ConLecheX86.Text.Version29.fn.nat_sub := by rfl

variable [XHost]

theorem nat_sub_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.nat_sub k) : natSubC.Meets 0 (Kraken.Labels.label! "nat_sub") :=
  nat_sub_meets_code (code_eq_text ▸ hk)

end ConLecheX86.F2.Prove.Nat.Sub
