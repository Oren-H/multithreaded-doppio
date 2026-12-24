import ConLecheX86.F2.Prove.Nat.Mul
import ConLecheX86.F2.Prove.Nat.MulCodeText

open Kraken.X64

open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.Nat.Mul

open ConLecheX86.Prove.Nat
open ConLecheX86.Prove.Nat.Mul (colLoop rowLoop colStep outW carry outW_succ carry_succ colLoop_length rowLoop_length ClearRegs ColRegs ClearAcc ColAcc result_top result_dec result_nofit result_zero mul_ret words_cell words_cell_set wordsRO_cell0 getD_append_left rep_take rep_getD rep_drop_succ rep_drop ult_ofNat addr_of_eq)
variable [XHost]

theorem nat_mul_meets_text {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.nat_mul k) :
    natMulC.Meets 8 (Kraken.Labels.label! "nat_mul") :=
  nat_mul_meets_code (code_eq_text ▸ hk)

end ConLecheX86.F2.Prove.Nat.Mul
