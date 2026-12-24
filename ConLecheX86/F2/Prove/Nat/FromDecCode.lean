import ConLecheX86.Prove.Nat.FromDecCode
import ConLecheX86.Compose.CutTieC3
import ConLecheX86.F2.Tie
import ConLecheX86.Prove.Nat.FromDecCodeText

open Kraken.X64

namespace ConLecheX86.F2.Prove.Nat.FromDec

theorem text_eq_f2 : ConLecheX86.Text.F2.fn.nat_from_dec = ConLecheX86.Text.Node1.fn.nat_from_dec :=
  ConLecheX86.F2.Tie.Checker5_nat_from_dec_f2.trans ConLecheX86.Compose.CutTieC3.Node1_nat_from_dec_c3

theorem code_eq_text_f2 : ConLecheX86.Prove.Nat.FromDec.code = ConLecheX86.Text.F2.fn.nat_from_dec :=
  ConLecheX86.Prove.Nat.FromDec.code_eq_text.trans text_eq_f2.symm

end ConLecheX86.F2.Prove.Nat.FromDec
