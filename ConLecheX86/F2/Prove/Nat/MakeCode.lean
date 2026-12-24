import ConLecheX86.Prove.Nat.MakeCode
import ConLecheX86.Compose.CutTieC3
import ConLecheX86.F2.Tie
import ConLecheX86.Prove.Nat.MakeCodeText

open Kraken.X64

namespace ConLecheX86.F2.Prove.Nat.Make

theorem text_eq_f2 : ConLecheX86.Text.F2.fn.nat_make = ConLecheX86.Text.Node1.fn.nat_make :=
  ConLecheX86.F2.Tie.Checker5_nat_make_f2.trans ConLecheX86.Compose.CutTieC3.Node1_nat_make_c3

theorem code_eq_text_f2 : ConLecheX86.Prove.Nat.Make.code = ConLecheX86.Text.F2.fn.nat_make :=
  ConLecheX86.Prove.Nat.Make.code_eq_text.trans text_eq_f2.symm

end ConLecheX86.F2.Prove.Nat.Make
