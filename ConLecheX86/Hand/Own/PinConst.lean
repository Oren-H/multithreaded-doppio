module

public import ConLecheX86.Hand.Own.Weak

open Kraken.X64

@[expose] public section

namespace ConLecheX86.Hand.Own.PinConst

/-- The number of the text's pin bytes: the value of the word at `pn_data__len`. -/
def pnLen : Nat := 4413142

/-- The address of the word that holds the number of the text's pin bytes (the label `pn_data__len`). -/
abbrev pnLenA [Kraken.Labels] : BitVec 64 := (Kraken.Labels.label! "pn_data__len").toBitVec

theorem pnLen_lt : pnLen < 2 ^ 64 := by decide

end ConLecheX86.Hand.Own.PinConst
