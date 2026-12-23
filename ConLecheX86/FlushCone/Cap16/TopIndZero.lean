import ConLecheX86.FlushCone.Cap16.TopIndProj

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Cap16.TopInd

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.Top

/-- A strictly increasing list names each value at one index only. -/
theorem idx_unique {l : List Nat} (hm : l.Pairwise (· < ·)) {a b v : Nat} (ha : l[a]? = some v)
    (hb : l[b]? = some v) : a = b := by
  obtain ⟨ha1, ha2⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hb1, hb2⟩ := List.getElem?_eq_some_iff.mp hb
  have hp := List.pairwise_iff_getElem.mp hm
  rcases Nat.lt_trichotomy a b with h | h | h
  · have := hp a b ha1 hb1 h; omega
  · exact h
  · have := hp b a hb1 ha1 h; omega

variable [X86WP.XHost]

end ConLecheX86.Prove.Cap16.TopInd
