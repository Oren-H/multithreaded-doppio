import ConLecheX86.F2.Model.Layout

namespace ConLecheX86.F2.Prove.F10.FrMainLayout

open ConLecheX86.F2.Model.Layout

/-- Directive 21's address: the flag byte of a name node at unit `h` is byte 0 of unit `h + 5`, the flag number
its low five bits, and the name node has 6 units. -/
theorem flag_byte :
    NF_OFF = 20 ∧ NF_OFF % 4 = 0 ∧ NF_OFF / 4 = 5 ∧ NF_OFF / 4 < NW_NAME ∧ NW_NAME = 6 ∧ NF_NUM_MASK = 31 := by
  decide

end ConLecheX86.F2.Prove.F10.FrMainLayout
