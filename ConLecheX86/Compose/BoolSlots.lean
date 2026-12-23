import ConLecheX86.Prove.View.HFacts

open Kraken.X64

open ConLecheX86.Prove.F9.Pin (gH)

namespace ConLecheX86.Compose.BoolSlots

/-- **Slot 67 of the pinned table is `const Bool.true []`.** -/
theorem gH_boolTrue : gH 67 = some (.e (.const ConLeche.boolTrueName [])) := by decide +kernel

/-- **Slot 68 of the pinned table is `const Bool.false []`.** -/
theorem gH_boolFalse : gH 68 = some (.e (.const ConLeche.boolFalseName [])) := by decide +kernel

end ConLecheX86.Compose.BoolSlots
