namespace ConLecheX86.Hand.Prove.F0.CellsLayout

/-- WSC's place past `W'` (36 MiB). -/
def W_WSC : Nat := 37748736

/-- WSC's bytes. -/
def C_WSC_BYTES : Nat := 16777216

/-- LLQ's place past `W'` (496 MiB). -/
def W_LLQ : Nat := 520093696

/-- LLQ's bytes. -/
def C_LLQ_BYTES : Nat := 16777216

/-- The counts' table's place past `W'`, the same in both maps: how often a constant's value was entered as the file has
it. Zero at the entry; no flush zeroes it. The row is `W_LVCNT`. -/
def W_LVCNT : Nat := 2785280

/-- The counts' table's bytes. -/
def C_LVCNT_BYTES : Nat := 65536

/-- The counts' table's 64-bit words (one per place). -/
def LVCNT_WORDS : Nat := 8192

/-- WSC's 64-bit words. -/
def WSC_WORDS : Nat := 2 ^ 21

/-- LLQ's 64-bit words (four per slot). -/
def LLQ_WORDS : Nat := 2 ^ 21

/-- The end of the higher table past `W'` (512 MiB). -/
def CELLS_END : Nat := W_LLQ + C_LLQ_BYTES

theorem wsc_bytes : C_WSC_BYTES = 8 * WSC_WORDS := by decide

theorem llq_bytes : C_LLQ_BYTES = 8 * LLQ_WORDS := by decide

theorem lvcnt_bytes : C_LVCNT_BYTES = 8 * LVCNT_WORDS := by decide

end ConLecheX86.Hand.Prove.F0.CellsLayout
