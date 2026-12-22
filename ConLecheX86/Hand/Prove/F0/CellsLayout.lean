namespace ConLecheX86.Hand.Prove.F0.CellsLayout

/-- WSC's place past `W'` (36 MiB). -/
def W_WSC : Nat := 37748736

/-- WSC's bytes. -/
def C_WSC_BYTES : Nat := 16777216

/-- LLQ's place past `W'` (496 MiB). -/
def W_LLQ : Nat := 520093696

/-- LLQ's bytes. -/
def C_LLQ_BYTES : Nat := 16777216

/-- WSC's 64-bit words. -/
def WSC_WORDS : Nat := 2 ^ 21

/-- LLQ's 64-bit words (four per slot). -/
def LLQ_WORDS : Nat := 2 ^ 21

/-- The end of the higher table past `W'` (512 MiB). -/
def CELLS_END : Nat := W_LLQ + C_LLQ_BYTES

theorem wsc_bytes : C_WSC_BYTES = 8 * WSC_WORDS := by decide

theorem llq_bytes : C_LLQ_BYTES = 8 * LLQ_WORDS := by decide

end ConLecheX86.Hand.Prove.F0.CellsLayout
