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

/-- The masks' table's place past `W'`, the same in both maps, behind the counts' table: for a projection's head, which arguments its
field reads. Zero at the entry, zeroed at every flush. The row is `W_FMASK`. -/
def W_FMASK : Nat := 2850816

/-- The masks' table's bytes. -/
def C_FMASK_BYTES : Nat := 262144

/-- The masks' table's 64-bit words (one per place). -/
def FMASK_WORDS : Nat := 32768

def W_CTX_SER : Nat := 54525952

/-- The place past `W'`, the same in both maps, of the table of the heads that come back (55 MiB), right behind the kept answers about recursors. Zero at the entry, zeroed
at every flush with them. -/
def W_HOT : Nat := 57671680

/-- Its bytes: 4,096 places of 8 bytes. -/
def C_HOT_BYTES : Nat := 32768

/-- Its 64-bit words. -/
def HOT_WORDS : Nat := 4096

/-- The place past `W'`, the same in both maps, of the list of the level name questions that are asked later: its head, the count and the account, 64 bytes on a page that
the reader touches in any case. Zero at the entry; the count says how far the list is written, so no flush zeroes it. -/
def W_LATER : Nat := 58265664

def C_LATER_BYTES : Nat := 8843200

/-- The bytes of the numbers, of the tables behind them and of the list that ends the area. -/
def C_PLACES_BYTES : Nat := 12582912

/-- WSC's 64-bit words. -/
def WSC_WORDS : Nat := 2 ^ 21

/-- LLQ's 64-bit words (four per slot). -/
def LLQ_WORDS : Nat := 2 ^ 21

/-- The end of the higher table past `W'` (512 MiB). -/
def CELLS_END : Nat := W_LLQ + C_LLQ_BYTES

theorem wsc_bytes : C_WSC_BYTES = 8 * WSC_WORDS := by decide

theorem llq_bytes : C_LLQ_BYTES = 8 * LLQ_WORDS := by decide

theorem lvcnt_bytes : C_LVCNT_BYTES = 8 * LVCNT_WORDS := by decide

theorem fmask_bytes : C_FMASK_BYTES = 8 * FMASK_WORDS := by decide

theorem hot_bytes : C_HOT_BYTES = 8 * HOT_WORDS := by decide

end ConLecheX86.Hand.Prove.F0.CellsLayout
