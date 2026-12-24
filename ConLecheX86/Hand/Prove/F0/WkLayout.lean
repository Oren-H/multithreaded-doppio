namespace ConLecheX86.Hand.Prove.F0.WkLayout

def W_WKA : Nat := 7113543680

def C_WKN_BYTES : Nat := 134742016

def WK_SLOTS : Nat := 8388608

def C_WK_BYTES : Nat := 16 * WK_SLOTS

def C_WKA_BYTES : Nat := 518144 + (C_WKN_BYTES + (2048 + C_WK_BYTES))

theorem wka_num : C_WKA_BYTES = 269479936 := by decide

end ConLecheX86.Hand.Prove.F0.WkLayout
