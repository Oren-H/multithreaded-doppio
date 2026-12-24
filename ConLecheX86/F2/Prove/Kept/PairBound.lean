namespace ConLecheX86.F2.Prove.Kept.PairHome

/-- The room of the second home at a rise of its number. -/
def hBound : Nat := 0

/-- The room's word as the code writes it. -/
theorem bound_w : BitVec.ofNat 32 hBound = 0#32 := rfl

end ConLecheX86.F2.Prove.Kept.PairHome
