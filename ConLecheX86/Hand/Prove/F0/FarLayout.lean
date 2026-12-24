namespace ConLecheX86.Hand.Prove.F0.FarLayout

/-- The table's place past `W'` on the full map. -/
def W_FAR_FULL : Nat := 180388626432

/-- The table's place past `W'` on the small map. -/
def W_FAR_SM : Nat := 8053063680

/-- The table's largest log on the full map: `2 ^ 28` slots, 4 GiB. -/
def C_FAR_LOG : Nat := 28

/-- The table's largest log on the small map: `2 ^ 25` slots, 512 MiB. -/
def C_FAR_LOG_SM : Nat := 25

end ConLecheX86.Hand.Prove.F0.FarLayout
