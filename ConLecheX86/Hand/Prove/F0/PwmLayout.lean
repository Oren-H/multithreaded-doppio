namespace ConLecheX86.Hand.Prove.F0.PwmLayout

/-- PWM's place past `W'` on the full map (LBV's end). -/
def W_PWM_FULL : Nat := 10687086592

/-- PWM's place past `W'` on the small map (7 GiB + 32 MiB, right behind the states met before). -/
def W_PWM_SM : Nat := 7549747200

/-- PWM's bytes. -/
def C_PWM_BYTES : Nat := 16777216

/-- PWM's slots, `2 ^ C_PWM_LOG`. -/
def PWM_WORDS : Nat := 2 ^ 21

/-- The state word of PWM's base. -/
def S_PWM_BASE : Nat := 1576

/-- The state word of PWM's count. -/
def S_PWM_COUNT : Nat := 1584

theorem pwm_bytes : C_PWM_BYTES = 8 * PWM_WORDS := by decide

end ConLecheX86.Hand.Prove.F0.PwmLayout
