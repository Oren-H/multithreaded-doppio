import ConLecheX86.Hand.PinTie.TabTwin

namespace ConLecheX86.Hand.PinTie

open ConLeche ConLecheX86.Model ConLecheX86.Model.Pins

theorem splitOn_casesOn : "Decidable.casesOn".splitOn "." = ["Decidable", "casesOn"] := by
  unfold String.splitOn
  rw [ite_eq_right (by decide)]
  repeat (first
    | (split <;> (try (rename_i h; exfalso; revert h; decide)))
    | (rw [String.splitOnAux.eq_1])
    | (simp only []))
  all_goals decide

theorem splitOn_rec : "Decidable.rec".splitOn "." = ["Decidable", "rec"] := by
  unfold String.splitOn
  rw [ite_eq_right (by decide)]
  repeat (first
    | (split <;> (try (rename_i h; exfalso; revert h; decide)))
    | (rw [String.splitOnAux.eq_1])
    | (simp only []))
  all_goals decide

theorem nameOfStr_casesOn :
    nameOfStr "Decidable.casesOn" = some (.str (.str .anonymous "Decidable") "casesOn") := by
  unfold nameOfStr
  rw [splitOn_casesOn]
  decide

theorem nameOfStr_rec : nameOfStr "Decidable.rec" = some (.str (.str .anonymous "Decidable") "rec") := by
  unfold nameOfStr
  rw [splitOn_rec]
  decide

/-- The type pin name reader with the two names of con-leche's dumps given by their values. -/
def nameG (s : String) : Option Name :=
  if s = "Decidable.casesOn" then some (.str (.str .anonymous "Decidable") "casesOn")
  else if s = "Decidable.rec" then some (.str (.str .anonymous "Decidable") "rec")
  else nameOfStr s

theorem nameG_eq : nameG = nameOfStr := by
  funext s
  unfold nameG
  split
  · rename_i h
    rw [h, nameOfStr_casesOn]
  · split
    · rename_i h
      rw [h, nameOfStr_rec]
    · rfl

end ConLecheX86.Hand.PinTie
