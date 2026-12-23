import ConLecheX86.Prove.F11.DmatchSpec
import ConLecheX86.Prove.F11.Tier
import ConLecheX86.M3a.RedBase
import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.M3b.ProjGuardLink
import ConLecheX86.M4b.Proof.Facts.ExprOps

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Dmatch

section Model

variable (T : TierI)

/-- The `0 / 1 / 2` code is `1` exactly at `some true`. -/
theorem ob3_eq_one {r : Option Bool} : ob3 r = 1 ↔ r = some true := by
  cases r with
  | none => simp [ob3]
  | some b => cases b <;> simp [ob3]

/-- The first `t + 1` entries after setting entry `t`. -/
theorem take_set_succ {α : Type} (ws : List α) (t : Nat) (ht : t < ws.length) (w : α) :
    (ws.set t w).take (t + 1) = ws.take t ++ [w] := by
  rw [List.take_add_one, List.getElem?_set_self (by exact ht), Option.toList_some, List.take_set_of_le (Nat.le_refl t)]

end Model

end ConLecheX86.Prove.F11.Dmatch
